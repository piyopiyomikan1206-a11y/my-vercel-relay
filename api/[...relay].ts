// =====================================================================
// Web Document, Video Stream & Reader Relay (Vercel Edge Function - v4)
// File Path: api/[...relay].ts  (Vercelへデプロイ後 https://your-app.vercel.app/api を登録)
// Endpoints: /api/v1/health, /api/v1/doc, /api/v1/extract, /api/v1/ytplayer, /api/v1/stream
// Features: MakeTube MP4/HLS edge proxy, InnerTube resolver, SPA location restoration.
// =====================================================================

const CORS_HEADERS = {
  'access-control-allow-origin': '*',
  'access-control-allow-methods': 'GET, POST, PUT, DELETE, PATCH, OPTIONS, HEAD',
  'access-control-allow-headers': '*',
  'access-control-expose-headers': '*',
};

const XOR_KEY = 0x5a;
const NULL_BODY_STATUSES = new Set([101, 204, 205, 304]);
const VALID_YT_ID = /^[a-zA-Z0-9_-]{11}$/;
const CHROME_UA = 'Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36';

// Short-lived in-memory caches for video stream & PoW guard resolution
let edgeGuardSession = null;
let edgeGuardInFlight = null;
let edgeSiatube429Until = 0;
const edgeYtCache = new Map();
const edgeYtInFlight = new Map();

function decodeB64Url(input) {
  if (!input) return '';
  try {
    let b64 = String(input).replace(/-/g, '+').replace(/_/g, '/');
    while (b64.length % 4) b64 += '=';
    const bin = atob(b64);
    const bytes = new Uint8Array(bin.length);
    for (let i = 0; i < bin.length; i++) bytes[i] = bin.charCodeAt(i);
    return new TextDecoder().decode(bytes);
  } catch {
    return '';
  }
}

function encodeB64Url(str) {
  const bytes = new TextEncoder().encode(String(str));
  let bin = '';
  for (let i = 0; i < bytes.length; i++) bin += String.fromCharCode(bytes[i]);
  return btoa(bin).replace(/\+/g, '-').replace(/\//g, '_').replace(/=+$/, '');
}

function decodeXorCapsule(cap) {
  if (!cap) return null;
  try {
    let b64 = String(cap).replace(/-/g, '+').replace(/_/g, '/');
    while (b64.length % 4) b64 += '=';
    const bin = atob(b64);
    const bytes = new Uint8Array(bin.length);
    for (let i = 0; i < bin.length; i++) bytes[i] = bin.charCodeAt(i) ^ XOR_KEY;
    return JSON.parse(new TextDecoder().decode(bytes));
  } catch {
    return null;
  }
}

function isBlockedHost(hostname) {
  const h = (hostname || '').toLowerCase();
  if (!h || h === 'localhost' || h === '0.0.0.0' || h === '[::1]' || h.endsWith('.local') || h.endsWith('.internal')) {
    return true;
  }
  const ipv4 = h.match(/^(\d{1,3})\.(\d{1,3})\.(\d{1,3})\.(\d{1,3})$/);
  if (ipv4) {
    const a = Number(ipv4[1]);
    const b = Number(ipv4[2]);
    if (a === 10 || a === 127 || a === 0) return true;
    if (a === 169 && b === 254) return true;
    if (a === 172 && b >= 16 && b <= 31) return true;
    if (a === 192 && b === 168) return true;
    if (a === 100 && b >= 64 && b <= 127) return true;
  }
  return false;
}

function validateTargetUrl(raw) {
  if (!raw || typeof raw !== 'string') return null;
  const trimmed = raw.trim();
  if (!/^https?:\/\//i.test(trimmed)) return null;
  try {
    const u = new URL(trimmed);
    if (isBlockedHost(u.hostname)) return null;
    return u;
  } catch {
    return null;
  }
}

function unwrapSearchRedirectUrl(urlObj) {
  if (!urlObj) return null;
  const h = (urlObj.hostname || '').toLowerCase();
  if ((h === 'www.google.com' || h === 'google.com' || h === 'www.google.co.jp' || h === 'google.co.jp') && (urlObj.pathname === '/url' || urlObj.pathname === '/goto')) {
    const candidate = urlObj.searchParams.get('q') || urlObj.searchParams.get('url');
    if (candidate && /^https?:\/\//i.test(candidate)) {
      return validateTargetUrl(candidate);
    }
  }
  return null;
}

function wrapRelayUrl(workerOrigin, absUrl, ua) {
  const uParam = ua === 'mobile' ? '&ua=mobile' : '';
  return workerOrigin + '/v1/doc?d=' + encodeB64Url(absUrl) + uParam;
}

function shouldSkipRewrite(val) {
  if (!val) return true;
  const t = val.trim();
  return (
    !t ||
    t.startsWith('#') ||
    t.startsWith('data:') ||
    t.startsWith('blob:') ||
    t.startsWith('javascript:') ||
    t.startsWith('mailto:') ||
    t.startsWith('tel:') ||
    t.indexOf('/v1/doc') !== -1 ||
    t.indexOf('/v1/capsule') !== -1 ||
    t.indexOf('/v1/stream') !== -1
  );
}

function domainMatches(cookieDomain, reqHost) {
  const cd = String(cookieDomain || '').toLowerCase().replace(/^\./, '');
  const rh = String(reqHost || '').toLowerCase();
  if (!cd || !rh) return false;
  return rh === cd || rh.endsWith('.' + cd);
}

function parseRelayCookies(cookieHeader, targetHostname) {
  const state = {
    relayTargetOrigin: '',
    relayReferer: '',
    upstreamCookies: [],
  };
  if (!cookieHeader) return state;
  const parts = String(cookieHeader).split(';');
  for (let i = 0; i < parts.length; i++) {
    const part = parts[i].trim();
    if (!part) continue;
    const eq = part.indexOf('=');
    if (eq <= 0) continue;
    const k = part.slice(0, eq).trim();
    const v = part.slice(eq + 1).trim();
    if (k === '__relay_target_origin') {
      try { state.relayTargetOrigin = decodeURIComponent(v); } catch {}
      continue;
    }
    if (k === '__relay_referer') {
      try { state.relayReferer = decodeURIComponent(v); } catch {}
      continue;
    }
    if (k.startsWith('__rc_') && targetHostname) {
      const rest = k.slice(5);
      const sep = rest.indexOf('_');
      if (sep > 0) {
        try {
          const dom = decodeB64Url(rest.slice(0, sep));
          const realName = rest.slice(sep + 1);
          if (realName && domainMatches(dom, targetHostname)) {
            state.upstreamCookies.push(realName + '=' + v);
          }
        } catch {}
      }
      continue;
    }
  }
  return state;
}

function getSetCookieList(headers) {
  if (!headers) return [];
  if (typeof headers.getSetCookie === 'function') {
    return headers.getSetCookie();
  }
  const single = headers.get('set-cookie');
  if (!single) return [];
  return single.split(/,(?=\s*[^;,=\s]+=[^;,]+)/g);
}

function appendRewrittenSetCookies(upstreamHeaders, targetHostname, outHeaders) {
  const list = getSetCookieList(upstreamHeaders);
  for (let i = 0; i < list.length; i++) {
    const rawCookie = String(list[i] || '').trim();
    if (!rawCookie) continue;
    const segs = rawCookie.split(';');
    const nv = segs[0] ? segs[0].trim() : '';
    const eq = nv.indexOf('=');
    if (eq <= 0) continue;
    const name = nv.slice(0, eq).trim();
    const val = nv.slice(eq + 1).trim();
    let dom = targetHostname;
    let maxAgeAttr = '';
    for (let j = 1; j < segs.length; j++) {
      const attr = segs[j].trim();
      const lower = attr.toLowerCase();
      if (lower.startsWith('domain=')) {
        const dVal = attr.slice(7).trim();
        if (dVal) dom = dVal;
      } else if (lower.startsWith('max-age=')) {
        maxAgeAttr = '; ' + attr;
      }
    }
    const packedName = '__rc_' + encodeB64Url(dom.toLowerCase()) + '_' + name;
    outHeaders.append('Set-Cookie', packedName + '=' + val + '; Path=/' + maxAgeAttr + '; SameSite=None; Secure; Partitioned');
  }
}

function extractUrlFromRelayString(str) {
  if (!str) return '';
  try {
    const u = new URL(str);
    const cap = u.searchParams.get('c') || u.searchParams.get('cap');
    if (cap) {
      const dec = decodeXorCapsule(cap);
      if (dec && dec.url) return dec.url;
    }
    if (u.searchParams.get('d')) {
      return decodeB64Url(u.searchParams.get('d'));
    }
    return u.searchParams.get('u') || u.searchParams.get('url') || '';
  } catch {
    return '';
  }
}

function rewriteSrcset(val, baseUrl, workerOrigin, ua) {
  return String(val || '')
    .split(',')
    .map(function (entry) {
      const trimmed = entry.trim();
      if (!trimmed) return entry;
      const spaceIdx = trimmed.search(/\s+/);
      const rawUrl = spaceIdx === -1 ? trimmed : trimmed.slice(0, spaceIdx);
      const desc = spaceIdx === -1 ? '' : trimmed.slice(spaceIdx);
      if (shouldSkipRewrite(rawUrl)) return entry;
      try {
        const abs = new URL(rawUrl, baseUrl).href;
        return wrapRelayUrl(workerOrigin, abs, ua) + desc;
      } catch {
        return entry;
      }
    })
    .join(', ');
}

function rewriteCssText(cssText, baseUrl, workerOrigin, ua) {
  if (!cssText) return cssText;
  let out = cssText.replace(/url\(\s*(['"]?)([^)'"]+)\1\s*\)/gi, function (m, q, rawRef) {
    const refTrimmed = String(rawRef || '').trim();
    if (shouldSkipRewrite(refTrimmed)) return m;
    try {
      const abs = new URL(refTrimmed, baseUrl).href;
      return 'url("' + wrapRelayUrl(workerOrigin, abs, ua) + '")';
    } catch {
      return m;
    }
  });
  out = out.replace(/@import\s+(['"])([^'"]+)\1/gi, function (m, q, rawRef) {
    const refTrimmed = String(rawRef || '').trim();
    if (shouldSkipRewrite(refTrimmed)) return m;
    try {
      const abs = new URL(refTrimmed, baseUrl).href;
      return '@import "' + wrapRelayUrl(workerOrigin, abs, ua) + '"';
    } catch {
      return m;
    }
  });
  return out;
}

function rewriteJsLocations(jsText) {
  if (!jsText || jsText.indexOf('location.') === -1) return jsText;
  return jsText.replace(
    /(?<![.\w$"'])(?:(?:window|self|document)\.location\.toString\(\)|(?:window|self|document)\.location\.(ancestorOrigins|href|search|pathname|origin|hostname|host|protocol|port)\b(?!\s*=(?!=))|([a-zA-Z_$][\w$]*(?:\.[a-zA-Z_$][\w$]*|\(\)){1,2})(\?)?\.location\.(href|search|pathname|origin|hostname|host|protocol|port)\b(?!\s*=(?!=))|location\.(ancestorOrigins|href|search|pathname|origin|hostname|host|protocol|port)\b(?!\s*=(?!=)))/g,
    function (m, directProp, aliasExpr, aliasOpt, aliasProp, bareProp) {
      if (m.endsWith('.toString()')) {
        return '(window.__PROXY_LOC__?window.__PROXY_LOC__.toString():document.location.toString())';
      }
      const prop = directProp || bareProp;
      if (prop) {
        if (prop === 'ancestorOrigins') {
          return '((window.__PROXY_LOC__&&window.__PROXY_LOC__.ancestorOrigins&&window.__PROXY_LOC__.ancestorOrigins.length)?window.__PROXY_LOC__.ancestorOrigins:window.location.ancestorOrigins)';
        }
        const fallbackTarget = directProp ? 'window.location' : 'location';
        return '(window.__PROXY_LOC__?window.__PROXY_LOC__.' + prop + ':' + fallbackTarget + '.' + prop + ')';
      }
      if (aliasExpr && aliasProp) {
        if (/^(?:window|self|document|top|parent)$/.test(aliasExpr) || /\b(?:top|parent|__PROXY_LOC__|__pxLoc)\b/.test(aliasExpr)) {
          return m;
        }
        return '(window.__pxLoc?window.__pxLoc(' + aliasExpr + '):(' + aliasExpr + (aliasOpt || '') + '.location)).' + aliasProp;
      }
      return m;
    }
  );
}

function rewriteM3u8Playlist(playlistText, baseHref, workerOrigin, ua) {
  const lines = String(playlistText || '').split(/\r?\n/);
  const audioIdxList = [];
  let bestAudioIdx = -1;
  let bestAudioScore = 0;
  for (let li = 0; li < lines.length; li++) {
    const ln = lines[li];
    if (ln.indexOf('#EXT-X-MEDIA:') === 0 && /TYPE=AUDIO\b/i.test(ln)) {
      audioIdxList.push(li);
      const langM = ln.match(/LANGUAGE="([^"]+)"/i);
      const nameM = ln.match(/NAME="([^"]+)"/i);
      const langV = (langM ? langM[1] : '').toLowerCase();
      const nameV = (nameM ? nameM[1] : '').toLowerCase();
      let sc = 0;
      if (langV === 'ja' || langV.indexOf('ja-') === 0 || nameV.indexOf('日本語') !== -1 || nameV.indexOf('japanese') !== -1) {
        sc = 100;
      } else if (nameV.indexOf('original') !== -1 || nameV.indexOf('オリジナル') !== -1) {
        sc = 60;
      }
      if (sc > bestAudioScore) {
        bestAudioScore = sc;
        bestAudioIdx = li;
      }
    }
  }
  if (bestAudioIdx !== -1 && audioIdxList.length > 1) {
    for (let ai = 0; ai < audioIdxList.length; ai++) {
      const idx = audioIdxList[ai];
      let updated = lines[idx]
        .replace(/,?\bDEFAULT=(YES|NO)\b/gi, '')
        .replace(/,?\bAUTOSELECT=(YES|NO)\b/gi, '');
      const flags = idx === bestAudioIdx ? 'DEFAULT=YES,AUTOSELECT=YES' : 'DEFAULT=NO,AUTOSELECT=NO';
      lines[idx] = updated.replace(/^#EXT-X-MEDIA:/i, '#EXT-X-MEDIA:' + flags + ',');
    }
  }
  let out = lines.join('\n').replace(/^(?!#)(\S+)$/gm, function (line) {
    const trimmed = line.trim();
    if (!trimmed) return line;
    try {
      const segAbs = new URL(trimmed, baseHref).href;
      return wrapRelayUrl(workerOrigin, segAbs, ua);
    } catch {
      return line;
    }
  });
  out = out.replace(/URI="([^"]+)"/g, function (m, rawUri) {
    try {
      const abs = new URL(rawUri, baseHref).href;
      return 'URI="' + wrapRelayUrl(workerOrigin, abs, ua) + '"';
    } catch {
      return m;
    }
  });
  return out;
}

function buildInjectedClientScript(targetHref, workerOrigin, ua) {
  const safeTarget = JSON.stringify(targetHref);
  const safeWorker = JSON.stringify(workerOrigin);
  const safeUa = JSON.stringify(ua || 'desktop');
  return '<script data-relay-hook="1">' +
    '(function(){' +
    'var TARGET=' + safeTarget + ';' +
    'var WORKER=' + safeWorker + ';' +
    'var UA=' + safeUa + ';' +
    'function encB64(s){var b=new TextEncoder().encode(String(s));var o="";for(var i=0;i<b.length;i++)o+=String.fromCharCode(b[i]);return btoa(o).split("+").join("-").split("/").join("_").split("=").join("");}' +
    'function decB64(s){try{var b64=String(s).split("-").join("+").split("_").join("/");while(b64.length%4)b64+="=";var bin=atob(b64);var bytes=new Uint8Array(bin.length);for(var i=0;i<bin.length;i++)bytes[i]=bin.charCodeAt(i);return new TextDecoder().decode(bytes);}catch(e){return "";}}' +
    // Virtual location object for rewritten scripts (__PROXY_LOC__)
    'function syncProxyLoc(){try{var u=new URL(TARGET);window.__PROXY_LOC__={href:u.href,origin:u.origin,protocol:u.protocol,host:u.host,hostname:u.hostname,port:u.port,pathname:u.pathname,search:u.search,hash:u.hash,ancestorOrigins:[u.origin],toString:function(){return u.href;}};}catch(e){}}' +
    'syncProxyLoc();' +
    'window.__pxLoc=function(obj){try{if(obj===window||obj===self||obj===document)return window.__PROXY_LOC__||obj.location;}catch(e){}return obj?obj.location:undefined;};' +
    'function domMatch(cd,rh){cd=String(cd||"").toLowerCase();if(cd.charAt(0)===".")cd=cd.slice(1);rh=String(rh||"").toLowerCase();return !!cd&&!!rh&&(rh===cd||rh.slice(-(cd.length+1))==="."+cd);}' +
    'function unwrapKnownRedirect(abs){try{var u=new URL(abs);var h=u.hostname.toLowerCase();if((h==="www.google.com"||h==="google.com"||h==="www.google.co.jp"||h==="google.co.jp")&&(u.pathname==="/url"||u.pathname==="/goto")){var q=u.searchParams.get("q")||u.searchParams.get("url");if(q&&(q.indexOf("http://")===0||q.indexOf("https://")===0))return q;}}catch(e){}return abs;}' +
    'function wrap(u){' +
    'if(!u||typeof u!=="string")return u;' +
    'var t=u.trim();' +
    'if(!t||t[0]==="#"||t.indexOf("data:")===0||t.indexOf("blob:")===0||t.indexOf("javascript:")===0||t.indexOf("mailto:")===0||t.indexOf("tel:")===0)return u;' +
    'if(t.indexOf(WORKER+"/v1/doc")===0||t.indexOf("/v1/doc?")===0||t.indexOf(WORKER+"/v1/stream")===0)return u;' +
    'try{var abs=unwrapKnownRedirect(new URL(t,TARGET).href);if(abs.indexOf("http://")!==0&&abs.indexOf("https://")!==0)return u;return WORKER+"/v1/doc?d="+encB64(abs)+(UA==="mobile"?"&ua=mobile":"");}catch(e){return u;}' +
    '}' +
    'function wrapSrcsetClient(val){return String(val||"").split(",").map(function(ent){var tr=ent.trim();if(!tr)return ent;var sp=tr.indexOf(" ");var tb=tr.indexOf(String.fromCharCode(9));if(tb!==-1&&(sp===-1||tb<sp))sp=tb;var ru=sp===-1?tr:tr.slice(0,sp);var desc=sp===-1?"":tr.slice(sp);return wrap(ru)+desc;}).join(", ");}' +
    'function setRawCookie(v){try{var d=Object.getOwnPropertyDescriptor(Document.prototype,"cookie")||Object.getOwnPropertyDescriptor(HTMLDocument.prototype,"cookie");if(d&&d.set)d.set.call(document,v);}catch(e){}}' +
    'function syncTargetCookie(){syncProxyLoc();try{setRawCookie("__relay_referer="+encodeURIComponent(TARGET)+"; path=/; SameSite=None; Secure; Partitioned");setRawCookie("__relay_target_origin="+encodeURIComponent(new URL(TARGET).origin)+"; path=/; SameSite=None; Secure; Partitioned");}catch(e){}}' +
    'try{' +
    'var cookieDesc=Object.getOwnPropertyDescriptor(Document.prototype,"cookie")||Object.getOwnPropertyDescriptor(HTMLDocument.prototype,"cookie");' +
    'if(cookieDesc&&cookieDesc.get&&cookieDesc.set){' +
    'Object.defineProperty(document,"cookie",{configurable:true,get:function(){' +
    'var raw=cookieDesc.get.call(document)||"";var host="";try{host=new URL(TARGET).hostname;}catch(e){}' +
    'var parts=raw.split(";");var out=[];' +
    'for(var i=0;i<parts.length;i++){var p=parts[i].trim();if(!p)continue;var eq=p.indexOf("=");if(eq<=0)continue;var k=p.slice(0,eq).trim();var v=p.slice(eq+1).trim();' +
    'if(k.indexOf("__rc_")===0){var rest=k.slice(5);var sep=rest.indexOf("_");if(sep>0){var dom=decB64(rest.slice(0,sep));var rn=rest.slice(sep+1);if(rn&&domMatch(dom,host))out.push(rn+"="+v);}}}' +
    'return out.join("; ");' +
    '},set:function(val){' +
    'var s=String(val||"");if(!s)return;' +
    'var segs=s.split(";");var nv=segs[0]?segs[0].trim():"";var eq=nv.indexOf("=");if(eq<=0)return;' +
    'var name=nv.slice(0,eq).trim();var cval=nv.slice(eq+1).trim();' +
    'var dom="";try{dom=new URL(TARGET).hostname;}catch(e){}' +
    'var maxAge="";' +
    'for(var j=1;j<segs.length;j++){var attr=segs[j].trim();var low=attr.toLowerCase();' +
    'if(low.indexOf("domain=")===0){var dv=attr.slice(7).trim();if(dv)dom=dv;}' +
    'else if(low.indexOf("max-age=")===0){maxAge="; "+attr;}}' +
    'if(name.indexOf("__relay_")===0||name.indexOf("__rc_")===0){cookieDesc.set.call(document,s);return;}' +
    'var packed="__rc_"+encB64(dom.toLowerCase())+"_"+name;' +
    'cookieDesc.set.call(document,packed+"="+cval+"; Path=/"+maxAge+"; SameSite=None; Secure; Partitioned");' +
    '}});' +
    '}' +
    '}catch(e){}' +
    'function notifyParent(type){try{if(window.parent&&window.parent!==window){window.parent.postMessage({type:type||"PROXY_PAGE_LOADED",url:TARGET,title:document.title||TARGET},"*");}}catch(e){}}' +
    'var _origPush=history.pushState,_origReplace=history.replaceState;' +
    'try{var tu=new URL(TARGET);_origReplace.call(history,history.state,"",tu.pathname+tu.search+tu.hash);}catch(e){}' +
    'syncTargetCookie();' +
    'function handleHistoryChange(origFn,state,title,url){' +
    'if(url!==undefined&&url!==null&&String(url)!==""){' +
    'try{var resolved=new URL(String(url),TARGET);TARGET=resolved.href;syncTargetCookie();notifyParent("PROXY_URL_CHANGED");return origFn.call(history,state,title||"",resolved.pathname+resolved.search+resolved.hash);}catch(e){}' +
    '}' +
    'return origFn.call(history,state,title,url);' +
    '}' +
    'try{' +
    'history.pushState=function(s,t,u){return handleHistoryChange(_origPush,s,t,u);};' +
    'history.replaceState=function(s,t,u){return handleHistoryChange(_origReplace,s,t,u);};' +
    '}catch(e){}' +
    'try{' +
    'var origFetch=window.fetch;' +
    'if(origFetch){window.fetch=function(input,init){try{if(typeof input==="string"){input=wrap(input);}else if(input&&input.url&&input.url.indexOf("/v1/doc")===-1){var reqInit=init?Object.assign({},init):{method:input.method,headers:input.headers,mode:"cors",credentials:input.credentials};if(!init&&input.method!=="GET"&&input.method!=="HEAD"){try{reqInit.body=input.clone().body;reqInit.duplex="half";}catch(e2){}}input=new Request(wrap(input.url),reqInit);}}catch(e){}return origFetch.call(this,input,init);};}' +
    'var origOpen=XMLHttpRequest.prototype.open;' +
    'XMLHttpRequest.prototype.open=function(m,u){var args=[].slice.call(arguments);if(typeof u==="string"){args[1]=wrap(u);}return origOpen.apply(this,args);};' +
    'if(window.EventSource){var OrigES=window.EventSource;window.EventSource=function(u,cfg){return new OrigES(typeof u==="string"?wrap(u):u,cfg);};window.EventSource.prototype=OrigES.prototype;}' +
    'if(navigator.sendBeacon){var origBeacon=navigator.sendBeacon.bind(navigator);navigator.sendBeacon=function(u,d){try{if(typeof u==="string")u=wrap(u);}catch(e){}return origBeacon(u,d);};}' +
    'window.open=function(u){if(u){location.href=wrap(String(u));}return window;};' +
    '}catch(e){}' +
    'try{' +
    'var origSetAttr=Element.prototype.setAttribute;' +
    'Element.prototype.setAttribute=function(k,v){' +
    'var kl=String(k||"").toLowerCase();' +
    'if(typeof v==="string"){' +
    'if(kl==="src"||kl==="poster"||kl==="action"||kl==="data-src"||kl==="data-lazy-src"){v=wrap(v);}' +
    'else if(kl==="srcset"||kl==="imagesrcset"||kl==="data-srcset"){v=wrapSrcsetClient(v);}' +
    'else if(kl==="href"&&(this.tagName==="LINK"||this.tagName==="AREA")){v=wrap(v);}' +
    '}' +
    'return origSetAttr.call(this,k,v);' +
    '};' +
    'function hookProp(proto,prop){var desc=Object.getOwnPropertyDescriptor(proto,prop);if(desc&&desc.set&&desc.get){Object.defineProperty(proto,prop,{configurable:true,get:function(){return desc.get.call(this);},set:function(v){return desc.set.call(this,typeof v==="string"?wrap(v):v);}});}}' +
    'hookProp(HTMLScriptElement.prototype,"src");' +
    'hookProp(HTMLImageElement.prototype,"src");' +
    'hookProp(HTMLIFrameElement.prototype,"src");' +
    'hookProp(HTMLLinkElement.prototype,"href");' +
    'if(typeof HTMLSourceElement!=="undefined")hookProp(HTMLSourceElement.prototype,"src");' +
    'if(typeof HTMLMediaElement!=="undefined")hookProp(HTMLMediaElement.prototype,"src");' +
    'if(typeof HTMLFormElement!=="undefined")hookProp(HTMLFormElement.prototype,"action");' +
    '}catch(e){}' +
    'function unwrapRelay(u){' +
    'if(!u||typeof u!=="string")return TARGET;' +
    'var t=u.trim();if(!t)return TARGET;' +
    'if(t.indexOf("/v1/doc")===-1&&t.indexOf("/v1/capsule")===-1)return t;' +
    'try{' +
    'var parsed=new URL(t,WORKER);' +
    'var cap=parsed.searchParams.get("c")||parsed.searchParams.get("cap");' +
    'if(cap){var b64=String(cap).split("-").join("+").split("_").join("/");while(b64.length%4)b64+="=";var bin=atob(b64);var bytes=new Uint8Array(bin.length);for(var i=0;i<bin.length;i++)bytes[i]=bin.charCodeAt(i)^90;var obj=JSON.parse(new TextDecoder().decode(bytes));if(obj&&obj.url)return obj.url;}' +
    'var dVal=parsed.searchParams.get("d");if(dVal){var dec=decB64(dVal);if(dec)return dec;}' +
    'var uVal=parsed.searchParams.get("u")||parsed.searchParams.get("url");if(uVal)return uVal;' +
    '}catch(e){}' +
    'return TARGET;' +
    '}' +
    'function buildFormGetUrl(f,submitter){' +
    'var rawAct=f.getAttribute("action")||"";' +
    'var realAct=unwrapRelay(rawAct);' +
    'var dest=new URL(realAct,TARGET);' +
    'dest.search="";' +
    'var fd;' +
    'try{fd=submitter?new FormData(f,submitter):new FormData(f);}catch(e){fd=new FormData(f);}' +
    'var hasSub=false;' +
    'var sName=submitter&&submitter.name?String(submitter.name):"";' +
    'fd.forEach(function(v,k){if(typeof v==="string"){if(sName&&k===sName)hasSub=true;dest.searchParams.append(k,v);}});' +
    'if(sName&&!hasSub){dest.searchParams.append(sName,submitter.value!==undefined?String(submitter.value):"");}' +
    'return wrap(dest.href);' +
    '}' +
    'try{' +
    'if(typeof Location!=="undefined"&&Location.prototype){' +
    'var _origAssign=Location.prototype.assign,_origLocReplace=Location.prototype.replace;' +
    'if(typeof _origAssign==="function"){Location.prototype.assign=function(u){return _origAssign.call(this,typeof u==="string"?wrap(u):u);};}' +
    'if(typeof _origLocReplace==="function"){Location.prototype.replace=function(u){return _origLocReplace.call(this,typeof u==="string"?wrap(u):u);};}' +
    '}' +
    '}catch(e){}' +
    'document.addEventListener("click",function(ev){' +
    'if(ev.defaultPrevented||ev.button!==0||ev.metaKey||ev.ctrlKey||ev.shiftKey||ev.altKey)return;' +
    'var a=ev.target&&ev.target.closest?ev.target.closest("a[href]"):null;' +
    'if(!a)return;' +
    'var h=a.getAttribute("href");' +
    'if(!h||h[0]==="#"||h.indexOf("javascript:")===0||h.indexOf("mailto:")===0||h.indexOf("tel:")===0)return;' +
    'if(a.getAttribute("target")==="_blank"){a.removeAttribute("target");}' +
    'if(h.indexOf("/v1/doc")===-1){ev.preventDefault();location.href=wrap(h);}' +
    '},false);' +
    'document.addEventListener("submit",function(ev){' +
    'if(ev.defaultPrevented)return;' +
    'var f=ev.target;if(!f||!f.tagName||f.tagName!=="FORM")return;' +
    'var method=(f.getAttribute("method")||"GET").toUpperCase();' +
    'if(f.getAttribute("target")==="_blank"){f.removeAttribute("target");}' +
    'if(method==="GET"){' +
    'ev.preventDefault();' +
    'try{location.href=buildFormGetUrl(f,ev.submitter||null);}catch(e){}' +
    '}else{' +
    'var realPost=unwrapRelay(f.getAttribute("action")||"");' +
    'f.setAttribute("action",wrap(realPost));' +
    '}' +
    '},false);' +
    'try{' +
    'if(typeof HTMLFormElement!=="undefined"&&HTMLFormElement.prototype&&HTMLFormElement.prototype.submit){' +
    'var _origFormSubmit=HTMLFormElement.prototype.submit;' +
    'HTMLFormElement.prototype.submit=function(){' +
    'try{' +
    'var method=(this.getAttribute("method")||"GET").toUpperCase();' +
    'if(this.getAttribute("target")==="_blank"){this.removeAttribute("target");}' +
    'if(method==="GET"){location.href=buildFormGetUrl(this,null);return;}' +
    'var realPost=unwrapRelay(this.getAttribute("action")||"");' +
    'this.setAttribute("action",wrap(realPost));' +
    '}catch(e){}' +
    'return _origFormSubmit.apply(this,arguments);' +
    '};' +
    '}' +
    '}catch(e){}' +
    'if(document.readyState==="loading"){document.addEventListener("DOMContentLoaded",function(){notifyParent("PROXY_PAGE_LOADED");});}else{notifyParent("PROXY_PAGE_LOADED");}' +
    '})();' +
    '<\/script>';
}

function rewriteHtmlContent(html, targetHref, workerOrigin, ua) {
  let out = html;
  out = out.replace(/<meta[^>]*charset\s*=\s*["']?[^"'>\s]+["']?[^>]*>/gi, '<meta charset="utf-8">');
  out = out.replace(/<meta[^>]*http-equiv\s*=\s*["']?Refresh["']?[^>]*content\s*=\s*(["'])([^"']*)\1[^>]*>/gi, function (m, q, content) {
    const um = String(content || '').match(/^([^;]*;\s*url\s*=\s*)(.+)$/i);
    if (!um) return '';
    try {
      const abs = new URL(um[2].trim().replace(/^['"]|['"]$/g, ''), targetHref).href;
      return '<meta http-equiv="Refresh" content="' + um[1] + wrapRelayUrl(workerOrigin, abs, ua) + '">';
    } catch {
      return '';
    }
  });
  out = out.replace(/<meta[^>]*http-equiv=["']?(?:Content-Security-Policy|X-Frame-Options)["']?[^>]*>/gi, '');
  out = out.replace(/<base\b[^>]*>/gi, '');

  const scriptPlaceholders = [];
  out = out.replace(/<script\b([^>]*)>([\s\S]*?)<\/script>/gi, function (m, attrs, body) {
    let cleanAttrs = attrs.replace(/\s+(?:integrity|nonce)\s*=\s*(["'])[^"']*\1/gi, '');
    cleanAttrs = cleanAttrs.replace(/\bsrc\s*=\s*(["'])([^"']*)\1/gi, function (sm, q, val) {
      if (shouldSkipRewrite(val)) return sm;
      try {
        const abs = new URL(val.replace(/&amp;/g, '&'), targetHref).href;
        return 'src=' + q + wrapRelayUrl(workerOrigin, abs, ua) + q;
      } catch {
        return sm;
      }
    });
    const idx = scriptPlaceholders.length;
    scriptPlaceholders.push('<script' + cleanAttrs + '>' + rewriteJsLocations(body) + '<\/script>');
    return '<!--__RELAY_SCRIPT_' + idx + '__-->';
  });

  out = out.replace(/\s+(?:integrity|nonce)\s*=\s*(["'])[^"']*\1/gi, '');

  out = out.replace(/\b(href|src|action|poster|data-src|data-lazy-src|xlink:href)\s*=\s*(["'])([^"']*)\2/gi, function (match, attr, q, val) {
    if (shouldSkipRewrite(val)) return match;
    try {
      const decoded = val.replace(/&amp;/g, '&');
      let abs = new URL(decoded, targetHref).href;
      const unwrapped = unwrapSearchRedirectUrl(new URL(abs));
      if (unwrapped) abs = unwrapped.href;
      return attr + '=' + q + wrapRelayUrl(workerOrigin, abs, ua) + q;
    } catch {
      return match;
    }
  });

  out = out.replace(/\b(srcset|imagesrcset|data-srcset)\s*=\s*(["'])([^"']*)\2/gi, function (match, attr, q, val) {
    return attr + '=' + q + rewriteSrcset(val, targetHref, workerOrigin, ua) + q;
  });

  out = out.replace(/\bstyle\s*=\s*(["'])([\s\S]*?)\1/gi, function (match, q, val) {
    if (!val || val.indexOf('url(') === -1) return match;
    return 'style=' + q + rewriteCssText(val, targetHref, workerOrigin, ua) + q;
  });

  out = out.replace(/\btarget\s*=\s*(["'])_(?:blank|top|parent)\1/gi, 'target="_self"');

  out = out.replace(/<style([^>]*)>([\s\S]*?)<\/style>/gi, function (m, attrs, css) {
    return '<style' + attrs + '>' + rewriteCssText(css, targetHref, workerOrigin, ua) + '</style>';
  });

  if (scriptPlaceholders.length > 0) {
    out = out.replace(/<!--__RELAY_SCRIPT_(\d+)__-->/g, function (m, idx) {
      return scriptPlaceholders[Number(idx)] || '';
    });
  }

  const hookScript = buildInjectedClientScript(targetHref, workerOrigin, ua);
  if (/<head[^>]*>/i.test(out)) {
    out = out.replace(/<head([^>]*)>/i, '<head$1>' + hookScript);
  } else {
    out = hookScript + out;
  }
  return out;
}

function decodeHtmlBuffer(buf, contentType) {
  let enc = ((contentType || '').match(/charset=([a-zA-Z0-9_-]+)/i)?.[1] || '').toLowerCase();
  if (!enc) {
    const headLatin = new TextDecoder('latin1').decode(buf.slice(0, 1536));
    const m = headLatin.match(/charset=["']?([a-zA-Z0-9_-]+)/i);
    if (m) enc = m[1].toLowerCase();
  }
  try {
    if (enc.includes('shift') || enc.includes('sjis') || enc.includes('windows-31j')) {
      return new TextDecoder('shift_jis').decode(buf);
    }
    if (enc.includes('euc')) {
      return new TextDecoder('euc-jp').decode(buf);
    }
    return new TextDecoder('utf-8').decode(buf);
  } catch {
    return new TextDecoder('utf-8').decode(buf);
  }
}

async function solveEdgeSiatubeGuard(forceRefresh) {
  if (!forceRefresh && edgeGuardSession && edgeGuardSession.expiresAt > Date.now() + 30000) {
    return edgeGuardSession.sid;
  }
  if (!forceRefresh && edgeGuardInFlight) {
    return edgeGuardInFlight;
  }
  edgeGuardInFlight = (async () => {
    try {
      const chRes = await fetch('https://siatube.com/api/__guard/challenge', {
        headers: { 'User-Agent': CHROME_UA, Origin: 'https://siatube.com', Referer: 'https://siatube.com/' },
        signal: AbortSignal.timeout(4000),
      });
      if (!chRes.ok) return null;
      const ch = await chRes.json();
      if (!ch || !ch.sessionId || !ch.challengeId || !ch.nonce) return null;
      const bits = Math.min(Math.max(Number(ch.difficultyBits) || 16, 1), 22);
      const fullBytes = Math.floor(bits / 8);
      const remBits = bits % 8;
      const prefix = 'v' + (ch.version || 1) + ':' + ch.nonce + ':';
      const enc = new TextEncoder();
      const BATCH = 32;
      let found = -1;
      for (let base = 0; base < 400000 && found === -1; base += BATCH) {
        const jobs = [];
        for (let off = 0; off < BATCH; off++) {
          jobs.push(crypto.subtle.digest('SHA-256', enc.encode(prefix + (base + off))));
        }
        const results = await Promise.all(jobs);
        for (let rIdx = 0; rIdx < results.length; rIdx++) {
          const digest = new Uint8Array(results[rIdx]);
          let match = true;
          for (let i = 0; i < fullBytes; i++) {
            if (digest[i] !== 0) { match = false; break; }
          }
          if (match && remBits > 0 && (digest[fullBytes] >> (8 - remBits)) !== 0) match = false;
          if (match) {
            found = base + rIdx;
            break;
          }
        }
      }
      if (found < 0) return null;
      const vUrl = 'https://siatube.com/api/__guard/verify?guard_sid=' + encodeURIComponent(ch.sessionId) + '&challenge_id=' + encodeURIComponent(ch.challengeId) + '&counter=' + found;
      const vRes = await fetch(vUrl, {
        headers: { 'User-Agent': CHROME_UA, Origin: 'https://siatube.com', Referer: 'https://siatube.com/' },
        signal: AbortSignal.timeout(4000),
      });
      if (!vRes.ok) return null;
      const vj = await vRes.json().catch(() => null);
      if (!vj || !vj.ok) return null;
      const exp = vj.verifiedUntil ? Number(vj.verifiedUntil) * 1000 : Date.now() + 9 * 60 * 1000;
      edgeGuardSession = { sid: ch.sessionId, expiresAt: Math.min(exp, Date.now() + 10 * 60 * 1000) };
      return ch.sessionId;
    } catch {
      return null;
    }
  })().finally(() => {
    edgeGuardInFlight = null;
  });
  return edgeGuardInFlight;
}

function scoreEdgeLangPriority(langObj) {
  if (!langObj || typeof langObj !== 'object') return 2500;
  const code = String(langObj.code || '').trim().toLowerCase();
  const name = String(langObj.name || '').trim().toLowerCase();
  const isOrig = Boolean(langObj.isOriginal);
  const isDub = Boolean(langObj.isDubbed || langObj.isAutoDubbed);
  let score = 0;
  if (code === 'ja' || code.indexOf('ja-') === 0 || name.indexOf('日本語') !== -1 || name.indexOf('japanese') !== -1) {
    score += 20000;
  } else if (isOrig) {
    score += 6000;
  } else if (!code) {
    score += 2500;
  } else if (!isDub) {
    score += 800;
  }
  if (isOrig) score += 3000;
  if (!isDub) score += 1500;
  if (langObj.isDefault && !isDub) score += 200;
  return score;
}

function scoreEdgeFmtLang(fmt) {
  let sc = 0;
  const tr = fmt && fmt.audioTrack;
  if (tr && typeof tr === 'object') {
    const id = String(tr.id || '').toLowerCase();
    const dn = String(tr.displayName || '').toLowerCase();
    if (id === 'ja' || id.indexOf('ja.') === 0 || id.indexOf('ja-') === 0 || dn.indexOf('日本語') !== -1 || dn.indexOf('japanese') !== -1) {
      sc += 20000;
    } else if (dn.indexOf('original') !== -1 || dn.indexOf('オリジナル') !== -1) {
      sc += 6000;
    }
    if (tr.audioIsDefault) sc += 400;
  } else {
    sc += 4000;
  }
  if (fmt && fmt.itag === 22) sc += 200;
  else if (fmt && fmt.itag === 18) sc += 100;
  return sc;
}

async function resolveYtStreamsFromInnerTube(videoId) {
  const clients = [
    {
      ua: 'com.google.android.apps.youtube.vr.oculus/1.60.19 (Linux; U; Android 12L; eureka-user Build/SQ3A.220605.009.A1) gzip',
      client: { clientName: 'ANDROID_VR', clientVersion: '1.60.19', androidSdkVersion: 32, deviceMake: 'Oculus', deviceModel: 'Quest 3', osName: 'Android', osVersion: '12L', hl: 'ja', gl: 'JP' },
    },
    {
      ua: 'com.google.android.youtube/20.10.38 (Linux; U; Android 14) gzip',
      client: { clientName: 'ANDROID', clientVersion: '20.10.38', androidSdkVersion: 34, osName: 'Android', osVersion: '14', hl: 'ja', gl: 'JP' },
    },
    {
      ua: 'com.google.ios.youtube/20.10.4 (iPhone16,2; U; CPU iOS 18_2_1 like Mac OS X;)',
      client: { clientName: 'IOS', clientVersion: '20.10.4', deviceMake: 'Apple', deviceModel: 'iPhone16,2', osName: 'iPhone', osVersion: '18.2.1.22D72', hl: 'ja', gl: 'JP' },
    },
  ];
  const results = await Promise.all(
    clients.map(async (cfg) => {
      try {
        const res = await fetch('https://www.youtube.com/youtubei/v1/player?prettyPrint=false', {
          method: 'POST',
          headers: { 'content-type': 'application/json', 'user-agent': cfg.ua, 'accept-language': 'ja-JP,ja;q=0.9' },
          body: JSON.stringify({ context: { client: cfg.client }, videoId, contentCheckOk: true, racyCheckOk: true }),
          signal: AbortSignal.timeout(1800),
        });
        if (!res.ok) return null;
        const data = await res.json();
        if (!data || !data.streamingData) return null;
        const formats = Array.isArray(data.streamingData.formats) ? data.streamingData.formats : [];
        const ranked = formats
          .filter((fmt) => fmt && typeof fmt.url === 'string' && fmt.url.startsWith('https://'))
          .sort((a, b) => scoreEdgeFmtLang(b) - scoreEdgeFmtLang(a));
        const mp4Url = (ranked[0] && ranked[0].url) || '';
        const hlsUrl = typeof data.streamingData.hlsManifestUrl === 'string' && data.streamingData.hlsManifestUrl.startsWith('https://')
          ? data.streamingData.hlsManifestUrl
          : '';
        return (mp4Url || hlsUrl) ? { mp4Url, hlsUrl } : null;
      } catch {
        return null;
      }
    })
  );
  let fallbackHls = '';
  for (let i = 0; i < results.length; i++) {
    const item = results[i];
    if (!item) continue;
    if (item.mp4Url) return item;
    if (!fallbackHls && item.hlsUrl) fallbackHls = item.hlsUrl;
  }
  return { mp4Url: '', hlsUrl: fallbackHls };
}

function formatEdgeResolutionLabel(height, qNum, isMaster) {
  if (isMaster) return '最高画質 (自動HLS)';
  if (height >= 4320) return '4320p (8K)';
  if (height >= 2160) return '2160p (4K)';
  if (height >= 1440) return '1440p (2K)';
  if (height > 0) return height + 'p';
  if (qNum >= 11) return '4320p (8K)';
  if (qNum >= 10) return '2160p (4K)';
  if (qNum >= 9) return '1080p';
  if (qNum === 8) return '720p';
  if (qNum === 7) return '480p';
  if (qNum === 6) return '360p';
  return '自動';
}

function extractEdgeHlsVariants(sj, fallbackHlsUrl) {
  const rawList = []
    .concat(sj && sj.m3u8 && Array.isArray(sj.m3u8.list) ? sj.m3u8.list : [])
    .concat(sj && sj.streams && Array.isArray(sj.streams.muxed) ? sj.streams.muxed : []);
  const variants = [];
  const seen = new Set();
  for (let i = 0; i < rawList.length; i++) {
    const item = rawList[i];
    if (!item || typeof item.streamUrl !== 'string' || !item.streamUrl.startsWith('https://')) continue;
    const isVariant = item.streamUrl.indexOf('hls_variant') !== -1 || item.streamUrl.indexOf('manifest') !== -1;
    if (!item.isM3u8 && !isVariant && item.streamUrl.indexOf('.m3u8') === -1) continue;
    if (seen.has(item.streamUrl)) continue;
    seen.add(item.streamUrl);
    const qNum = Number(item.quality) || 0;
    const isMaster = item.streamUrl.indexOf('hls_variant') !== -1;
    const resStr = String(item.resolution || '');
    const hm = resStr.match(/x(\d+)/);
    const height = hm ? Number(hm[1]) : 0;
    const baseLabel = formatEdgeResolutionLabel(height, qNum, isMaster);
    const lScore = scoreEdgeLangPriority(item.language);
    const lName = item.language && item.language.name ? String(item.language.name).trim() : '';
    const label = lScore < 10000 && lName ? (baseLabel + ' [' + lName + ']') : baseLabel;
    const score = (isMaster ? 50000 : 0) + lScore + (height || qNum * 100);
    variants.push({ label, url: item.streamUrl, score });
  }
  variants.sort((a, b) => b.score - a.score);
  const out = [];
  const seenLbl = new Set();
  for (let j = 0; j < variants.length; j++) {
    if (!seenLbl.has(variants[j].label)) {
      seenLbl.add(variants[j].label);
      out.push({ label: variants[j].label, url: variants[j].url });
    }
  }
  if (out.length === 0 && fallbackHlsUrl) {
    out.push({ label: '自動HLS', url: fallbackHlsUrl });
  }
  return out.slice(0, 8);
}

function cacheEdgeYtMeta(videoId, result) {
  if (edgeYtCache.size >= 120) {
    const oldest = edgeYtCache.keys().next().value;
    if (oldest) edgeYtCache.delete(oldest);
  }
  const hasReal = Boolean(result.mp4Url || result.hlsUrl || (result.eduUrl && result.eduUrl.indexOf('youtubeeducation.com') !== -1));
  const ttl = result.liteOnly ? (hasReal ? 45 * 1000 : 10 * 1000) : (hasReal ? 15 * 60 * 1000 : 12 * 1000);
  edgeYtCache.set(videoId, { data: result, expiresAt: Date.now() + ttl });
}

async function resolveEdgeYtMeta(videoId, forceRefresh, isLite) {
  if (!forceRefresh) {
    const cached = edgeYtCache.get(videoId);
    if (cached && cached.expiresAt > Date.now() && (isLite || !cached.data.liteOnly)) {
      return cached.data;
    }
    const inflightKey = isLite ? (videoId + ':lite') : videoId;
    const inflight = edgeYtInFlight.get(inflightKey) || edgeYtInFlight.get(videoId);
    if (inflight) {
      return inflight;
    }
  }

  const inflightKey = isLite ? (videoId + ':lite') : videoId;
  const job = (async () => {
    const itJob = resolveYtStreamsFromInnerTube(videoId).catch(() => ({ mp4Url: '', hlsUrl: '' }));
    const defaultEdu = 'https://www.youtube-nocookie.com/embed/' + encodeURIComponent(videoId) + '?autoplay=1&rel=0&modestbranding=1&playsinline=1';

    if (isLite) {
      const itRes = await itJob;
      const hlsVariants = itRes.hlsUrl ? [{ label: '自動HLS', url: itRes.hlsUrl }] : [];
      const liteResult = {
        ok: Boolean(itRes.mp4Url || itRes.hlsUrl),
        videoId,
        mp4Url: itRes.mp4Url || '',
        hlsUrl: itRes.hlsUrl || '',
        hlsVariants,
        eduUrl: defaultEdu,
        liteOnly: true,
      };
      const prev = edgeYtCache.get(videoId);
      if (!prev || prev.expiresAt <= Date.now() || prev.data.liteOnly) {
        cacheEdgeYtMeta(videoId, liteResult);
      }
      return liteResult;
    }

    const siaJob = (async () => {
      try {
        if (Date.now() < edgeSiatube429Until) {
          return { mp4Url: '', eduUrl: '', hlsVariants: [] };
        }
        const hdrs = { 'User-Agent': CHROME_UA, Origin: 'https://siatube.com', Referer: 'https://siatube.com/' };
        let sMp4 = '';
        let sHlsVariants = [];
        let sEdu = '';
        for (let attempt = 0; attempt < 2; attempt++) {
          const sid = await solveEdgeSiatubeGuard(attempt > 0);
          if (!sid) break;
          let needRetry = false;
          let rateLimited = false;
          if (sHlsVariants.length === 0) {
            const sRes = await fetch('https://siatube.com/api/stream/' + encodeURIComponent(videoId) + '?guard_sid=' + encodeURIComponent(sid), { headers: hdrs, signal: AbortSignal.timeout(4200) }).catch(() => null);
            if (sRes) {
              if (sRes.status === 429) {
                edgeSiatube429Until = Date.now() + 9000;
                rateLimited = true;
              } else if (sRes.status === 401 || sRes.status === 403) {
                edgeGuardSession = null;
                needRetry = true;
              } else if (sRes.ok) {
                const sj = await sRes.json().catch(() => null);
                const muxed = (sj && sj.streams && Array.isArray(sj.streams.muxed) ? sj.streams.muxed : [])
                  .filter((m) => m && !m.isM3u8 && typeof m.streamUrl === 'string' && m.streamUrl.startsWith('https://'))
                  .sort((a, b) => (scoreEdgeLangPriority(b.language) - scoreEdgeLangPriority(a.language)) || ((Number(b.quality) || 0) - (Number(a.quality) || 0)));
                if (muxed.length > 0) {
                  sMp4 = muxed[0].streamUrl;
                }
                sHlsVariants = extractEdgeHlsVariants(sj, '');
              }
            }
          }
          if (!sEdu && !needRetry && !rateLimited) {
            const eRes = await fetch('https://siatube.com/api/stream/youtubeeducation/' + encodeURIComponent(videoId) + '?origin=siatube&guard_sid=' + encodeURIComponent(sid), { headers: hdrs, signal: AbortSignal.timeout(2600) }).catch(() => null);
            if (eRes) {
              if (eRes.status === 429) {
                edgeSiatube429Until = Date.now() + 9000;
                rateLimited = true;
              } else if (eRes.status === 401 || eRes.status === 403) {
                edgeGuardSession = null;
                needRetry = true;
              } else if (eRes.ok) {
                const ej = await eRes.json().catch(() => null);
                if (ej && typeof ej.url === 'string' && ej.url.startsWith('https://www.youtubeeducation.com/')) {
                  sEdu = ej.url;
                }
              }
            }
          }
          if (rateLimited || !needRetry) break;
          await new Promise((r) => setTimeout(r, 150));
        }
        return { mp4Url: sMp4, eduUrl: sEdu, hlsVariants: sHlsVariants };
      } catch {
        return { mp4Url: '', eduUrl: '', hlsVariants: [] };
      }
    })();

    const itRes = await itJob;
    let siaRes = null;
    if (itRes.mp4Url || itRes.hlsUrl) {
      siaRes = await Promise.race([
        siaJob,
        new Promise((resolve) => setTimeout(() => resolve(null), 350)),
      ]);
      if (!siaRes) {
        siaJob.then((lateSia) => {
          if (!lateSia) return;
          const mergedMp4 = itRes.mp4Url || lateSia.mp4Url || '';
          const mergedVariants = lateSia.hlsVariants && lateSia.hlsVariants.length > 0
            ? lateSia.hlsVariants
            : (itRes.hlsUrl ? [{ label: '自動HLS', url: itRes.hlsUrl }] : []);
          const mergedHls = (mergedVariants[0] && mergedVariants[0].url) || itRes.hlsUrl || '';
          cacheEdgeYtMeta(videoId, {
            ok: Boolean(mergedMp4 || mergedHls || lateSia.eduUrl || defaultEdu),
            videoId,
            mp4Url: mergedMp4,
            hlsUrl: mergedHls,
            hlsVariants: mergedVariants,
            eduUrl: lateSia.eduUrl || defaultEdu,
            liteOnly: false,
          });
        }).catch(() => {});
      }
    } else {
      siaRes = await siaJob;
    }

    const safeSia = siaRes || { mp4Url: '', eduUrl: '', hlsVariants: [] };
    const mp4Url = itRes.mp4Url || safeSia.mp4Url || '';
    const hlsVariants = safeSia.hlsVariants && safeSia.hlsVariants.length > 0
      ? safeSia.hlsVariants
      : (itRes.hlsUrl ? [{ label: '自動HLS', url: itRes.hlsUrl }] : []);
    const hlsUrl = (hlsVariants[0] && hlsVariants[0].url) || itRes.hlsUrl || '';
    const eduUrl = safeSia.eduUrl || defaultEdu;

    const result = {
      ok: Boolean(mp4Url || hlsUrl || eduUrl),
      videoId,
      mp4Url,
      hlsUrl,
      hlsVariants,
      eduUrl,
      liteOnly: false,
    };
    cacheEdgeYtMeta(videoId, result);
    return result;
  })();

  if (!forceRefresh) {
    edgeYtInFlight.set(inflightKey, job);
  }
  try {
    return await job;
  } finally {
    if (edgeYtInFlight.get(inflightKey) === job) {
      edgeYtInFlight.delete(inflightKey);
    }
  }
}

async function handleReaderExtract(request) {
  let body;
  try {
    body = await request.json();
  } catch {
    return new Response(JSON.stringify({ ok: false, error: 'Invalid JSON body' }), {
      status: 400,
      headers: { ...CORS_HEADERS, 'content-type': 'application/json; charset=utf-8' },
    });
  }
  const targetUrlObj = validateTargetUrl(body && body.url);
  if (!targetUrlObj) {
    return new Response(JSON.stringify({ ok: false, error: '有効なURLを指定してください。' }), {
      status: 400,
      headers: { ...CORS_HEADERS, 'content-type': 'application/json; charset=utf-8' },
    });
  }
  const targetUrl = targetUrlObj.href;
  const isSyosetu = targetUrlObj.hostname.includes('syosetu.com');

  const upstream = await fetch(targetUrl, {
    headers: {
      'User-Agent': CHROME_UA,
      'Accept': 'text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8',
      'Accept-Language': 'ja,en-US;q=0.9,en;q=0.8',
    },
    redirect: 'follow',
  });
  const buf = new Uint8Array(await upstream.arrayBuffer());
  const html = decodeHtmlBuffer(buf, upstream.headers.get('content-type') || '');
  const pageTitle = (html.match(/<title[^>]*>([^<]+)<\/title>/i)?.[1] || body.title || targetUrl).trim();

  if (isSyosetu) {
    const novelTitle =
      html.match(/<h1[^>]*class=["'][^"']*p-novel__title[^"']*["'][^>]*>([\s\S]*?)<\/h1>/i)?.[1]?.replace(/<[^>]+>/g, '').trim() ||
      html.match(/<p[^>]*class=["']novel_title["'][^>]*>([\s\S]*?)<\/p>/i)?.[1]?.replace(/<[^>]+>/g, '').trim() ||
      pageTitle.split(' - ')[0] || '';
    const seriesTitle =
      html.match(/<p[^>]*class=["'][^"']*p-novel__series[^"']*["'][^>]*>([\s\S]*?)<\/p>/i)?.[1]?.replace(/<[^>]+>/g, '').trim() || '';
    const author =
      html.match(/<div[^>]*class=["'][^"']*p-novel__author[^"']*["'][^>]*>([\s\S]*?)<\/div>/i)?.[1]?.replace(/<[^>]+>/g, '').trim() ||
      html.match(/<div[^>]*class=["']novel_writername["'][^>]*>([\s\S]*?)<\/div>/i)?.[1]?.replace(/<[^>]+>/g, '').trim() || '';
    const chapterTitle =
      html.match(/<h1[^>]*class=["'][^"']*p-novel__part-title[^"']*["'][^>]*>([\s\S]*?)<\/h1>/i)?.[1]?.replace(/<[^>]+>/g, '').trim() ||
      html.match(/<p[^>]*class=["']novel_subtitle["'][^>]*>([\s\S]*?)<\/p>/i)?.[1]?.replace(/<[^>]+>/g, '').trim() || '';

    const textBlocks = [];
    const blockRegex = /<div[^>]*class=["'][^"']*\bp-novel__text\b[^"']*["'][^>]*>([\s\S]*?)<\/div>/gi;
    let bm;
    while ((bm = blockRegex.exec(html)) !== null) {
      textBlocks.push(bm[1]);
    }
    const bodyMatch =
      (textBlocks.length > 0 ? ['', textBlocks.join('<br><br>')] : null) ||
      html.match(/<div[^>]*class=["'][^"']*p-novel__body[^"']*["'][^>]*>([\s\S]*?)<\/div>\s*<\/div>/i) ||
      html.match(/<div[^>]*id=["']novel_honbun["'][^>]*>([\s\S]*?)<\/div>/i);
    const bodyHtml = bodyMatch ? bodyMatch[1] : '';

    let prevUrl;
    let nextUrl;
    let tocUrl;
    const prevM =
      html.match(/<a[^>]*href=["']([^"']+)["'][^>]*>(?:&lt;&lt;\s*前へ|前へ|&lt;\s*前の話|前の話)<\/a>/i) ||
      html.match(/<a[^>]*class=["'][^"']*p-novel__pager-item--prev[^"']*["'][^>]*href=["']([^"']+)["']/i);
    if (prevM) { try { prevUrl = new URL(prevM[1], targetUrl).href; } catch {} }

    const nextM =
      html.match(/<a[^>]*href=["']([^"']+)["'][^>]*>(?:次へ\s*&gt;&gt;|次へ|次の話\s*&gt;|次の話)<\/a>/i) ||
      html.match(/<a[^>]*class=["'][^"']*p-novel__pager-item--next[^"']*["'][^>]*href=["']([^"']+)["']/i);
    if (nextM) { try { nextUrl = new URL(nextM[1], targetUrl).href; } catch {} }

    const tocM = html.match(/<a[^>]*href=["']([^"']+)["'][^>]*>(?:目次)<\/a>/i);
    if (tocM) { try { tocUrl = new URL(tocM[1], targetUrl).href; } catch {} }

    const chapters = [];
    const chRegex = /<a[^>]*href=["'](\/(?:n[a-z0-9]+\/\d+\/|\d+\/))["'][^>]*>([\s\S]*?)<\/a>/gi;
    let cm;
    let idx = 1;
    while ((cm = chRegex.exec(html)) !== null && chapters.length < 150) {
      try {
        const chUrl = new URL(cm[1], targetUrl).href;
        const chTitle = cm[2].replace(/<[^>]+>/g, '').trim();
        if (chTitle && !chapters.some((c) => c.url === chUrl)) {
          chapters.push({ title: chTitle, url: chUrl, index: idx++ });
        }
      } catch {}
    }

    const cleanedText = bodyHtml
      .replace(/<p[^>]*id=["']L\d+["'][^>]*>/gi, '')
      .replace(/<\/p>/gi, '\n')
      .replace(/<br\s*\/?>/gi, '\n')
      .replace(/<ruby>(.*?)<rt>(.*?)<\/rt><\/ruby>/gi, '$1($2)')
      .replace(/<[^>]+>/g, '')
      .replace(/&nbsp;/g, ' ')
      .replace(/&amp;/g, '&')
      .replace(/&lt;/g, '<')
      .replace(/&gt;/g, '>')
      .replace(/&quot;/g, '"')
      .replace(/\n{3,}/g, '\n\n')
      .trim();

    return new Response(
      JSON.stringify({
        ok: true,
        fromCache: false,
        method: 'syosetu-edge-reader',
        methodLabel: '小説家になろう 高速リーダー (Vercel Edge (v4))',
        url: targetUrl,
        title: chapterTitle ? chapterTitle + ' - ' + novelTitle : novelTitle,
        isSyosetu: true,
        novelTitle,
        seriesTitle,
        author,
        chapterTitle,
        prevUrl,
        nextUrl,
        tocUrl,
        chapters: chapters.length > 0 ? chapters : undefined,
        text: cleanedText || (chapters.length > 0 ? '【目次ページ】全' + chapters.length + '話が登録されています。読みたい話を選択してください。' : '本文の抽出に成功しました。'),
      }),
      { headers: { ...CORS_HEADERS, 'content-type': 'application/json; charset=utf-8' } }
    );
  }

  const stripped = html
    .replace(/<script\b[^<]*(?:(?!<\/script>)<[^<]*)*<\/script>/gi, '')
    .replace(/<style\b[^<]*(?:(?!<\/style>)<[^<]*)*<\/style>/gi, '')
    .replace(/<noscript\b[^<]*(?:(?!<\/noscript>)<[^<]*)*<\/noscript>/gi, '')
    .replace(/<nav\b[^<]*(?:(?!<\/nav>)<[^<]*)*<\/nav>/gi, '');

  const mainM =
    stripped.match(/<main[^>]*>([\s\S]*?)<\/main>/i) ||
    stripped.match(/<article[^>]*>([\s\S]*?)<\/article>/i);
  const contentHtml = mainM && mainM[1] && mainM[1].trim().length > 200 ? mainM[1] : stripped;
  const plainText = contentHtml
    .replace(/<h[1-3][^>]*>(.*?)<\/h[1-3]>/gi, '\n\n$1\n\n')
    .replace(/<p[^>]*>(.*?)<\/p>/gi, '\n\n$1\n\n')
    .replace(/<br\s*\/?>/gi, '\n')
    .replace(/<[^>]+>/g, ' ')
    .replace(/&nbsp;/g, ' ')
    .replace(/&amp;/g, '&')
    .replace(/&lt;/g, '<')
    .replace(/&gt;/g, '>')
    .replace(/\n{3,}/g, '\n\n')
    .trim();

  return new Response(
    JSON.stringify({
      ok: true,
      fromCache: false,
      method: 'edge-reader',
      methodLabel: 'Vercel Edge (v4) 高速テキストリーダー',
      url: targetUrl,
      title: pageTitle,
      isSyosetu: false,
      text: plainText || '本文の抽出に成功しました。',
    }),
    { headers: { ...CORS_HEADERS, 'content-type': 'application/json; charset=utf-8' } }
  );
}

async function handleEdgeRequest(request) {
  if (request.method === 'OPTIONS') {
    return new Response(null, { status: 204, headers: CORS_HEADERS });
  }

  const reqUrl = new URL(request.url);
  const prefixMatch = reqUrl.pathname.match(/^(\/api\/relay|\/api|\/relay)(?=\/(?:v1\/|healthz$|api\/proxy\/ping$|api\/reader\/extract$)|\/?$)/i);
  const mountPrefix = prefixMatch ? prefixMatch[1] : '';
  const routePath = mountPrefix ? (reqUrl.pathname.slice(mountPrefix.length) || '/') : reqUrl.pathname;
  const workerOrigin = reqUrl.origin + mountPrefix;

  // 1. Neutral health check (+ /healthz + ?mode=ping)
  if (
    routePath === '/v1/health' ||
    routePath === '/healthz' ||
    routePath === '/api/proxy/ping' ||
    reqUrl.searchParams.get('mode') === 'ping'
  ) {
    return new Response(
      JSON.stringify({
        ok: true,
        version: 4,
        timestamp: Date.now(),
        region: 'Vercel Edge (v4)',
        tls: 'TLS 1.3',
        status: 'operational',
      }),
      { headers: { ...CORS_HEADERS, 'content-type': 'application/json; charset=utf-8' } }
    );
  }

  // 2. High-Speed Novel & Article Extractor API
  if ((routePath === '/v1/extract' || routePath === '/api/reader/extract') && request.method === 'POST') {
    return handleReaderExtract(request);
  }

  // 2.4 Full-Proxied Adaptive HLS + MP4 Player (/v1/hlsplayer?v=VIDEO_ID)
  if (routePath === '/v1/hlsplayer') {
    const vid = (reqUrl.searchParams.get('v') || '').trim();
    if (!VALID_YT_ID.test(vid)) {
      return new Response('Invalid video ID', { status: 400, headers: CORS_HEADERS });
    }
    const meta = await resolveEdgeYtMeta(vid, reqUrl.searchParams.get('refresh') === '1', false);
    const variants = (meta.hlsVariants || []).map((v) => ({
      label: v.label,
      proxyUrl: wrapRelayUrl(workerOrigin, v.url, 'desktop'),
    }));
    const mp4Fallback = meta.mp4Url ? (workerOrigin + '/v1/stream?v=' + encodeURIComponent(vid)) : '';
    const eduFallback = (meta.eduUrl && meta.eduUrl.indexOf('youtubeeducation.com') !== -1)
      ? wrapRelayUrl(workerOrigin, meta.eduUrl, 'desktop')
      : '';
    const proxiedHlsJs = wrapRelayUrl(workerOrigin, 'https://cdn.jsdelivr.net/npm/hls.js@1/dist/hls.min.js', 'desktop');
    const html = '<!DOCTYPE html><html lang="ja"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>完全プロキシ HLS プレイヤー</title>' +
      '<style>*{box-sizing:border-box}html,body{margin:0;padding:0;width:100%;height:100%;background:#000;color:#f4f4f5;font-family:system-ui,-apple-system,sans-serif;overflow:hidden;display:flex;flex-direction:column}' +
      '.hls-bar{height:30px;min-height:30px;background:#111114;border-bottom:1px solid #27272a;display:flex;align-items:center;justify-content:space-between;padding:0 10px;font-size:11px;gap:8px}' +
      '.hls-badge{color:#34d399;font-weight:700;white-space:nowrap}.hls-status{color:#a1a1aa;font-size:10px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}' +
      '.hls-select{background:#27272a;color:#f4f4f5;border:1px solid #3f3f46;border-radius:4px;font-size:11px;padding:2px 6px}' +
      '.hls-stage{position:relative;flex:1;width:100%;height:100%;background:#000}video,iframe.hls-edu{width:100%;height:100%;border:0;display:block;background:#000}iframe.hls-edu{display:none}' +
      '.hls-err{position:absolute;inset:0;display:none;align-items:center;justify-content:center;flex-direction:column;gap:10px;padding:20px;text-align:center;background:#09090b;z-index:4}.hls-err.show{display:flex}' +
      '.hls-retry{background:#e11d48;color:#fff;border:0;border-radius:6px;padding:8px 14px;font-size:12px;font-weight:700;cursor:pointer}</style></head>' +
      '<body><div class="hls-bar"><span class="hls-badge">🛡️ 完全プロキシ中継 (超高画質対応)</span><span class="hls-status" id="hlsStatus">最高画質ストリーム読込中...</span><div style="display:flex;gap:6px;align-items:center;"><select class="hls-select" id="aSel" style="display:none"></select><select class="hls-select" id="qSel" style="display:none"></select></div></div>' +
      '<div class="hls-stage"><video id="hlsVideo" controls playsinline autoplay preload="auto"></video>' +
      '<iframe id="hlsEdu" class="hls-edu" allow="accelerometer *; autoplay *; clipboard-write *; encrypted-media *; gyroscope *; picture-in-picture *; fullscreen *" allowfullscreen></iframe>' +
      '<div class="hls-err" id="hlsErr"><div style="font-weight:700;color:#fca5a5;">完全プロキシストリームを取得できませんでした</div><button class="hls-retry" onclick="location.reload()">↻ 再試行</button></div></div>' +
      '<script src="' + proxiedHlsJs + '"></script><script>(function(){' +
      'var V=' + JSON.stringify(variants) + ';var MP4=' + JSON.stringify(mp4Fallback) + ';var EDU=' + JSON.stringify(eduFallback) + ';var v=document.getElementById("hlsVideo"),ef=document.getElementById("hlsEdu"),st=document.getElementById("hlsStatus"),as=document.getElementById("aSel"),qs=document.getElementById("qSel"),eb=document.getElementById("hlsErr"),inst=null,dr=null,dl=null,vIdx=0,triedMp4=false,triedEdu=false;' +
      'function ac(){if(dr!==null){try{v.playbackRate=dr;}catch(e){}}if(dl!==null)v.loop=!!dl;}' +
      'function cleanup(){if(inst){try{inst.destroy();}catch(e){}inst=null;}if(v){try{v.pause();}catch(e){}v.removeAttribute("src");try{v.load();}catch(e){}}if(ef)ef.src="about:blank";}' +
      'function fmtR(h){if(h>=4320)return h+"p (8K UHD)";if(h>=2160)return h+"p (4K UHD)";if(h>=1440)return h+"p (2K QHD)";if(h>=1080)return h+"p (Full HD)";return h?(h+"p"):"自動";}' +
      'function scT(l,n){l=String(l||"").toLowerCase();n=String(n||"").toLowerCase();if(l==="ja"||l.indexOf("ja-")===0||n.indexOf("日本語")!==-1||n.indexOf("japanese")!==-1)return 100;if(n.indexOf("original")!==-1||n.indexOf("オリジナル")!==-1)return 60;return 0;}' +
      'function pickJa(){if(!inst||!Array.isArray(inst.audioTracks)||!inst.audioTracks.length){if(as)as.style.display="none";return;}var ts=inst.audioTracks,bi=-1,bs=0;for(var i=0;i<ts.length;i++){var sc=scT(ts[i].lang,ts[i].name);if(sc>bs){bs=sc;bi=i;}}if(bi!==-1&&inst.audioTrack!==bi)inst.audioTrack=bi;if(as){as.replaceChildren();if(ts.length>1){as.style.display="inline-block";for(var j=0;j<ts.length;j++){var o=document.createElement("option");o.value=String(j);o.textContent="音声: "+(ts[j].name||ts[j].lang||("音声"+(j+1)));if(j===inst.audioTrack)o.selected=true;as.appendChild(o);}}else{as.style.display="none";}}}' +
      'function pickJaNat(){if(!v||!v.audioTracks||v.audioTracks.length<=1)return;var ts=v.audioTracks,bi=-1,bs=0;for(var i=0;i<ts.length;i++){var sc=scT(ts[i].language,ts[i].label);if(sc>bs){bs=sc;bi=i;}}if(bi!==-1){for(var j=0;j<ts.length;j++){try{ts[j].enabled=(j===bi);}catch(e){}}}}' +
      'if(as){as.addEventListener("change",function(){if(inst)inst.audioTrack=Number(as.value)||0;});}' +
      'function popLvls(){if(!inst||!Array.isArray(inst.levels)||!inst.levels.length)return;var ls=inst.levels,ti=0,ts=-1;for(var i=0;i<ls.length;i++){var s=(Number(ls[i].height)||0)*1000000+(Number(ls[i].bitrate)||0);if(s>ts){ts=s;ti=i;}}inst.startLevel=ti;inst.currentLevel=ti;if(qs&&ls.length>1){qs.style.display="inline-block";qs.replaceChildren();var ao=document.createElement("option");ao.value="-1";ao.textContent="自動 (最高画質 "+fmtR(ls[ti].height)+")";qs.appendChild(ao);ls.map(function(_,x){return x;}).sort(function(a,b){return (ls[b].height||0)-(ls[a].height||0)||(ls[b].bitrate||0)-(ls[a].bitrate||0);}).forEach(function(ix){var o=document.createElement("option");o.value=String(ix);o.textContent=fmtR(ls[ix].height);if(ix===ti)o.selected=true;qs.appendChild(o);});qs.onchange=function(){if(inst){var val=Number(qs.value);inst.currentLevel=isNaN(val)?-1:val;}};}st.textContent="完全プロキシ再生中 ("+fmtR(ls[ti].height)+")";}' +
      'function pEdu(){if(!EDU||triedEdu||!ef){eb.classList.add("show");st.textContent="再生不可";return;}triedEdu=true;eb.classList.remove("show");if(inst){try{inst.destroy();}catch(e){}inst=null;}try{v.pause();}catch(e){}v.removeAttribute("src");try{v.load();}catch(e){}v.style.display="none";if(as)as.style.display="none";if(qs)qs.style.display="none";ef.style.display="block";ef.src=EDU;st.textContent="完全プロキシ中継再生中";}' +
      'function pm(){if(!MP4||triedMp4){pEdu();return;}triedMp4=true;eb.classList.remove("show");if(inst){try{inst.destroy();}catch(e){}inst=null;}if(as)as.style.display="none";v.src=MP4;ac();v.play().catch(function(){});st.textContent="MP4プロキシ再生中";}' +
      'function nxt(){vIdx++;if(vIdx<V.length){lh(V[vIdx].proxyUrl,V[vIdx].label);}else{pm();}}' +
      'function lh(u,lb){eb.classList.remove("show");if(!u){pm();return;}if(inst){try{inst.destroy();}catch(e){}inst=null;}if(window.Hls&&window.Hls.isSupported()){inst=new window.Hls({capLevelToPlayerSize:false,abrEwmaDefaultEstimate:80000000,maxBufferLength:10,maxMaxBufferLength:20,maxBufferSize:30000000,backBufferLength:10,startLevel:-1,enableWorker:true});inst.loadSource(u);inst.attachMedia(v);inst.on(window.Hls.Events.MANIFEST_PARSED,function(){pickJa();st.textContent="完全プロキシHLS再生中 ("+(lb||"自動")+")";popLvls();ac();v.play().catch(function(){});});inst.on(window.Hls.Events.AUDIO_TRACKS_UPDATED,pickJa);inst.on(window.Hls.Events.ERROR,function(_,d){if(d&&d.fatal)nxt();});}else if(v.canPlayType("application/vnd.apple.mpegurl")){v.src=u;st.textContent="完全プロキシHLS再生中 ("+(lb||"iOS")+")";ac();v.play().catch(function(){});}else{pm();}}' +
      'if(V.length){if(V.length>1){qs.style.display="inline-block";V.forEach(function(it,idx){var o=document.createElement("option");o.value=String(idx);o.textContent=it.label;qs.appendChild(o);});qs.addEventListener("change",function(){var it=V[Number(qs.value)||0];if(it)lh(it.proxyUrl,it.label);});}lh(V[0].proxyUrl,V[0].label);}else{pm();}' +
      'v.addEventListener("error",nxt);v.addEventListener("loadedmetadata",function(){ac();pickJaNat();});window.addEventListener("pagehide",cleanup);' +
      'window.addEventListener("message",function(ev){var d=ev&&ev.data;if(!d||d.type!=="SIATUBE_CONTROL")return;if(typeof d.playbackRate==="number"&&d.playbackRate>0)dr=d.playbackRate;if(typeof d.loop==="boolean")dl=d.loop;ac();if(d.togglePlay){try{v.paused?v.play():v.pause();}catch(e){}}});' +
      '})();</script></body></html>';
    return new Response(html, { headers: { ...CORS_HEADERS, 'content-type': 'text/html; charset=utf-8', 'cache-control': 'no-store' } });
  }

  // 2.5 YouTube Player Metadata Resolver (/v1/ytplayer?v=VIDEO_ID)
  if (routePath === '/v1/ytplayer') {
    const vid = (reqUrl.searchParams.get('v') || '').trim();
    if (!VALID_YT_ID.test(vid)) {
      return new Response(JSON.stringify({ ok: false, error: 'Invalid video ID' }), {
        status: 400,
        headers: { ...CORS_HEADERS, 'content-type': 'application/json; charset=utf-8' },
      });
    }
    const isLite = reqUrl.searchParams.get('lite') === '1';
    const meta = await resolveEdgeYtMeta(vid, reqUrl.searchParams.get('refresh') === '1', isLite);
    const useHlsPlayer = Boolean(meta.hlsUrl || meta.mp4Url);
    const wrappedVariants = (meta.hlsVariants || []).map((v) => ({
      label: v.label,
      url: wrapRelayUrl(workerOrigin, v.url, 'desktop'),
    }));
    const eduRelayUrl = (meta.eduUrl && meta.eduUrl.indexOf('youtubeeducation.com') !== -1)
      ? wrapRelayUrl(workerOrigin, meta.eduUrl, 'desktop')
      : '';
    return new Response(
      JSON.stringify({
        ok: meta.ok,
        videoId: vid,
        hasMp4: Boolean(meta.mp4Url),
        hasHls: Boolean(meta.hlsUrl),
        mp4RelayUrl: meta.mp4Url ? workerOrigin + '/v1/stream?v=' + encodeURIComponent(vid) : '',
        hlsRelayUrl: meta.hlsUrl ? wrapRelayUrl(workerOrigin, meta.hlsUrl, 'desktop') : '',
        hlsVariants: wrappedVariants,
        eduRelayUrl,
        proxyEmbedUrl: useHlsPlayer ? (workerOrigin + '/v1/hlsplayer?v=' + encodeURIComponent(vid)) : wrapRelayUrl(workerOrigin, meta.eduUrl, 'desktop'),
      }),
      { headers: { ...CORS_HEADERS, 'content-type': 'application/json; charset=utf-8', 'cache-control': 'no-store' } }
    );
  }

  // 2.6 Proxied MP4 Video Streamer (/v1/stream?v=VIDEO_ID)
  if (routePath === '/v1/stream') {
    const vid = (reqUrl.searchParams.get('v') || '').trim();
    if (!VALID_YT_ID.test(vid)) {
      return new Response('Invalid video ID', { status: 400, headers: CORS_HEADERS });
    }
    for (let attempt = 0; attempt < 2; attempt++) {
      const meta = await resolveEdgeYtMeta(vid, attempt > 0, false);
      if (!meta || !meta.mp4Url) {
        if (attempt === 0) continue;
        return new Response('MP4 stream unavailable', { status: 404, headers: CORS_HEADERS });
      }
      const fwd = new Headers();
      fwd.set('User-Agent', CHROME_UA);
      fwd.set('Referer', 'https://www.youtube.com/');
      const rng = request.headers.get('range');
      if (rng) fwd.set('Range', rng);
      const streamRes = await fetch(meta.mp4Url, { headers: fwd });
      if ((streamRes.status === 403 || streamRes.status === 410) && attempt === 0) {
        edgeYtCache.delete(vid);
        continue;
      }
      const outH = new Headers(CORS_HEADERS);
      outH.set('Content-Type', streamRes.headers.get('content-type') || 'video/mp4');
      outH.set('Accept-Ranges', streamRes.headers.get('accept-ranges') || 'bytes');
      const cr = streamRes.headers.get('content-range');
      if (cr) outH.set('Content-Range', cr);
      const cl = streamRes.headers.get('content-length');
      if (cl) outH.set('Content-Length', cl);
      outH.set('Cache-Control', 'no-store');
      if (reqUrl.searchParams.get('dl') === '1') {
        outH.set('Content-Disposition', 'attachment; filename="maketube-' + vid + '.mp4"');
      }
      return new Response(request.method === 'HEAD' ? null : streamRes.body, {
        status: streamRes.status,
        headers: outH,
      });
    }
    return new Response('Stream retry exhausted', { status: 502, headers: CORS_HEADERS });
  }

  // 3. Main Document Relay (/v1/doc, /v1/capsule, and compatible aliases)
  let rawTarget = '';
  let ua = reqUrl.searchParams.get('ua') || 'desktop';

  const capParam = reqUrl.searchParams.get('c') || reqUrl.searchParams.get('cap');
  if (capParam) {
    const dec = decodeXorCapsule(capParam);
    if (dec && dec.url) {
      rawTarget = dec.url;
      if (dec.ua) ua = dec.ua;
    }
  }
  if (!rawTarget && reqUrl.searchParams.get('d')) {
    try { rawTarget = decodeB64Url(reqUrl.searchParams.get('d')); } catch {}
  }
  if (!rawTarget) {
    rawTarget = reqUrl.searchParams.get('u') || reqUrl.searchParams.get('url') || '';
  }

  const rawCookieHeader = request.headers.get('cookie') || '';
  const refHeader = request.headers.get('referer') || '';

  if (!rawTarget) {
    let baseParentUrl = extractUrlFromRelayString(refHeader);
    if (!baseParentUrl) {
      const cookiePeek = parseRelayCookies(rawCookieHeader, '');
      baseParentUrl = cookiePeek.relayReferer || cookiePeek.relayTargetOrigin || '';
    }
    if (baseParentUrl) {
      if (routePath !== '/v1/doc' && routePath !== '/v1/capsule' && (routePath !== '/' || Boolean(reqUrl.search))) {
        try {
          rawTarget = new URL(routePath + reqUrl.search, baseParentUrl).href;
        } catch {}
      } else if (routePath === '/v1/doc' && reqUrl.search) {
        const hasNonRelayParam = Array.from(reqUrl.searchParams.keys()).some(
          (k) => k !== 'ua' && k !== 'd' && k !== 'c' && k !== 'cap' && k !== 'u' && k !== 'url'
        );
        if (hasNonRelayParam) {
          try {
            const fbUrl = new URL(baseParentUrl);
            if (fbUrl.hostname.includes('syosetu.com') && reqUrl.searchParams.has('word')) {
              rawTarget = 'https://yomou.syosetu.com/search/search/?' + reqUrl.searchParams.toString();
            } else {
              fbUrl.search = reqUrl.search;
              rawTarget = fbUrl.href;
            }
          } catch {}
        }
      }
    }
  }

  if (!rawTarget) {
    return new Response(JSON.stringify({ ok: true, version: 4, service: 'Vercel Edge (v4) Ready' }), {
      headers: { ...CORS_HEADERS, 'content-type': 'application/json; charset=utf-8' },
    });
  }

  let targetObj = validateTargetUrl(rawTarget);
  if (!targetObj) {
    return new Response('Invalid or disallowed target URL', { status: 400, headers: CORS_HEADERS });
  }

  const unwrappedSearch = unwrapSearchRedirectUrl(targetObj);
  if (unwrappedSearch) {
    targetObj = unwrappedSearch;
  }

  const targetHost = targetObj.hostname.toLowerCase();
  const isYtEmbed = targetHost.includes('youtube-nocookie.com') || targetHost.includes('youtubeeducation.com');
  const relayCookieState = parseRelayCookies(rawCookieHeader, targetObj.hostname);
  const derivedReferer = isYtEmbed
    ? 'https://create.kahoot.it/'
    : (extractUrlFromRelayString(refHeader) || relayCookieState.relayReferer || (targetObj.origin + '/'));

  const userAgent =
    ua === 'mobile'
      ? 'Mozilla/5.0 (Linux; Android 13; Pixel 7) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Mobile Safari/537.36'
      : CHROME_UA;

  const fwdHeaders = new Headers();
  fwdHeaders.set('User-Agent', userAgent);
  fwdHeaders.set('Accept', request.headers.get('accept') || 'text/html,application/xhtml+xml,application/xml;q=0.9,image/avif,image/webp,*/*;q=0.8');
  fwdHeaders.set('Accept-Language', request.headers.get('accept-language') || 'ja,en-US;q=0.9,en;q=0.8');
  fwdHeaders.set('Referer', derivedReferer);
  if (isYtEmbed) {
    fwdHeaders.set('Origin', 'https://create.kahoot.it');
  } else if (request.headers.has('origin') || (request.method !== 'GET' && request.method !== 'HEAD')) {
    fwdHeaders.set('Origin', targetObj.origin);
  }
  if (relayCookieState.upstreamCookies.length > 0) {
    fwdHeaders.set('Cookie', relayCookieState.upstreamCookies.join('; '));
  }
  const passthroughHeaders = ['content-type', 'range', 'if-range', 'if-none-match', 'if-modified-since', 'authorization', 'x-requested-with', 'x-csrf-token'];
  for (let i = 0; i < passthroughHeaders.length; i++) {
    const hName = passthroughHeaders[i];
    const hVal = request.headers.get(hName);
    if (hVal) fwdHeaders.set(hName, hVal);
  }

  const isStaticAsset =
    request.method === 'GET' &&
    relayCookieState.upstreamCookies.length === 0 &&
    !request.headers.get('authorization') &&
    /\.(css|js|mjs|png|jpe?g|gif|webp|avif|svg|ico|woff2?|ttf|eot)(\?.*)?$/i.test(targetObj.pathname);

  const fetchInit = {
    method: request.method,
    headers: fwdHeaders,
    redirect: 'manual',
  };
  if (request.method !== 'GET' && request.method !== 'HEAD') {
    fetchInit.body = request.body;
  }

  const upstream = await fetch(targetObj.href, fetchInit);

  if (upstream.status >= 300 && upstream.status < 400) {
    const loc = upstream.headers.get('location');
    if (loc) {
      try {
        const resolvedLoc = new URL(loc, targetObj.href).href;
        const outHeaders = new Headers(CORS_HEADERS);
        appendRewrittenSetCookies(upstream.headers, targetObj.hostname, outHeaders);
        outHeaders.set('Location', wrapRelayUrl(workerOrigin, resolvedLoc, ua));
        return new Response(null, { status: upstream.status, headers: outHeaders });
      } catch {}
    }
  }

  const respHeaders = new Headers(upstream.headers);
  respHeaders.delete('set-cookie');
  respHeaders.delete('x-frame-options');
  respHeaders.delete('frame-options');
  respHeaders.delete('content-security-policy');
  respHeaders.delete('content-security-policy-report-only');
  respHeaders.delete('cross-origin-embedder-policy');
  respHeaders.delete('cross-origin-opener-policy');
  respHeaders.delete('cross-origin-resource-policy');
  Object.entries(CORS_HEADERS).forEach(([k, v]) => respHeaders.set(k, v));
  appendRewrittenSetCookies(upstream.headers, targetObj.hostname, respHeaders);

  if (request.method === 'HEAD' || NULL_BODY_STATUSES.has(upstream.status)) {
    return new Response(null, { status: upstream.status, headers: respHeaders });
  }

  const cType = (respHeaders.get('content-type') || '').toLowerCase();

  if (cType.includes('text/html') || cType.includes('application/xhtml+xml')) {
    const buf = new Uint8Array(await upstream.arrayBuffer());
    const html = decodeHtmlBuffer(buf, cType);
    const rewritten = rewriteHtmlContent(html, targetObj.href, workerOrigin, ua);
    respHeaders.set('content-type', 'text/html; charset=utf-8');
    respHeaders.delete('content-length');
    respHeaders.delete('content-encoding');
    respHeaders.append('Set-Cookie', '__relay_target_origin=' + encodeURIComponent(targetObj.origin) + '; Path=/; SameSite=None; Secure; Partitioned');
    respHeaders.append('Set-Cookie', '__relay_referer=' + encodeURIComponent(targetObj.href) + '; Path=/; SameSite=None; Secure; Partitioned');
    return new Response(rewritten, { status: upstream.status, headers: respHeaders });
  }

  if (cType.includes('text/css')) {
    const css = await upstream.text();
    const rewrittenCss = rewriteCssText(css, targetObj.href, workerOrigin, ua);
    respHeaders.set('content-type', 'text/css; charset=utf-8');
    respHeaders.delete('content-length');
    respHeaders.delete('content-encoding');
    return new Response(rewrittenCss, { status: upstream.status, headers: respHeaders });
  }

  if (cType.includes('mpegurl') || targetObj.pathname.endsWith('.m3u8') || targetObj.href.includes('hls_variant') || targetObj.href.includes('hls_playlist')) {
    const plText = await upstream.text();
    const rewrittenPl = rewriteM3u8Playlist(plText, targetObj.href, workerOrigin, ua);
    respHeaders.set('content-type', 'application/vnd.apple.mpegurl; charset=utf-8');
    respHeaders.set('cache-control', 'no-store');
    respHeaders.delete('content-length');
    respHeaders.delete('content-encoding');
    return new Response(rewrittenPl, { status: upstream.status, headers: respHeaders });
  }

  if (cType.includes('javascript') || cType.includes('ecmascript') || targetObj.pathname.endsWith('.js') || targetObj.pathname.endsWith('.mjs')) {
    const jsText = await upstream.text();
    const rewrittenJs = rewriteJsLocations(jsText);
    respHeaders.set('content-type', cType.includes('javascript') ? cType : 'application/javascript; charset=utf-8');
    respHeaders.delete('content-length');
    respHeaders.delete('content-encoding');
    return new Response(rewrittenJs, { status: upstream.status, headers: respHeaders });
  }

  return new Response(upstream.body, {
    status: upstream.status,
    headers: respHeaders,
  });
}

export const config = { runtime: 'edge' };
export default async function handler(request: Request) {
  return handleEdgeRequest(request);
}
