/* robot.mjs: robot notifikasi Arah Pasar untuk GitHub Actions. Dibuat otomatis, jangan diubah manual */
/* ===== Mesin sinyal XAUUSD =====
   Order stop searah tren besar: Buy Stop di titik tertinggi / Sell Stop di titik terendah 288 candle M5 terakhir (sekitar 1 hari),
   hanya kalau H4 dan H1 kompak (lihat gate). Tiap sinyal diberi skor 0-5 (ciri). sk = [skor minimal supaya dikirim, skor minimal untuk lot penuh]. Lot penuh juga kalau tren harian yang kuat ikut searah, selain itu setengah lot (grade). Level dikunci per blok 4 jam UTC (ord). h = jam London.
   SL = sl x ATR14. TP dalam kelipatan SL, w = porsi yang ditutup. Setelah TP1, SL pindah ke entry. max = batas umur posisi (candle), wm = candle pemanasan.
   back = sebelum TP1, posisi ditutup kalau candle menutup di luar titik tertinggi/terendah sebanyak itu candle terakhir ke arah lawan (48 x M5 = 4 jam).
   balik = posisi ditutup kalau mayoritas dari 5 indikator H1 berbalik arah.
   h1 = masuk langsung di harga pasar saat kelima indikator H1 baru saja kompak dan searah tren H4 + H1. lot = pengali risiko.
   b15 hanya untuk angka indikator M15 dan level 2 hari, tidak membuat order. */
const MODES={
  b5:{name:'Order M5',tf:300,n:288,h:[1,21],ord:14400,sl:3,tps:[1,10,20],w:[.2,.2,.6],pyr:1,max:288,wm:60,back:48,balik:1,sk:[2,4],luar:4},
  h1:{name:'Masuk langsung',tf:300,now:5,lot:.5,h:[1,21],ord:14400,sl:3,tps:[1,10,20],w:[.2,.2,.6],pyr:1,max:288,wm:60,balik:1,sk:[2,4],luar:4},
  b15:{name:'M15',tf:900,n:192,h:[1,21],off:1,sl:3,tps:[1,4,10],w:[.25,.25,.5],max:144,wm:44}};
const lastSun=(y,m)=>{const d=new Date(Date.UTC(y,m+1,0,1));return d/1000-d.getUTCDay()*86400};
const londonOff=t=>{const y=new Date(t*1000).getUTCFullYear();return t>=lastSun(y,2)&&t<lastSun(y,9)?3600:0};
/* jam terbaik di data uji: 01-07 dan 12-16 waktu London. Di luar itu skor minimal naik ke m.luar */
const jamBagus=t=>{const h=Math.floor((t+londonOff(t))/3600)%24;return h<7||h>=12&&h<16},minSkor=(m,t)=>jamBagus(t)?m.sk[0]:m.luar;
const openHour=(t,m)=>{const h=Math.floor((t+londonOff(t))/3600)%24;return h>=m.h[0]&&h<m.h[1]};
/* arah satu timeframe dari candle yang sudah tutup: [waktu tutup, harga>EMA20>EMA50 = 1 / kebalikan = -1 / campur = 0] */
function emT(B,tf){let a=null,b;return B.map(k=>{const c=k[4];if(a==null)a=b=c;else{a+=(c-a)*2/21;b+=(c-b)*2/51}return[k[0]+tf,c>a&&a>b?1:c<a&&a<b?-1:0]})}
/* tren harian: [waktu tutup, arah, EMA50, harga, jarak dari EMA50 dalam ATR harian] */
function trendD1(B){let e=null,at=0,p=null;const h=[],o=[];for(const b of B){e=e==null?b[4]:e+(b[4]-e)*2/51;const r=p?Math.max(b[2]-b[3],Math.abs(b[2]-p[4]),Math.abs(b[3]-p[4])):b[2]-b[3];at=p?at+(r-at)/14:r;p=b;h.push(e);const q=h[h.length-4];o.push([b[0]+86400,q==null?0:b[4]>e&&e>q?1:b[4]<e&&e<q?-1:0,e,b[4],(b[4]-e)/(at||1),at])}return o}
/* suara 5 indikator untuk tiap candle: EMA 20/50, MACD, RSI, ADX (DI), Supertrend; 1 = BUY, -1 = SELL, 0 = netral */
function suaraSeri(B,Q){let ax=0;if(!B.length)return[];let c=B[0][4],a=c,b=c,x=c,y=c,sg=0,tr=B[0][2]-B[0][3],pd=0,md=0,g=0,l=0,bu=0,bd=0,sd=1,p=B[0];
  return B.map(k=>{c=k[4];a+=(c-a)*2/21;b+=(c-b)*2/51;x+=(c-x)*2/13;y+=(c-y)*2/27;sg+=(x-y-sg)*2/10;const U=k[2]-p[2],W=p[3]-k[3],z=c-p[4];tr+=(Math.max(k[2]-k[3],Math.abs(k[2]-p[4]),Math.abs(k[3]-p[4]))-tr)/14;pd+=((U>W&&U>0?U:0)-pd)/14;md+=((W>U&&W>0?W:0)-md)/14;g+=(Math.max(z,0)-g)/14;l+=(Math.max(-z,0)-l)/14;
    const h=(k[2]+k[3])/2,nu=h+3*tr,nd=h-3*tr;bu=!bu||nu<bu||p[4]>bu?nu:bu;bd=!bd||nd>bd||p[4]<bd?nd:bd;sd=sd>0?(c<bd?-1:1):(c>bu?1:-1);p=k;ax+=((pd+md?100*Math.abs(pd-md)/(pd+md):0)-ax)/14;if(Q)Q.push([a,tr,ax]);const rs=g+l?100*g/(g+l):50;
    return[a>b&&c>a?1:a<b&&c<a?-1:0,Math.sign(x-y-sg),rs>55?1:rs<45?-1:0,pd>md?1:-1,sd]})}
const jml=v=>v.reduce((a,x)=>a+x,0);
/* gerbang: 1 / -1 hanya kalau tren harian, H4 dan H1 kompak dan harga minimal 1 ATR harian dari EMA50 harian */
function gate(D1,H4,H1){let e=null;const d=trendD1(D1),L=D1.map(b=>e=e==null?b[4]:e+(b[4]-e)*2/201),g=emT(H4,14400),Q=[],V=suaraSeri(H1,Q).map(jml);let i=0,j=0;return emT(H1,3600).map(([t,h],n)=>{while(i<d.length&&d[i][0]<=t)i++;while(j<g.length&&g[j][0]<=t)j++;const x=d[i-1],y=j?g[j-1][1]:0,s=x?x[1]:0,k=x?x[4]*(s||Math.sign(x[4])):0;return[t,h&&h==y?h:0,{v:V[n],hq:Q[n],da:x?x[5]:0,kuat:h==y&&h==s&&k>=1,d1:s,h4:y,h1:h,far:k,ema:x?x[2]:0,px:x?x[3]:0,e200:x?L[i-1]:0,up:x?(x[3]>L[i-1]?1:-1):0}]})}
/* jadwal berita besar AS, jam New York (sumber: bls.gov dan federalreserve.gov) */
const nthSun=(y,m,n)=>{const d=new Date(Date.UTC(y,m,1));return Date.UTC(y,m,1+(7-d.getUTCDay())%7+7*(n-1))/1e3};
const NY=(s,h)=>{const t=Date.parse(s+'T00:00:00Z')/1e3,y=+s.slice(0,4);return t+(h+(t>=nthSun(y,2,2)&&t<nthSun(y,10,1)?4:5))*3600};
const NEWS=[['CPI',8.5,'2027-01-13 2027-02-11 2027-03-10 2027-04-13 2027-05-12 2027-06-10 2027-07-14 2027-08-11 2027-09-14 2027-10-14 2027-11-10 2027-12-10'],['NFP',8.5,'2027-01-08 2027-02-05 2027-03-05 2027-04-02 2027-05-07 2027-06-04 2027-07-02 2027-08-06 2027-09-03 2027-10-08 2027-11-05 2027-12-03'],['FOMC',14,'2027-01-27 2027-03-17 2027-04-28 2027-06-09 2027-07-28 2027-09-15 2027-11-17 2028-01-26']].flatMap(([k,h,s])=>s.split(' ').map(d=>[NY(d,h),k])).sort((a,b)=>a[0]-b[0]);
/* berita lain yang cukup menggerakkan emas; hanya diingatkan, order tidak dijeda (sumber: bls.gov dan bea.gov) */
const INFO=[['PPI','2027-01-14 2027-02-12 2027-03-12 2027-04-14 2027-05-13 2027-06-11 2027-07-15 2027-08-10 2027-09-10 2027-10-15 2027-11-12 2027-12-15'],['PCE','2027-01-28 2027-02-25 2027-03-31 2027-04-29 2027-05-27 2027-06-25 2027-07-29 2027-08-25 2027-09-30 2027-10-28 2027-11-24 2027-12-22']].flatMap(([k,s])=>s.split(' ').map(d=>[NY(d,8.5),k])).sort((a,b)=>a[0]-b[0]);
/* tidak ada sinyal baru dari 4 jam sebelum sampai 15 menit sesudah berita */
const newsAt=t=>NEWS.find(([e])=>t>=e-14400&&t<e+900)||null;
/* batas balik arah untuk posisi arah d: titik tertinggi (SELL) atau terendah (BUY) dari n candle sebelum indeks i */
const batas=(b,i,d,n)=>{if(!n||i<n)return null;let v=d>0?1e9:0;for(let j=i-n;j<i;j++)v=d>0?Math.min(v,b[j][3]):Math.max(v,b[j][2]);return v};
const berbalik=(b,i,d,n)=>{const v=batas(b,i,d,n);return v!=null&&d*(b[i][4]-v)<0};
class Engine{
  constructor(mode,spr,trend,dig=2){Object.assign(this,{mode,m:MODES[mode],spr,trend,dig,b:[],av:0,atr:0,real:0,e20:0,e50:0,rsi:50,g:0,l:0,pd:0,md:0,adx:0,cur:null,run:[],ord:null,hist:[],ti:0})}
  dir(t){while(this.ti<this.trend.length&&this.trend[this.ti][0]<=t)this.ti++;return this.ti?this.trend[this.ti-1][1]:0}
  range(){const n=this.m.n;if(!n||this.b.length<n)return null;let hi=-1e9,lo=1e9;for(let i=this.b.length-n;i<this.b.length;i++){const x=this.b[i];if(x[2]>hi)hi=x[2];if(x[3]<lo)lo=x[3]}return{hi,lo}}
  /* run = posisi yang sudah kena TP1, SL di entry. Selama jumlahnya tidak lebih dari m.pyr, sinyal baru boleh dibuka */
  lari(fn){const c=this.cur;this.run=this.run.filter(s=>{this.cur=s;fn(s);return this.cur});this.cur=c}
  past(k){this.b.push(k)} /* isi awal batas tertinggi/terendah dari candle H1 */
  calm(){return this.real>=100?this.av:null} /* rata-rata panjang ATR (200 candle) */
  hit(o,h,l,t){const s=this.cur;if(!s)return;const d=s.d,w=d>0?l:h,g=d>0?h:l;
    if(d*(w-s.sl)<=0){const px=d*(o-s.sl)<0?o:s.sl;return this.end(t,s.h?`TP${s.h} · BE`:'SL',px)}
    while(d*(g-s.tps[s.h])>=0){s.g+=this.m.w[s.h]*this.m.tps[s.h];s.left-=this.m.w[s.h];s.h++;s.ev.push([t,'TP'+s.h]);if(s.h==s.tps.length)return this.end(t,'TP'+s.h,s.tps[s.h-1]);s.sl=s.e}}
  check(k,t){const c=this.cur;if(!c)return;const x=c.d>0?0:this.spr(k[4]);this.hit(k[1]+x,k[2]+x,k[3]+x,t)}
  end(t,res,px){const s=this.cur;s.res=res;s.out=px;s.t2=t;s.r=s.g+(s.h==s.tps.length?0:s.left*s.d*(px-s.e)/s.risk);this.hist.push(s);this.cur=null}
  /* mutu: A = searah tren harian yang kuat, B = lawan atau belum didukung tren harian (setengah risiko) */
  /* skor 0-5: tren harian kuat searah, SL kecil dibanding gerak harian, belum jauh dari EMA20 H1, tren H1 belum tua, pasar tenang */
  ciri(d,e,risk){const x=this.ti?this.trend[this.ti-1][2]:null;if(!x||!x.da||!x.hq)return[0,0,0,0,0];const[a,h,ax]=x.hq;return[x.kuat,risk/x.da<.15,d*(e-a)/h<1.7,ax<35,h/x.da<.21].map(y=>y?1:0)}
  grade(c,t){const k=jml(c),b=this.m.sk[1];return k<minSkor(this.m,t)?null:c[0]||k>=b?'A':'B'}
  /* order yang berlaku untuk candle yang mulai t; null kalau belum ada arah, di luar jam, atau dekat berita */
  order(t){const m=this.m;if(m.off||this.cur||this.real<m.wm)return this.ord=null;const q=Math.floor(t/m.ord);
    if(!this.ord||this.ord.q!=q){this.ord=null;const d=this.dir(t),r=d&&this.range();if(r){const e=d>0?r.hi:r.lo,risk=Math.max(m.sl*this.atr,8*this.spr(e)),f=x=>+x.toFixed(this.dig),cr=this.ciri(d,e,risk),gr=this.grade(cr,t);this.lemah=gr?null:{d,cr};if(gr)this.ord={q,d,t,e:f(e),risk,sl:f(e-d*risk),tps:m.tps.map(x=>f(e+d*x*risk)),gr,cr,rsi:Math.round(this.rsi)}}}
    return this.ord&&openHour(t,m)&&!newsAt(t+m.tf)&&!(m.balik&&this.lv*this.ord.d<=-1)&&jml(this.ord.cr)>=minSkor(m,t)?this.ord:null}
  /* candle k menyentuh harga order: posisi terbuka. Buy Stop dipicu harga ask, Sell Stop harga bid */
  fill(k){if(this.m.now){const s=this.sig,sp=this.spr(k[4]);this.sig=null;if(!s||k[0]-s.t>600)return;const d=s.d,f=x=>+x.toFixed(this.dig),e=f(k[1]+(d>0?sp:0)),risk=Math.max(this.m.sl*s.atr,8*sp),sl=f(e-d*risk);
      this.cur={id:this.mode+s.t,mode:this.mode,d,e,lvl:e,risk:Math.abs(e-sl),sl,sl0:sl,tps:this.m.tps.map(x=>f(e+d*x*risk)),gr:s.gr,cr:s.cr,rsi:Math.round(this.rsi),h:0,g:0,left:1,ev:[],t:k[0]+1,age:1};return this.check(k,k[0]+this.m.tf)}
    const o=this.order(k[0]);if(!o)return;const d=o.d,sp=this.spr(k[4]);if(d*((d>0?k[2]+sp:k[3])-o.e)<0)return;
    const op=k[1]+(d>0?sp:0),e=d*(op-o.e)>0?+op.toFixed(this.dig):o.e,y=d>0?0:sp,w=(d>0?k[3]:k[2])+y;
    this.cur={id:this.mode+k[0],mode:this.mode,d,e,lvl:o.e,risk:Math.abs(e-o.sl),sl:o.sl,sl0:o.sl,tps:o.tps,gr:o.gr,cr:o.cr,rsi:o.rsi,h:0,g:0,left:1,ev:[],t:k[0]+1,age:1};this.ord=null;
    if(d*(w-o.sl)<=0&&!(d*(k[4]+y-o.sl)>0&&d*(op-o.e)<0))this.end(k[0]+this.m.tf,'SL',o.sl)}
  bar(k){const t=k[0]+this.m.tf,p=this.b[this.b.length-1];this.lari(s=>{this.check(k,t);if(this.cur&&++s.age>=this.m.max)this.end(t,'Waktu habis',k[4]+(s.d>0?0:this.spr(k[4])))});if(this.cur){this.check(k,t);if(this.cur&&++this.cur.age>=this.m.max)this.end(t,'Waktu habis',k[4]+(this.cur.d>0?0:this.spr(k[4])))}else this.fill(k);
    if(this.real++&&p){this.atr+=(Math.max(k[2]-k[3],Math.abs(k[2]-p[4]),Math.abs(k[3]-p[4]))-this.atr)/14;this.e20+=(k[4]-this.e20)*2/21;this.e50+=(k[4]-this.e50)*2/51;const up=k[2]-p[2],dn=p[3]-k[3];this.pd+=((up>dn&&up>0?up:0)-this.pd)/14;this.md+=((dn>up&&dn>0?dn:0)-this.md)/14;this.adx+=(100*Math.abs(this.pd-this.md)/((this.pd+this.md)||1)-this.adx)/14;const d=k[4]-p[4];this.g+=(Math.max(d,0)-this.g)/14;this.l+=(Math.max(-d,0)-this.l)/14;this.rsi=this.g+this.l?100*this.g/(this.g+this.l):50}
    else{this.atr=k[2]-k[3];this.e20=this.e50=k[4]}
    if(this.real<=60)this.av=((this.av||0)*(this.real-1)+this.atr)/this.real;else this.av+=(this.atr-this.av)/200;
    this.b.push(k);if(this.b.length>900)this.b.splice(0,400);
    const c=this.cur;if(c&&!c.h&&berbalik(this.b,this.b.length-1,c.d,this.m.back))this.end(t,'Balik arah',k[4]+(c.d>0?0:this.spr(k[4])));
    this.tutup(k,t);if(this.cur&&this.cur.h&&this.run.length<(this.m.pyr||0)){this.run.push(this.cur);this.cur=null}}
  tutup(k,t){if(!this.m.balik)return;this.dir(t);const x=this.ti?this.trend[this.ti-1]:null,v=x?x[2].v:0,z=this.lv;this.lv=v;if(!x)return;
    const z1=s=>{if(s&&v*s.d<=-1)this.end(t,'Indikator balik',k[4]+(s.d>0?0:this.spr(k[4])))};z1(this.cur);this.lari(z1);
    if(this.m.now){this.sig=null;const d=x[1];if(!this.cur&&d&&z!=null&&this.real>=this.m.wm&&v*d>=this.m.now&&z*d<this.m.now&&openHour(t,this.m)&&!newsAt(t)){const cr=this.ciri(d,k[4],Math.max(this.m.sl*this.atr,8*this.spr(k[4]))),gr=this.grade(cr,t);if(gr)this.sig={d,t,atr:this.atr,gr,cr}}}}
}
/* ===== Notifikasi HP dari GitHub Actions =====
   Dijalankan oleh .github/workflows/notifikasi.yml. Butuh Secret bernama KODE (dari tombol lonceng di situs).
   Hasil sinyal asli dicatat di rekor.json. File itu tidak berisi data pribadi. */
const WEB = 'https://devania1121.github.io/upgraded-invention/', FILE = 'rekor.json';
const API = 'https://biquote.io/api', SPREAD = 0.25, HALF = 0.07;
const E = globalThis.process?.env || {};
const wib = t => new Date((t + 25200) * 1000).toISOString().slice(11, 16).replace(':', '.') + ' WIB', hari = t => new Date((t + 25200) * 1000).toISOString().slice(0, 10), dy = t => Math.floor((t + 25200) / 86400);
const f = n => n.toFixed(2), pips = n => Math.round(Math.abs(n) / 0.1), rp = n => 'Rp' + Math.round(n).toLocaleString('id-ID'), pct = n => `${n >= 0 ? '+' : '−'}${Math.abs(n).toLocaleString('id-ID', { maximumFractionDigits: 1 })}%`;
const sleep = ms => new Promise(r => setTimeout(r, ms)), arah = d => d > 0 ? 'BUY' : 'SELL';
async function J(u, o = {}) {
  for (let i = 0; ; i++) try {
    const r = await fetch(u, { ...o, signal: AbortSignal.timeout(15000) });
    if (!r.ok) throw Error(`${new URL(u).host}: HTTP ${r.status}`);
    return await r.json();
  } catch (e) { if (i >= 2) throw e; await sleep(2000 * (i + 1)) }
}
async function bars(iv, n) {
  return (await J(`${API}/XAUUSD/ohlc?interval=${iv}&limit=${n}`)).bars.map(b => [Date.parse(b.openTime) / 1000, b.open - HALF, b.high - HALF, b.low - HALF, b.close - HALF]).filter(b => b.every(Number.isFinite)).sort((a, b) => a[0] - b[0]);
}
const enc = new TextEncoder(), cat = (...a) => { const o = new Uint8Array(a.reduce((s, x) => s + x.length, 0)); let i = 0; for (const x of a) { o.set(x, i); i += x.length } return o };
const b64 = b => btoa(String.fromCharCode(...new Uint8Array(b))).replace(/\+/g, '-').replace(/\//g, '_').replace(/=+$/, '');
const ub64 = s => Uint8Array.from(atob(s.replace(/-/g, '+').replace(/_/g, '/')), c => c.charCodeAt(0));
function readCode(env) {
  const k = String(env.KODE || '').trim();
  if (!k) return null;
  try { const j = JSON.parse(new TextDecoder().decode(ub64(k.replace(/^ARAHNOTIF\./, '')))); if (j.e && j.p && j.a && j.d) return j } catch {}
  throw Error('KODE tidak terbaca. Salin ulang dari tombol lonceng di situs, lalu perbarui Secret KODE.');
}
async function hkdf(salt, ikm, info, n) {
  const k = await crypto.subtle.importKey('raw', ikm, 'HKDF', false, ['deriveBits']);
  return new Uint8Array(await crypto.subtle.deriveBits({ name: 'HKDF', hash: 'SHA-256', salt, info }, k, n * 8));
}
/* enkripsi pesan (RFC 8291, aes128gcm) */
async function seal(c, text) {
  const ua = ub64(c.p), me = await crypto.subtle.generateKey({ name: 'ECDH', namedCurve: 'P-256' }, true, ['deriveBits']);
  const pub = new Uint8Array(await crypto.subtle.exportKey('raw', me.publicKey)), peer = await crypto.subtle.importKey('raw', ua, { name: 'ECDH', namedCurve: 'P-256' }, false, []);
  const secret = new Uint8Array(await crypto.subtle.deriveBits({ name: 'ECDH', public: peer }, me.privateKey, 256)), salt = crypto.getRandomValues(new Uint8Array(16));
  const ikm = await hkdf(ub64(c.a), secret, cat(enc.encode('WebPush: info\0'), ua, pub), 32);
  const key = await crypto.subtle.importKey('raw', await hkdf(salt, ikm, enc.encode('Content-Encoding: aes128gcm\0'), 16), 'AES-GCM', false, ['encrypt']);
  const body = new Uint8Array(await crypto.subtle.encrypt({ name: 'AES-GCM', iv: await hkdf(salt, ikm, enc.encode('Content-Encoding: nonce\0'), 12) }, key, cat(enc.encode(text), new Uint8Array([2]))));
  return cat(salt, new Uint8Array([0, 0, 16, 0, 65]), pub, body);
}
/* tanda tangan pengirim (VAPID) */
async function signed(c) {
  const key = await crypto.subtle.importKey('jwk', { kty: 'EC', crv: 'P-256', x: c.x, y: c.y, d: c.d, ext: true }, { name: 'ECDSA', namedCurve: 'P-256' }, false, ['sign']);
  const t = b64(enc.encode(JSON.stringify({ typ: 'JWT', alg: 'ES256' }))) + '.' + b64(enc.encode(JSON.stringify({ aud: new URL(c.e).origin, exp: Math.floor(Date.now() / 1000) + 43200, sub: WEB })));
  const s = await crypto.subtle.sign({ name: 'ECDSA', hash: 'SHA-256' }, key, enc.encode(t));
  return `vapid t=${t}.${b64(s)}, k=${b64(cat(new Uint8Array([4]), ub64(c.x), ub64(c.y)))}`;
}
async function push(c, msg) {
  const r = await fetch(c.e, { method: 'POST', headers: { Authorization: await signed(c), 'Content-Encoding': 'aes128gcm', 'Content-Type': 'application/octet-stream', TTL: '900', Urgency: 'high' }, body: await seal(c, JSON.stringify(msg)) });
  if (r.status == 404 || r.status == 410) throw Object.assign(Error('Izin di HP sudah berubah. Salin kode baru dari lonceng, lalu perbarui Secret KODE.'), { izin: 1 });
  if (!r.ok) throw Error('Notifikasi ditolak: HTTP ' + r.status);
}
function engine(mode, data, until) {
  const tf = MODES[mode].tf, e = new Engine(mode, () => SPREAD, gate(data.d1.filter(b => b[0] + 86400 <= until), data.h4.filter(b => b[0] + 14400 <= until), data.h1.filter(b => b[0] + 3600 <= until)));
  const B = data[tf == 300 ? 'm5' : 'm15'].filter(b => b[0] + tf <= until);
  for (const h of data.h1) if (B.length && h[0] + 3600 <= B[0][0]) for (let i = 0; i < 3600 / tf; i++) e.past([h[0] + i * tf, h[1], h[2], h[3], h[4]]);
  for (const b of B) e.bar(b);
  return e;
}

/* order yang berlaku sekarang. Posisi yang jalan diambil dari catatan, jadi mesin tidak menyimpan posisi */
function orderNow(data, now) {
  const e = engine('b5', { ...data, m5: [], m15: [] }, now), B = data.m5.filter(b => b[0] + 300 <= now), t = Math.floor(now / 300) * 300;
  for (const h of data.h1) if (B.length && h[0] + 3600 <= B[0][0]) for (let i = 0; i < 12; i++) e.past([h[0] + i * 300, h[1], h[2], h[3], h[4]]);
  for (const b of B) { e.bar(b); e.cur = null; e.run = [] }
  return e.order(t);
}
/* sampai kapan order boleh terpasang: akhir jam sinyal atau 4 jam sebelum berita besar */
function sampai(now, cr) { let t = Math.floor(now / 300) * 300; for (let i = 0; i < 288 && openHour(t, MODES.b5) && jml(cr) >= minSkor(MODES.b5, t) && !newsAt(t + 300); i++) t += 300; return t }
/* ---------- XAUUSD ---------- */
async function load() {
  const [m5, m15, h1, h4, d1, m1] = await Promise.all([bars('5m', 400), bars('15m', 220), bars('1h', 168), bars('4h', 180), bars('1d', 500), bars('1m', 300)]);
  return { m5, m15, h1, h4, d1, m1 };
}
/* lanjutkan posisi yang tercatat dengan candle setelah pengecekan terakhir */
function track(s, data, now) {
  const tf = MODES[s.mode].tf, T = data[tf == 300 ? 'm5' : 'm15'].filter(k => k[0] + tf <= now), e = new Engine(s.mode, () => SPREAD, []), h0 = s.h;
  const ada = data.m1.length && data.m1[0][0] <= s.last, z = ada ? 60 : tf, B = ada ? data.m1.filter(k => k[0] + 60 <= now) : T;
  e.cur = s;
  for (const k of B) {
    if (k[0] < s.last || !e.cur) continue;
    const t = k[0] + z; e.check(k, t); s.last = t;
    const c = T.find(x => x[0] + tf == t);
    if (e.cur && c && t > s.ca) { s.ca = t; if (++s.age >= MODES[s.mode].max) e.end(t, 'Waktu habis', c[4] + (s.d > 0 ? 0 : SPREAD)); else if (!s.h && berbalik(T, T.indexOf(c), s.d, MODES[s.mode].back)) e.end(t, 'Balik arah', c[4] + (s.d > 0 ? 0 : SPREAD)); else if ((data.g.findLast(x => x[0] <= t)?.[2].v || 0) * s.d <= -1) e.end(t, 'Indikator balik', c[4] + (s.d > 0 ? 0 : SPREAD)) }
  }
  return s.res || s.h > h0;
}
function gold(S, data, now, o, out) {
  data.g = gate(data.d1.filter(b => b[0] + 86400 <= now), data.h4.filter(b => b[0] + 14400 <= now), data.h1.filter(b => b[0] + 3600 <= now)); const g = data.g.at(-1), px = data.m1.at(-1)?.[4];
  const nama = x => `${arah(x.d)} STOP`, lvl = x => `Harga ${f(x.e)}\nSL ${f(x.sl)} (−${pips(x.risk)} pips)\nTP1 ${f(x.tps[0])}, TP2 ${f(x.tps[1])}, TP3 ${f(x.tps[2])}`;
  const kabar = s => {
    if (o.tp === 0) return;
    const nm = `${arah(s.d)} dari ${f(s.e)}`, tag = 'pos' + s.id;
    out.push(!s.res ? { t: `✅ TP${s.h} kena`, b: `${nm}. ${s.h == 1 ? `Pindahkan SL sisa posisi ke entry ${f(s.e)}` : 'SL tetap di entry'}. Kalau TP belum otomatis, tutup seperlima posisi.${s.h == 1 ? ' Setelah itu sinyal baru boleh diambil.' : ''}`, g: tag }
      : /^TP\d$/.test(s.res) ? { t: `✅ ${s.res} kena, posisi selesai`, b: `${nm}, tutup di ${f(s.out)}.`, g: tag }
      : s.res == 'SL' ? { t: '❌ Kena SL', b: `${nm}, tutup di ${f(s.out)}, −${pips(s.out - s.e)} pips. Tunggu order berikutnya.`, g: tag }
      : s.res == 'Balik arah' ? { t: `⚠️ Balik arah, tutup ${arah(s.d)}`, b: `${nm}. Harga menembus titik ${s.d > 0 ? 'terendah' : 'tertinggi'} 4 jam terakhir pada ${wib(s.t2)}, di sekitar ${f(s.out)}. Tutup kalau posisimu masih terbuka.`, g: tag }
      : s.res == 'Indikator balik' ? { t: `⚠️ Indikator berbalik, tutup ${arah(s.d)}`, b: `${nm}. Mayoritas indikator H1 berubah jadi ${arah(-s.d)} pada ${wib(s.t2)}, di sekitar ${f(s.out)}. Tutup kalau posisimu masih terbuka.`, g: tag }
      : s.res == 'Waktu habis' ? { t: '⏱ Batas waktu, tutup posisi', b: `${nm}. Tutup sisa posisi di sekitar ${f(s.out)}.`, g: tag }
      : { t: '⚪ Posisi selesai', b: `${nm}. Sisa posisi tutup di harga entry (${s.res}).`, g: tag });
  };
  /* 1. posisi yang jalan */
  for (const s of S.sinyal) if (!s.res && track(s, data, now) && !s.skip) kabar(s);
  /* 2. order terpasang: sudah tersentuh? */
  const sudahSL = m => S.sinyal.filter(y => y.mode == m && !y.skip && y.res && dy(y.t2) == dy(now) && y.r < -.001).length;
  if (S.order) {
    const w = S.order, m1 = data.m1[0]?.[0] <= w.last, z = m1 ? 60 : 300, B = (m1 ? data.m1 : data.m5).filter(k => k[0] + z <= now && k[0] >= w.last && k[0] < w.til), y = w.d > 0 ? SPREAD : 0;
    for (const k of B) {
      w.last = k[0] + z;
      if (w.d * ((w.d > 0 ? k[2] + y : k[3]) - w.e) < 0) continue;
      const op = k[1] + y, e = w.d * (op - w.e) > 0 ? +op.toFixed(2) : w.e, s = { id: 'o' + w.t, mode: 'b5', d: w.d, e, sl: w.sl, sl0: w.sl, risk: Math.abs(e - w.sl), tps: w.tps, gr: w.gr, cr: w.cr, t: k[0], h: 0, g: 0, left: 1, ev: [], age: 1, last: k[0] + z, ca: k[0], skip: '' };
      S.sinyal.push(s); delete S.order;
      out.push({ t: `${s.d > 0 ? '🟢' : '🔴'} ${arah(s.d)} jalan di ${f(s.e)}`, b: `Order ${nama(s)} tersentuh ${wib(s.t)}. SL ${f(s.sl)}, TP1 ${f(s.tps[0])}, TP2 ${f(s.tps[1])}, TP3 ${f(s.tps[2])}. Kalau belum pasang order, jangan dikejar.`, g: 'pos' });
      if (track(s, data, now)) kabar(s);
      break;
    }
  }
  /* 3. order baru, ganti, atau batal */
  /* sinyal baru boleh kalau paling banyak satu posisi jalan dan TP1-nya sudah kena (SL di entry) */
  const penuh = m => { const L = S.sinyal.filter(s => s.mode == m && !s.res && !s.skip); return L.length > 1 || L.some(s => !s.h) };
  const jalan = penuh('b5'), n = jalan || sudahSL('b5') >= 2 ? null : orderNow(data, now), w = S.order, d = g?.[1] || 0;
  if (w && now >= w.til) delete S.order; /* sudah kedaluwarsa sendiri di MT5 */
  else if (w && !n) { delete S.order; if (!newsAt(now + 300) && openHour(now, MODES.b5)) out.push({ t: `⚠️ Batalkan ${nama(w)} ${f(w.e)}`, b: 'Tren atau indikator H1 sudah tidak searah. Hapus order itu di MT5.', g: 'order' }) }
  if (n && px && n.d * (px + (n.d > 0 ? SPREAD : 0) - n.e) < 0) {
    const l = S.order, til = sampai(now, n.cr);
    if ((!l || l.d != n.d || l.gr != n.gr || Math.abs(l.e - n.e) > l.risk / 3) && til - now >= 1800) {
      S.order = { d: n.d, e: n.e, sl: n.sl, tps: n.tps, risk: n.risk, gr: n.gr, cr: n.cr, t: now, last: Math.floor(now / 60) * 60, til };
      out.push({ t: `${n.d > 0 ? '🟢' : '🔴'} ${l ? 'Ganti order: ' : 'Pasang '}${nama(n)} ${f(n.e)}`, b: `Skor ${jml(n.cr)} dari 5${jml(n.cr) >= 4 ? ', kuat' : ''}, ${n.gr == 'A' ? 'lot penuh' : 'setengah lot'}.\n${lvl(n)}\nBerlaku sampai ${wib(til)}.${l ? ` Hapus order lama di ${f(l.e)}.` : ''} Harga sekarang ${f(px)}.`, g: 'order' });
    }
  }
  /* masuk langsung: kelima indikator H1 baru kompak searah tren. Di uji, telat sampai 1 jam hasilnya mirip */
  const a = data.g.at(-1), b = data.g.at(-2), M = MODES.h1, id = 'h' + a?.[0];
  if (px && b && a[1] && a[2].v * a[1] >= M.now && b[2].v * a[1] < M.now && now - a[0] <= 3900 && openHour(a[0], M) && !newsAt(a[0]) && !newsAt(now) && !S.sinyal.some(s => s.id == id) && !penuh('h1') && sudahSL('h1') < 2) {
    const x = a[1], T = Math.floor(now / 60) * 60, e = +(px + (x > 0 ? SPREAD : 0)).toFixed(2), en = engine('h1', data, now), k = Math.max(M.sl * en.atr, 8 * SPREAD), sl = +(e - x * k).toFixed(2);
    en.dir(now); const cr = en.ciri(x, e, k), gr = en.grade(cr, a[0]), A = gr == 'A';
    const s = { id, mode: 'h1', d: x, e, sl, sl0: sl, risk: Math.abs(e - sl), tps: M.tps.map(n => +(e + x * n * k).toFixed(2)), gr, cr, t: T, h: 0, g: 0, left: 1, ev: [], age: 1, last: T, ca: Math.floor(now / 300) * 300, skip: '' };
    if (gr) S.sinyal.push(s);
    if (gr) out.push({ t: `${x > 0 ? '🟢' : '🔴'} ${arah(x)} sekarang di sekitar ${f(e)}`, b: `Masuk di harga pasar, ${A ? 'setengah lot' : 'seperempat lot'}. Skor ${jml(cr)} dari 5${jml(cr) >= 4 ? ', kuat' : ''}.\n${lvl(s).replace('Harga', 'Entry')}\n5 indikator H1 kompak sejak ${wib(a[0])}. Kalau harga sudah lewat ${pips(k * .3)} pips dari entry, lewati.`, g: 'pos1' });
  }
  S.arah = d;
  /* 4. kabar pagi */
  if (o.pagi && jam(now, 8) && once(S, 'pagi', now) && g) { const a = x => x > 0 ? 'naik' : x < 0 ? 'turun' : 'campur', z = g[2]; out.push({ t: `Emas pagi ini ${px ? f(px) : ''}`.trim(), b: `Harian ${a(z.d1)}, H4 ${a(z.h4)}, H1 ${a(z.h1)}.\n${d ? `H4 dan H1 kompak. Yang dicari ${arah(d)}.` : 'Belum kompak, tunggu dulu.'}`, g: 'pagi' }) }
  return { px, d };
}
/* jendela 3 jam sejak jam WIB tertentu, sekali sehari */
const jam = (t, h) => { const x = (t + 25200) % 86400; return x >= h * 3600 && x < (h + 3) * 3600 };
const once = (S, k, now) => { const z = `${k}-${hari(now)}`; if (S.kirim[z]) return false; S.kirim[z] = now; return true };
/* ---------- crypto dan emas Antam: patokan rata-rata 200 hari, sama dengan situs ---------- */
const COIN = { btc: 'BTC', eth: 'ETH', sol: 'SOL', bnb: 'BNB', xrp: 'XRP', ada: 'ADA', doge: 'DOGE' };
const HIST = { btc: [71, 60, 80, 69], eth: [63, 65, 66, 58], bnb: [86, 64, 71, 59], xrp: [46, 60, 64, 48], ada: [47, 76, 63, 48], doge: [54, 79, 74, 47] };
const zone = (r, z) => r < z[0] ? 0 : r < z[1] ? 1 : r < z[2] ? 2 : 3, ratio = v => v?.length >= 200 ? v.at(-1) / (v.slice(-200).reduce((a, b) => a + b, 0) / 200) : null;
async function coin(c, now) {
  try { return (await J(`https://data-api.binance.vision/api/v3/klines?symbol=${COIN[c]}USDT&interval=1d&limit=230`)).map(x => +x[4]) }
  catch { return (await J(`https://indodax.com/tradingview/history_v2?from=${now - 230 * 86400}&to=${now}&symbol=${COIN[c]}IDR&tf=1D`)).map(x => +x.Close) }
}
async function crypto200(S, now) {
  const Z = {}, G = [[], [], [], []];
  await Promise.all(Object.keys(COIN).map(async c => { try { const r = ratio(await coin(c, now)); if (r) Z[c] = [zone(r, [.8, 1, 1.3]), r] } catch {} }));
  for (const c in COIN) if (Z[c]) { const [z, r] = Z[c], h = HIST[c]?.[z]; G[z == 3 ? 3 : !h || h < 55 ? 2 : z == 2 ? 1 : 0].push(`${COIN[c]} ${pct((r - 1) * 100)}`) }
  if (!Object.keys(Z).length) return null;
  const n = i => G[i].map(x => x.split(' ')[0]).join(', ');
  return { t: G[0].length ? `🟢 Crypto: ${n(0)} boleh dicicil` : G[1].length ? `🟡 Crypto: ${n(1)} harga wajar` : '🔴 Crypto: tunggu dulu', b: [['Boleh cicil bertahap', 0], ['Cicil seperti biasa', 1], ['Risiko tinggi', 2], ['Sedang mahal, tunggu', 3]].filter(x => G[x[1]].length).map(([l, i]) => `${l}: ${G[i].join(', ')}`).join('\n') + '\nPersen = jarak dari rata-rata 200 hari.', g: 'crypto' };
}
/* kalender dolar minggu ini dari ForexFactory, dipakai juga oleh situs. Diambil tiap 6 jam; kalau gagal, pakai yang lama */
const KRE = { CPI: /^CPI y\/y|^CPI m\/m/i, PPI: /^PPI m\/m/i, NFP: /Non-?Farm Employment/i, PCE: /PCE Price Index m\/m/i, FOMC: /Federal Funds Rate/i };
async function kalender(S, now) {
  if (S.kal && now - S.kal.t < 21600) return;
  try {
    const ev = (await J('https://nfs.faireconomy.media/ff_calendar_thisweek.json')).filter(x => x.country == 'USD' && /High|Medium/.test(x.impact)).map(x => ({ t: Date.parse(x.date) / 1000, n: String(x.title).slice(0, 60), i: x.impact[0], f: String(x.forecast || '').slice(0, 12), p: String(x.previous || '').slice(0, 12) })).filter(x => x.t > 0);
    if (ev.length) S.kal = { t: now, ev };
  } catch (e) { console.log('Kalender belum bisa diambil: ' + e.message) }
}
/* hasil CPI, PPI, NFP, pengangguran (BLS lewat FRED, cadangan BLS langsung) dan suku bunga (New York Fed). Dicek tiap 15 menit setelah rilis, selain itu 2 kali sehari */
const SERI = { CPIAUCSL: 'CUSR0000SA0', CPIAUCNS: 'CUUR0000SA0', PPIFIS: 'WPSFD4', PAYEMS: 'CES0000000001', UNRATE: 'LNS14000000' };
async function seri(now) {
  const K = Object.keys(SERI), o = Object.fromEntries(K.map(k => [k, {}]));
  try {
    const r = await fetch(`https://fred.stlouisfed.org/graph/fredgraph.csv?id=${K.join(',')}&cosd=${new Date((now - 500 * 86400) * 1e3).toISOString().slice(0, 10)}`, { signal: AbortSignal.timeout(20000), headers: { 'User-Agent': 'Mozilla/5.0' } });
    if (!r.ok) throw Error('HTTP ' + r.status);
    const [h, ...L] = (await r.text()).trim().split(/\r?\n/).map(x => x.split(',')); if (h.length != K.length + 1) throw Error('format berubah');
    for (const x of L) h.slice(1).forEach((k, i) => { const v = parseFloat(x[i + 1]); if (o[k] && v > 0) o[k][x[0].slice(0, 7)] = v });
  } catch {
    const r = await fetch('https://api.bls.gov/publicAPI/v1/timeseries/data/', { method: 'POST', signal: AbortSignal.timeout(20000), headers: { 'Content-Type': 'application/json' }, body: JSON.stringify({ seriesid: Object.values(SERI) }) }), j = await r.json();
    for (const s of j.Results?.series || []) { const k = K.find(x => SERI[x] == s.seriesID); for (const d of s.data) { const v = parseFloat(d.value); if (k && /^M(0\d|1[0-2])$/.test(d.period) && v > 0) o[k][`${d.year}-${d.period.slice(1)}`] = v } }
  }
  return o;
}
const blnLalu = (p, n) => { const [y, m] = p.split('-').map(Number), d = new Date(Date.UTC(y, m - 1 - n, 1)); return d.toISOString().slice(0, 7) };
function olah(o) {
  const akhir = k => Object.keys(o[k]).sort().at(-1), r1 = x => Math.round(x * 10) / 10, E1 = {}, mm = (k, p) => o[k][p] && o[k][blnLalu(p, 1)] ? r1((o[k][p] / o[k][blnLalu(p, 1)] - 1) * 100) : null, sel = (k, p) => o[k][p] && o[k][blnLalu(p, 1)] ? Math.round(o[k][p] - o[k][blnLalu(p, 1)]) : null;
  for (const [n, k, fn] of [['cpi', 'CPIAUCSL', mm], ['ppi', 'PPIFIS', mm], ['nfp', 'PAYEMS', sel], ['ur', 'UNRATE', (k, p) => o[k][p] ?? null]]) { const p = akhir(k), v = p && fn(k, p); if (Number.isFinite(v)) E1[n] = { p, v, v0: fn(k, blnLalu(p, 1)) } }
  const p = akhir('CPIAUCNS'), y = p && o.CPIAUCNS[blnLalu(p, 12)]; if (E1.cpi?.p == p && y) E1.cpi.yy = r1((o.CPIAUCNS[p] / y - 1) * 100);
  return E1;
}
const RILIS = { cpi: ['CPI', /^CPI m\/m/i, 1, '%'], ppi: ['PPI', /^PPI m\/m/i, 1, '%'], nfp: ['NFP', /Non-?Farm Employment/i, 1, ' ribu'], ur: ['Pengangguran', /^Unemployment Rate/i, -1, '%'] };
async function ekonomi(S, now, o, out) {
  const baru = [...NEWS, ...INFO].some(x => /CPI|PPI|NFP|FOMC/.test(x[1]) && now - x[0] > 0 && now - x[0] < 7200);
  if (S.eko && now - S.eko.t < (baru ? 840 : 43200)) return;
  const L = S.eko, N = { ...L, t: now }, n1 = x => x.toLocaleString('id-ID', { maximumFractionDigits: 2 }).replace('-', '−');
  try {
    const H = olah(await seri(now));
    for (const k in H) {
      if (L?.[k]?.p == H[k].p) { N[k] = { ...L[k], ...H[k], v0: H[k].v0 ?? L[k].v0 ?? null }; continue }
      const [nm, re, d, u] = RILIS[k], e = (S.kal?.ev || []).find(x => re.test(x.n) && x.t < now && now - x.t < 3 * 86400), fc = e ? parseFloat(String(e.f).replace('−', '-')) : NaN; N[k] = { ...H[k], ...(Number.isFinite(fc) ? { f: fc } : {}) };
      if (L && e && k != 'ur' && o.berita !== 0) {
        const c = Number.isFinite(fc) ? fc : H[k].v0, s = Number.isFinite(c) ? Math.sign(H[k].v - c) * d : 0;
        out.push({ t: `📊 ${nm} ${n1(H[k].v)}${u}`, b: `${Number.isFinite(fc) ? `Perkiraan ${n1(fc)}${u}, s` : 'S'}ebelumnya ${H[k].v0 == null ? '-' : n1(H[k].v0) + u}.\n${s > 0 ? 'Lebih panas: emas cenderung turun.' : s < 0 ? 'Lebih dingin: emas cenderung naik.' : 'Sesuai: reaksi emas biasanya campur.'}\nTunggu 30 menit, lalu ikuti order di situs.`, g: 'hasil' });
      }
    }
  } catch (e) { console.log('Data BLS belum bisa diambil: ' + e.message) }
  try {
    const R = (await J('https://markets.newyorkfed.org/api/rates/unsecured/effr/last/60.json')).refRates, a = R?.[0], b = R?.find(x => x.targetRateTo != a.targetRateTo);
    if (a?.targetRateTo > 0) {
      const ganti = b ? R.filter(x => x.targetRateTo == a.targetRateTo).at(-1).effectiveDate : null;
      if (L?.fed && L.fed.v != a.targetRateTo && o.berita !== 0) out.push({ t: `🏦 Bunga Fed ${n1(a.targetRateFrom)}–${n1(a.targetRateTo)}%`, b: `${a.targetRateTo > L.fed.v ? 'Naik. Biasanya menekan emas.' : 'Turun. Biasanya mendukung emas.'}`, g: 'hasil' });
      N.fed = { p: ganti || L?.fed?.p || a.effectiveDate, lo: a.targetRateFrom, v: a.targetRateTo, v0: b?.targetRateTo ?? L?.fed?.v0 ?? null };
    }
  } catch (e) { console.log('Suku bunga belum bisa diambil: ' + e.message) }
  S.eko = N;
}
async function antam(now) {
  const GA = 'https://logam-mulia-api.iamutaki.workers.dev/api/prices/anekalogam', day = async s => { const o = {}; for (const b of (await J(`${API}/${s}/ohlc?interval=1d&limit=500`)).bars) o[b.openTime.slice(0, 10)] = +b.close; return Object.entries(o).sort((a, b) => a[0] < b[0] ? -1 : 1) };
  const [ub1, p, hs, x, u] = await Promise.all([J(GA.replace('anekalogam', 'galeri24')).catch(() => null), J(GA).catch(() => null), J(GA + '/history?weight=1&length=30').catch(() => null), day('XAUUSD'), day('USDIDR')]);
  let i = 0, r = u[0]?.[1]; const v = [];
  for (const [d, c] of x) { while (i < u.length && u[i][0] <= d) r = u[i++][1]; if (new Date(d).getUTCDay() % 6) v.push(c * r / 31.1035) }
  const q = ratio(v); if (!q) return null;
  const z = zone(q, [.97, 1, 1.05]), us = ub1?.data?.find(y => y.materialType == 'UBS' && y.weight == 1 && y.sellPrice > 0), one = p?.data?.find(y => /^LM Antam/i.test(y.materialType) && y.weight == 1 && y.sellPrice > 0), o = {};
  for (const y of hs?.data || []) if (/^LM Antam/i.test(y.materialType) && y.sellPrice > 0) o[y.recordedDate] = y.sellPrice;
  const kem = one && Object.entries(o).filter(y => y[0] < one.recordedDate).sort((a, b) => a[0] < b[0] ? -1 : 1).at(-1)?.[1], ub = kem ? one.sellPrice - kem : null;
  return { t: ['🟢 Emas: boleh beli hari ini', '🟢 Emas: boleh beli hari ini', '🟡 Emas: cicil seperti biasa', '🔴 Emas: lagi mahal, jangan borong'][z], b: `${one ? `Antam 1 gram ${rp(one.sellPrice)}${ub == null ? '' : ub ? `, ${ub > 0 ? 'naik' : 'turun'} ${rp(Math.abs(ub))}` : ', sama seperti kemarin'}.\n` : ''}${us ? `UBS 1 gram ${rp(us.sellPrice)}, jual kembali ${rp(us.buybackPrice)}.\n` : ''}Harga emas ${pct((q - 1) * 100)} dari rata-rata 200 hari.`, g: 'emas' };
}
/* ---------- simpan catatan di repo ---------- */
const GH = () => ({ Authorization: `Bearer ${E.GITHUB_TOKEN}`, Accept: 'application/vnd.github+json', 'User-Agent': 'arah-pasar' }), URLF = () => `https://api.github.com/repos/${E.GITHUB_REPOSITORY}/contents/${FILE}`;
async function read(now) {
  const r = await fetch(`${URLF()}?ref=${E.GITHUB_REF_NAME}&t=${now}`, { headers: GH() });
  if (r.status == 404) return [{ mulai: now, sinyal: [], kirim: {}, arah: 0 }, null];
  if (!r.ok) throw Error('Catatan gagal dibaca: HTTP ' + r.status);
  const j = await r.json(); return [JSON.parse(Buffer.from(j.content, 'base64').toString()), j.sha];
}
async function save(S, sha) {
  for (let i = 0; i < 3; i++) {
    const r = await fetch(URLF(), { method: 'PUT', headers: GH(), body: JSON.stringify({ message: 'Catatan sinyal', branch: E.GITHUB_REF_NAME, content: Buffer.from(JSON.stringify(S, null, 1)).toString('base64'), ...(sha ? { sha } : {}) }) });
    if (r.ok) return;
    if (i == 2) throw Error('Catatan gagal disimpan: HTTP ' + r.status);
    await sleep(1500); sha = (await read(0))[1];
  }
}
async function run(now = Math.floor(Date.now() / 1000)) {
  const tes = E.GITHUB_EVENT_NAME == 'workflow_dispatch', c = readCode(E);
  if (!c) throw Error('Secret KODE belum ada. Isi di Settings > Secrets and variables > Actions.');
  const [S, sha] = await read(now), awal = JSON.stringify(S), o = c.o || {}, _k = o.kuat && ['b5', 'h1'].forEach(m => Object.assign(MODES[m], { sk: [4, 4], luar: 6 })), out = [], d = new Date(now * 1000), w = d.getUTCDay(), h = d.getUTCHours(), salah = [];
  const coba = async (n, fn) => { try { return await fn() } catch (e) { salah.push(`${n}: ${e.message}`) } };
  let info = null;
  if (!(w == 6 || (w == 5 && h >= 22) || (w == 0 && h < 22)) || tes) info = await coba('Harga emas', async () => gold(S, await load(), now, o, out));
  await kalender(S, now); await ekonomi(S, now, o, out);
  const nb = o.berita !== 0 && [...NEWS, ...INFO].find(x => x[0] - now > 300 && x[0] - now <= 2700);
  if (nb && !S.kirim['n' + nb[0]]) {
    const y = (S.kal?.ev || []).find(x => Math.abs(x.t - nb[0]) < 5400 && x.f && KRE[nb[1]]?.test(x.n));
    S.kirim['n' + nb[0]] = now; out.push({ t: `${nb[1]} keluar ${wib(nb[0])}`, b: `${y ? `Perkiraan ${y.f}, sebelumnya ${y.p || '-'}.\n` : ''}${nb[1] == 'FOMC' ? 'Bunga dipotong: emas cenderung naik. Bunga naik: cenderung turun.' : 'Di atas perkiraan: emas cenderung turun. Di bawah perkiraan: cenderung naik.'}\nTunggu 30 menit sesudahnya, jangan masuk dulu.`, g: 'berita' });
  }
  for (const [k, fn] of [['emas', () => antam(now)], ['crypto', () => crypto200(S, now)]]) if (o[k] !== 0 && (tes || (jam(now, 9) && !S.kirim[`${k}-${hari(now)}`]))) { const x = await coba(k, fn); if (x) { out.push(x); if (!tes) once(S, k, now) } }
  if (o.malam && jam(now, 20) && once(S, 'malam', now)) out.push({ t: 'Sudah catat uang hari ini?', b: 'Catat pemasukan dan pengeluaran sebentar, biar tidak lupa.', g: 'malam' });
  if (tes) out.unshift({ t: 'Tes berhasil', b: `Robot GitHub sudah tersambung ke HP ini.${info?.px ? ` XAUUSD ${f(info.px)}. ${info.d ? `Arah kompak ${arah(info.d)}, tunggu notifikasi order.` : 'Belum ada arah yang kompak.'}` : ' Tapi harga emas belum bisa diambil.'}`, g: 'tes' });
  delete S.izin;
  for (const x of out) try { await push(c, x) } catch (e) { salah.push(e.message); if (e.izin) { S.izin = 'mati'; break } }
  for (const k in S.kirim) if (now - S.kirim[k] > 3 * 86400) delete S.kirim[k];
  S.sinyal = S.sinyal.slice(-300);
  /* posisi yang masih jalan cukup disimpan tiap 2 jam, supaya riwayat repo tidak penuh */
  const inti = x => JSON.stringify({ ...x, order: x.order && { ...x.order, last: 0 }, sinyal: x.sinyal.map(s => s.res ? s : { ...s, last: 0, ca: 0, age: 0 }) }), A0 = JSON.parse(awal);
  if (inti(S) != inti(A0) || [...A0.sinyal.filter(s => !s.res), ...(A0.order ? [A0.order] : [])].some(s => now - s.last > 7200)) await save(S, sha);
  console.log(`Selesai. ${out.length} notifikasi, ${salah.length} masalah.`); for (const x of salah) console.log('::warning::' + x);
  if (tes && salah.length) throw Error('Ada bagian yang gagal, lihat peringatan di atas.');
}
/* jadwal yang gagal tidak dibuat merah supaya email GitHub tidak penuh; tes manual tetap merah */
if (E.GITHUB_ACTIONS) run().catch(e => { console.log('::error::' + e.message); process.exitCode = E.GITHUB_EVENT_NAME == 'workflow_dispatch' ? 1 : 0 });
