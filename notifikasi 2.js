/* notifikasi.js: robot sinyal XAUUSD Arah Pasar untuk Cloudflare Workers */
/* ===== Mesin sinyal XAUUSD =====
   Tembusan searah tren besar: candle tutup melewati harga tertinggi/terendah n candle sebelumnya,
   dan arah harian, H4, serta H1 harus kompak (lihat gate). h = jam London.
   SL = sl x ATR14. TP dalam kelipatan SL, w = porsi yang ditutup. Setelah TP1, SL pindah ke entry. max = batas umur posisi (candle), wm = candle pemanasan. */
const MODES={
  b5:{name:'Scalping M5',tf:300,kind:'brk',n:288,tr:1,h:[1,21],f:'',sl:4,tps:[1,3,8],w:[.25,.25,.5],max:216,wm:60},
  b15:{name:'Intraday M15',tf:900,kind:'brk',n:192,tr:1,h:[1,21],f:'',sl:4,tps:[1,3,8],w:[.25,.25,.5],max:144,wm:44}};
const lastSun=(y,m)=>{const d=new Date(Date.UTC(y,m+1,0,1));return d/1000-d.getUTCDay()*86400};
const londonOff=t=>{const y=new Date(t*1000).getUTCFullYear();return t>=lastSun(y,2)&&t<lastSun(y,9)?3600:0};
const openHour=(t,m)=>{const h=Math.floor((t+londonOff(t))/3600)%24;return h>=m.h[0]&&h<m.h[1]};
/* arah satu timeframe dari candle yang sudah tutup: [waktu tutup, harga>EMA20>EMA50 = 1 / kebalikan = -1 / campur = 0] */
function emT(B,tf){let a=null,b;return B.map(k=>{const c=k[4];if(a==null)a=b=c;else{a+=(c-a)*2/21;b+=(c-b)*2/51}return[k[0]+tf,c>a&&a>b?1:c<a&&a<b?-1:0]})}
/* tren harian: [waktu tutup, arah, EMA50, harga, jarak dari EMA50 dalam ATR harian] */
function trendD1(B){let e=null,at=0,p=null;const h=[],o=[];for(const b of B){e=e==null?b[4]:e+(b[4]-e)*2/51;const r=p?Math.max(b[2]-b[3],Math.abs(b[2]-p[4]),Math.abs(b[3]-p[4])):b[2]-b[3];at=p?at+(r-at)/14:r;p=b;h.push(e);const q=h[h.length-4];o.push([b[0]+86400,q==null?0:b[4]>e&&e>q?1:b[4]<e&&e<q?-1:0,e,b[4],(b[4]-e)/(at||1)])}return o}
/* gerbang: 1 / -1 hanya kalau tren harian, H4 dan H1 kompak dan harga minimal 1 ATR harian dari EMA50 harian */
function gate(D1,H4,H1){let e=null;const d=trendD1(D1),L=D1.map(b=>e=e==null?b[4]:e+(b[4]-e)*2/201),g=emT(H4,14400);let i=0,j=0;return emT(H1,3600).map(([t,h])=>{while(i<d.length&&d[i][0]<=t)i++;while(j<g.length&&g[j][0]<=t)j++;const x=d[i-1],y=j?g[j-1][1]:0,s=x?x[1]:0,k=x?x[4]*(s||Math.sign(x[4])):0;return[t,s&&h==s&&y==s&&k>=1?s:0,{d1:s,h4:y,h1:h,far:k,ema:x?x[2]:0,px:x?x[3]:0,e200:x?L[i-1]:0,up:x?(x[3]>L[i-1]?1:-1):0}]})}
/* jadwal berita besar AS, jam New York (sumber: bls.gov dan federalreserve.gov) */
const nthSun=(y,m,n)=>{const d=new Date(Date.UTC(y,m,1));return Date.UTC(y,m,1+(7-d.getUTCDay())%7+7*(n-1))/1e3};
const NY=(s,h)=>{const t=Date.parse(s+'T00:00:00Z')/1e3,y=+s.slice(0,4);return t+(h+(t>=nthSun(y,2,2)&&t<nthSun(y,10,1)?4:5))*3600};
const NEWS=[['CPI',8.5,'2027-01-13 2027-02-11 2027-03-10 2027-04-13 2027-05-12 2027-06-10 2027-07-14 2027-08-11 2027-09-14 2027-10-14 2027-11-10 2027-12-10'],['NFP',8.5,'2027-01-08 2027-02-05 2027-03-05 2027-04-02 2027-05-07 2027-06-04 2027-07-02 2027-08-06 2027-09-03 2027-10-08 2027-11-05 2027-12-03'],['FOMC',14,'2027-01-27 2027-03-17 2027-04-28 2027-06-09 2027-07-28 2027-09-15 2027-11-17 2028-01-26']].flatMap(([k,h,s])=>s.split(' ').map(d=>[NY(d,h),k])).sort((a,b)=>a[0]-b[0]);
/* tidak ada sinyal baru dari 4 jam sebelum sampai 15 menit sesudah berita */
const newsAt=t=>NEWS.find(([e])=>t>=e-14400&&t<e+900)||null;
class Engine{
  constructor(mode,spr,trend,dig=2){Object.assign(this,{mode,m:MODES[mode],spr,trend,dig,b:[],av:0,atr:0,real:0,e20:0,e50:0,rsi:50,g:0,l:0,pd:0,md:0,adx:0,cur:null,hist:[],ti:0})}
  dir(t){while(this.ti<this.trend.length&&this.trend[this.ti][0]<=t)this.ti++;return this.ti?this.trend[this.ti-1][1]:0}
  range(){const n=this.m.n;if(!n||this.b.length<n)return null;let hi=-1e9,lo=1e9;for(let i=this.b.length-n;i<this.b.length;i++){const x=this.b[i];if(x[2]>hi)hi=x[2];if(x[3]<lo)lo=x[3]}return{hi,lo}}
  past(k){this.b.push(k)} /* isi awal batas tertinggi/terendah dari candle H1 */
  calm(){return this.real>=100?this.av:null} /* rata-rata panjang ATR (200 candle) */
  hit(o,h,l,t){const s=this.cur;if(!s)return;const d=s.d,w=d>0?l:h,g=d>0?h:l;
    if(d*(w-s.sl)<=0){const px=d*(o-s.sl)<0?o:s.sl;return this.end(t,s.h?`TP${s.h} · BE`:'SL',px)}
    while(d*(g-s.tps[s.h])>=0){s.g+=this.m.w[s.h]*this.m.tps[s.h];s.left-=this.m.w[s.h];s.h++;s.ev.push([t,'TP'+s.h]);if(s.h==s.tps.length)return this.end(t,'TP'+s.h,s.tps[s.h-1]);s.sl=s.e}}
  check(k,t){const c=this.cur;if(!c)return;const x=c.d>0?0:this.spr(k[4]);this.hit(k[1]+x,k[2]+x,k[3]+x,t)}
  end(t,res,px){const s=this.cur;s.res=res;s.out=px;s.t2=t;s.r=s.g+(s.h==s.tps.length?0:s.left*s.d*(px-s.e)/s.risk);this.hist.push(s);this.cur=null}
  /* arah candle k menurut aturan; dipakai saat candle tutup dan untuk "siap-siap" */
  read(k,r){const m=this.m,c=k[4],bd=Math.abs(c-k[1])/(this.atr||1);
    if(m.kind=='pull'){const u=this.e20>this.e50;return bd>m.bd&&(u?k[3]<=this.e20&&c>this.e20&&c>k[1]:k[2]>=this.e20&&c<this.e20&&c<k[1])?(u?1:-1):0}
    return r?(c>r.hi?1:c<r.lo?-1:0):0}
  /* jarak dari EMA20 dalam ATR; live = candle k belum masuk hitungan */
  ext(d,k,live){let e=this.e20,a=this.atr;if(live){const p=this.b[this.b.length-1];e+=(k[4]-e)*2/21;if(p)a+=(Math.max(k[2]-k[3],Math.abs(k[2]-p[4]),Math.abs(k[3]-p[4]))-a)/14}return d*(k[4]-e)/(a||1)}
  /* mutu: A kalau harga harian juga di sisi yang sama dari rata-rata 200 hari */
  grade(d){return this.ti&&this.trend[this.ti-1][2].up==d?'A':'B'}
  side(d,tr){return this.m.tr==1?d==tr:this.m.tr==2?d!=-tr:true}
  pass(d,k,live){const m=this.m;if(m.ax&&this.adx<m.ax)return false;if(m.xt&&this.ext(d,k,live)<m.xt)return false;if(m.f=='quiet'){const a=this.calm();return a!=null&&this.atr<a}if(m.f=='ema')return d*(this.e20-this.e50)>0&&d*(k[4]-this.e20)>0;if(m.f=='body')return Math.abs(k[4]-k[1])>this.atr;return true}
  bar(k){const t=k[0]+this.m.tf,p=this.b[this.b.length-1],r=this.cur?null:this.range();this.check(k,t);if(this.cur&&++this.cur.age>=this.m.max)this.end(t,'Waktu habis',k[4]+(this.cur.d>0?0:this.spr(k[4])));
    if(this.real++&&p){this.atr+=(Math.max(k[2]-k[3],Math.abs(k[2]-p[4]),Math.abs(k[3]-p[4]))-this.atr)/14;this.e20+=(k[4]-this.e20)*2/21;this.e50+=(k[4]-this.e50)*2/51;const up=k[2]-p[2],dn=p[3]-k[3];this.pd+=((up>dn&&up>0?up:0)-this.pd)/14;this.md+=((dn>up&&dn>0?dn:0)-this.md)/14;this.adx+=(100*Math.abs(this.pd-this.md)/((this.pd+this.md)||1)-this.adx)/14;const d=k[4]-p[4];this.g+=(Math.max(d,0)-this.g)/14;this.l+=(Math.max(-d,0)-this.l)/14;this.rsi=this.g+this.l?100*this.g/(this.g+this.l):50}
    else{this.atr=k[2]-k[3];this.e20=this.e50=k[4]}
    if(this.real<=60)this.av=((this.av||0)*(this.real-1)+this.atr)/this.real;else this.av+=(this.atr-this.av)/200;const tr=this.dir(t);let d=0;
    if(!this.cur&&this.real>=this.m.wm&&openHour(k[0],this.m)&&!newsAt(t)){const R=r||this.range();d=this.read(k,R);if(d&&(!this.side(d,tr)||!this.pass(d,k)))d=0;
      if(d){const sp=this.spr(k[4]),risk=Math.max(this.m.sl*this.atr,8*sp),e=k[4]+(d>0?sp:0),f=x=>+x.toFixed(this.dig),sl=f(e-d*risk);
        const x=this.ext(d,k);this.cur={id:this.mode+t,gr:this.grade(d),x,adx:this.adx,mode:this.mode,d,e:f(e),risk,sl,sl0:sl,tps:this.m.tps.map(x=>f(e+d*x*risk)),h:0,g:0,left:1,ev:[],lvl:this.m.kind=='pull'?f(this.e20):d>0?R.hi:R.lo,rsi:Math.round(this.rsi),e20:this.e20,e50:this.e50,tr,t,age:0}}}
    this.b.push(k);if(this.b.length>900)this.b.splice(0,400)}
}

/* ===== Notifikasi HP lewat Web Push (Cloudflare Worker, dijalankan tiap menit) =====
   Settings > Variables and Secrets : KODE (Secret) = kode dari tombol lonceng di situs
   Settings > Trigger Events        : Cron * * * * *                                  */
const WEB = 'https://devania1121.github.io/upgraded-invention/';
const API = 'https://biquote.io/api/XAUUSD/ohlc', SPREAD = 0.25, HALF = 0.07;
const wib = t => { const d = new Date((t + 25200) * 1000); return d.toISOString().slice(11, 16).replace(':', '.') + ' WIB' };
const f = n => n.toFixed(2), pips = n => Math.round(Math.abs(n) / 0.1);
const sleep = ms => new Promise(r => setTimeout(r, ms));

async function bars(iv, n) {
  const r = await fetch(`${API}?interval=${iv}&limit=${n}`);
  if (!r.ok) throw Error('Harga gagal diambil: HTTP ' + r.status);
  return (await r.json()).bars.map(b => [Date.parse(b.openTime) / 1000, b.open - HALF, b.high - HALF, b.low - HALF, b.close - HALF]).reverse();
}
const enc = new TextEncoder(), cat = (...a) => { const o = new Uint8Array(a.reduce((s, x) => s + x.length, 0)); let i = 0; for (const x of a) { o.set(x, i); i += x.length } return o };
const b64 = b => btoa(String.fromCharCode(...new Uint8Array(b))).replace(/\+/g, '-').replace(/\//g, '_').replace(/=+$/, '');
const ub64 = s => Uint8Array.from(atob(s.replace(/-/g, '+').replace(/_/g, '/')), c => c.charCodeAt(0));
function readCode(env) {
  const k = String(env.KODE || '').trim();
  if (!k) return null;
  try { const j = JSON.parse(new TextDecoder().decode(ub64(k.replace(/^ARAHNOTIF\./, '')))); if (j.e && j.p && j.a && j.d) return j } catch {}
  throw Error('KODE tidak terbaca. Salin ulang dari tombol lonceng di situs.');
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
  if (r.status == 404 || r.status == 410) throw Error('Izin di HP sudah berubah. Buka lonceng di situs, salin kode baru, lalu ganti KODE.');
  if (!r.ok) throw Error('Notifikasi ditolak: HTTP ' + r.status);
}
/* jalankan mesin pada candle yang sudah tutup sampai waktu `until` */
function engine(mode, data, until) {
  const tf = MODES[mode].tf, e = new Engine(mode, () => SPREAD, gate(data.d1.filter(b => b[0] + 86400 <= until), data.h4.filter(b => b[0] + 14400 <= until), data.h1.filter(b => b[0] + 3600 <= until)));
  const B = data[tf == 300 ? 'm5' : 'm15'].filter(b => b[0] + tf <= until);
  for (const h of data.h1) if (B.length && h[0] + 3600 <= B[0][0]) for (let i = 0; i < 3600 / tf; i++) e.past([h[0] + i * tf, h[1], h[2], h[3], h[4]]);
  for (const b of B) e.bar(b);
  return e;
}
/* rem yang sama dengan situs: satu posisi, berhenti setelah 2 SL sehari (WIB) */
function brake(data, now) {
  const pri = ['b15', 'b5'], day = t => Math.floor((t + 25200) / 86400), kept = [], no = {}, all = [];
  for (const m of pri) { const e = engine(m, data, now); all.push(...e.hist, ...(e.cur ? [e.cur] : [])) }
  all.sort((a, b) => a.t - b.t || pri.indexOf(a.mode) - pri.indexOf(b.mode));
  for (const s of all) {
    const done = kept.filter(x => x.t2 <= s.t);
    if (done.filter(x => day(x.t2) == day(s.t) && x.r < -.001).length >= 2) no[s.id] = 'sudah 2 kali SL hari ini.';
    else if (done.length < kept.length) no[s.id] = 'masih ada sinyal lain yang terbuka.';
    else kept.push(s);
  }
  return no;
}
/* now = awal menit saat cron berjalan. Tanpa penyimpanan: peristiwa dihitung dari menit yang baru lewat saja */
function events(data, now) {
  const out = [];
  for (const mode of ['b15', 'b5']) {
    const tf = MODES[mode].tf, P = Math.floor((now - 60) / tf) * tf, name = MODES[mode].name, e = engine(mode, data, P), c = e.cur;
    if (c) { /* TP / SL dari candle M1 */
      const m1 = data.m1.filter(b => b[0] >= P && b[0] < now), last = m1.filter(b => b[0] == now - 60);
      for (const b of m1) if (b[0] < now - 60 && e.cur) e.check(b, b[0] + 60);
      if (e.cur && last.length) {
        const h = c.h; e.check(last[0], now);
        const side = c.d > 0 ? 'BUY' : 'SELL';
        const skip = brake(data, P)[c.id], say = (t, b) => skip || out.push({ k: 'tp', t, b: `${side} ${name} yang masuk ${wib(c.t)}. ${b}`, g: c.id }); /* sinyal yang dilewati tidak dikabari lagi */
        if (!e.cur) /^TP\d$/.test(c.res) ? say(`✅ ${c.res} kena`, `Posisi selesai di ${f(c.out)}.`) : c.res == 'SL' ? say('❌ Kena SL', `Tutup di ${f(c.out)}, −${pips(c.risk)} pips.`) : say('⚪ Posisi selesai', `Sisa posisi tutup di harga entry (${c.res}).`);
        else if (c.h > h) say(`✅ TP${c.h} kena`, `Harga ${f(c.tps[c.h - 1])}. Tutup seperempat posisi. ${c.h == 1 ? `Pindahkan SL ke entry ${f(c.e)}` : 'SL tetap di entry'}.`);
      }
    }
    if (now % tf == 0) { /* sinyal baru tepat saat candle tutup */
      const x = engine(mode, data, now), s = x.cur, l = x.hist[x.hist.length - 1];
      if (s && s.t == now) {
        const up = s.d > 0;
        const no = brake(data, now)[s.id];
        out.push(no ? { k: 'entry', t: `⏸ ${up ? 'BUY' : 'SELL'} muncul, lewati dulu`, b: `${name}. Alasannya ${no}`, g: s.id }
          : { k: 'entry', t: `${up ? '🟢 BUY' : '🔴 SELL'} XAUUSD di ${f(s.e)}`, b: `${name}, ${wib(now)}\nSL ${f(s.sl)} (−${pips(s.risk)} pips)\nTP1 ${f(s.tps[0])}, TP2 ${f(s.tps[1])}, TP3 ${f(s.tps[2])}\n${s.gr == 'A' ? 'Kualitas kuat.' : 'Kualitas biasa, boleh dilewati atau setengah lot.'} Kalau harga sudah jauh, jangan dikejar.`, g: s.id });
      } else if (l && l.t2 == now && l.res == 'Waktu habis' && !brake(data, now)[l.id]) out.push({ k: 'tp', t: '⏱ Posisi ditutup', b: `${l.d > 0 ? 'BUY' : 'SELL'} ${name} yang masuk ${wib(l.t)} sudah sampai batas waktu. Kalau kamu ikut, tutup di sekitar ${f(l.out)}.`, g: l.id });
    }
  }
  return out;
}
async function load(now) {
  const [m5, m15, h1, h4, d1, m1] = await Promise.all([bars('5m', 400), bars('15m', 220), bars('1h', 168), bars('4h', 180), bars('1d', 500), bars('1m', 20)]);
  return { m5, m15, h1, h4, d1, m1 };
}
/* kabar pagi: arah harian, H4, H1 */
function morning(data, now) {
  const cl = (B, z) => B.filter(b => b[0] + z <= now), g = gate(cl(data.d1, 86400), cl(data.h4, 14400), cl(data.h1, 3600)).at(-1), a = x => x > 0 ? 'naik' : x < 0 ? 'turun' : 'campur';
  if (!g) return null;
  const z = g[2], px = data.m1.at(-1)?.[4];
  return { t: `Emas pagi ini ${px ? f(px) : ''}`.trim(), b: `Harian ${a(z.d1)}, H4 ${a(z.h4)}, H1 ${a(z.h1)}.\n${g[1] ? `Semua kompak. Siap-siap cari ${g[1] > 0 ? 'BUY' : 'SELL'}.` : 'Belum kompak, tunggu dulu.'}`, g: 'pagi' };
}
async function run(env, now) {
  const c = readCode(env);
  if (!c) return;
  const o = c.o || {}, d = new Date(now * 1000), w = d.getUTCDay(), h = d.getUTCHours(), day = now % 86400;
  if (o.malam && day == 46800) await push(c, { t: 'Sudah catat uang hari ini?', b: 'Catat pemasukan dan pengeluaran sebentar, biar tidak lupa.', g: 'malam' });
  const nb = o.berita !== 0 && NEWS.find(x => x[0] - now == 1800);
  if (nb) await push(c, { t: `${nb[1]} 30 menit lagi`, b: `Keluar ${wib(nb[0])}. Jangan buka posisi emas baru. Kalau masih pegang posisi, pastikan SL terpasang.`, g: 'berita' });
  if (w == 6 || (w == 5 && h >= 23) || (w == 0 && h < 22)) return; /* pasar tutup */
  await sleep(2500);
  let data = await load(now);
  for (let i = 0; i < 3 && !data.m1.some(b => b[0] == now - 60); i++) { await sleep(3000); data = await load(now) }
  if (o.pagi && day == 3600 && w > 0) { const x = morning(data, now); if (x) await push(c, x) }
  for (const x of events(data, now)) if (x.k == 'entry' || o.tp !== 0) await push(c, x);
}
export default {
  async scheduled(ctl, env, ctx) { ctx.waitUntil(run(env, Math.floor(ctl.scheduledTime / 60000) * 60)) },
  async fetch(req, env) {
    const say = t => new Response(t, { headers: { 'Content-Type': 'text/plain; charset=utf-8', 'Access-Control-Allow-Origin': '*' } });
    try {
      const c = readCode(env);
      if (!c) return say('Belum ada KODE. Isi dulu di Settings > Variables and Secrets.');
      if (req.method == 'POST' && new URL(req.url).pathname == '/tes') {
        if ((await req.text()).trim() != c.a) return say('KODE di Cloudflare berbeda dengan HP ini. Salin ulang kodenya, lalu Deploy.');
        await push(c, { t: 'Tes berhasil', b: 'Notifikasi sinyal XAUUSD sudah jalan di HP ini.', g: 'tes' });
        return say('Tes terkirim. Notifikasinya muncul sebentar lagi.');
      }
      return say('Notifikasi Arah Pasar aktif.');
    } catch (e) { return say(String(e.message)) }
  }
};
