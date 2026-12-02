import*as F from'node:fs';
const P=process.env,I=P.MAKEFUN_INPUT_DIR??'/input',O=P.MAKEFUN_OUTPUT_DIR??'/output';
const D='#DIV/0!',V='#VALUE!',R='#REF!',N='#NAME?',A='#N/A',U='#NUM!';
const E=c=>({e:c}),e=v=>v&&v.e,fin=x=>isFinite(x)?x:E(U);
const at=s=>[s.charCodeAt()-64,+s.slice(1)];
const ps=s=>{
const t=[...s.matchAll(/\s*(?:(\d+\.?\d*)|("(?:[^"]|"")*")|(\$?[A-Z]\$?[1-9]\d?\d?(?::\$?[A-Z]\$?[1-9]\d?\d?)?)(?![\w.(])|(\w+)|(<>|<=|>=|[-+*/^&=<>%(),]))/g)];
let i=0;
const op=v=>t[i]?.[5]==v;
const ex=p=>{
let a;
if(p){a=ex(p-1);while('|^|*/|+-|&|<=><>='.split('|')[p].includes(t[i]?.[5]))a=[3,t[i++][5],a,ex(p-1)]}
else{
if(op('-')||op('+')){const o=t[i++][5];a=o=='-'?[3,'-',[0,0],ex(0)]:ex(0)}
else{
const[,u,g,f,w]=t[i++];
if(u!=undefined)a=[0,+u];else if(g!=undefined)a=[0,g.slice(1,-1).replace(/""/g,'"')];
else if(f!=undefined){
const z=f.replace(/\$/g,'').split(':'),p=at(z[0]),q=z[1]?at(z[1]):p;
a=[1,[mn(p[0],q[0]),mn(p[1],q[1]),mx(p[0],q[0]),mx(p[1],q[1])],!z[1]]}
else if(w!=undefined){
const W=w.toUpperCase();
if(op('(')){i++;const d=[];if(!op(')'))do{d.push(ex(5))}while(op(',')&&i++);i++;a=[2,W,d]}
else if(W=='TRUE'||W=='FALSE')a=[0,W=='TRUE'];
else a=[0,E(N)]}
else{a=ex(5);i++}}
while(op('%')){i++;a=[3,'/',a,[0,100]]}}
return a};
return ex(5)}
const EP=Date.UTC(1899,11,30),{min:mn,max:mx}=Math;
const num=v=>{
if(v===+v||v==null)return v??0;
if(!v?.charAt)return e(v)?v:+v;
const m=/^\s*([+-]?(\d+\.?\d*|\.\d+)([eE][+-]?\d+)?)\s*(%?)\s*$/.exec(v);
return m?+m[1]/100**!!m[4]:E(V)};
const txt=v=>v?.charAt?v:v==null?'':e(v)?v:v===!0||v===!1?(v?'TRUE':'FALSE'):''+(+v.toPrecision(15)||0);
const bl=v=>v===!0||v===!1?v:e(v)?v:v==null?!1:v===+v?!!v:({TRUE:!0,FALSE:!1}[v.toUpperCase()]??E(V));
const rk=v=>v===+v?0:v?.charAt?1:v==null?3:2;
const df=v=>v===+v?0:v?.charAt?'':!1;
const ord=(a,b)=>{
a??=df(b);
b??=df(a);
const x=rk(a)-rk(b);
if(x)return x;
if(rk(a)==1)a=a.toLowerCase(),b=b.toLowerCase();
return(a>b)-(a<b)};
const lk=(v,l,t)=>{
let f=-1,k=-1;
for(const x of l){k++;
if(!e(x)&&rk(x)==rk(v)){
const o=ord(x,v);
if(t==0){if(o==0)return k}
else if(t>0?o<=0:o>=0)f=k;
else break}}
return f};
const rc=n=>n[0]==1?n[1]:null;
const wn=n=>(v=>e(v)?v:Math.trunc(v))(num(ev(n)));
const sd=(a,l)=>!a[0]||a[2]?E(V):((t,n)=>e(t)||e(n)?e(t)?t:n:n<0?E(V):l?t.slice(0,n):n?t.slice(-n):'')(txt(ev(a[0])),wn(a[1]??[0,1]));
const pt=(a,k)=>a.length-1?E(V):(n=>e(n)?n:(n=Math.floor(n))<61||n>2958465?E(U):+new Date(EP+n*864e5).toISOString().slice(0,10).split('-')[k])(num(ev(a[0])));
let ev,get;
const co=q=>{const o=[];for(let r=q[1];r<=q[3];r++)for(let c=q[0];c<=q[2];c++)o.push(get(c,r));return o};
const N2=(a,f)=>{const o=[];for(const n of a){const q=rc(n);for(const v of q?co(q):[num(ev(n))]){if(e(v))return v;v===+v&&o.push(v)}}return f(o)};
const vr=(a,lo,hi)=>{if(!a[lo-1]||a[hi])return E(V);const v=ev(a[0]),q=rc(a[1]);return e(v)?v:v==null?E(A):q?[v,q]:E(V)};
const FN={
SUM:a=>N2(a,x=>fin(x.reduce((a,b)=>a+b,0))),
AVERAGE:a=>N2(a,x=>x.length?fin(x.reduce((a,b)=>a+b,0)/x.length):E(D)),
MIN:a=>N2(a,x=>x.length?mn(...x):0),
MAX:a=>N2(a,x=>x.length?mx(...x):0),
COUNT:a=>a.flatMap(n=>{const q=rc(n);return q?co(q).filter(v=>v===+v):[ev(n)]}).filter(v=>v===+v||v===!0||v===!1||v?.charAt&&!e(num(v))).length,
IF:a=>{if(!a[1]||a[3])return E(V);const c=bl(ev(a[0]));return e(c)?c:c?ev(a[1]):a[2]?ev(a[2]):!1},
VLOOKUP:a=>{
const r=vr(a,3,4);if(e(r))return r;
const[v,q]=r;
const col=wn(a[2]),ap=a[3]?bl(ev(a[3])):!0;if(e(col))return col;if(e(ap))return ap;
if(col-1>>>0>q[2]-q[0])return E(col<1?V:R);
const k=lk(v,co([q[0],q[1],q[0],q[3]]),ap);
return k<0?E(A):get(q[0]+col-1,q[1]+k)},
INDEX:a=>{
if(!a[1]||a[3])return E(V);
const q=rc(a[0]);if(!q)return E(V);
let row=wn(a[1]),col=a[2]?wn(a[2]):1;
if(e(row)||e(col))return e(row)?row:col;
if(!a[2]&&q[1]==q[3]&&q[2]>q[0]){col=row;row=1}
if(row-1>>>0>q[3]-q[1]||col-1>>>0>q[2]-q[0])return E(row<1||col<1?V:R);
return get(q[0]+col-1,q[1]+row-1)},
MATCH:a=>{
const r=vr(a,2,3);if(e(r))return r;
const[v,q]=r;
let t=a[2]?wn(a[2]):1;
if(e(t))return t;
if(q[1]!=q[3]&&q[0]!=q[2])return E(A);
const k=lk(v,co(q),t);
return k<0?E(A):k+1},
CONCAT:a=>{let s='',t;for(const n of a){const q=rc(n);for(const v of q?co(q):[ev(n)]){if(e(t=txt(v)))return t;s+=t}}return s},
LEFT:a=>sd(a,1),RIGHT:a=>sd(a,0),
LEN:a=>a.length-1?E(V):(t=>e(t)?t:t.length)(txt(ev(a[0]))),
DATE:a=>{
if(a.length-3)return E(V);
const p=a.map(wn),x=p.find(e);if(x)return x;
if(p[0]-1900>>>0>8099)return E(U);
const s=(Date.UTC(p[0],p[1]-1,p[2])-EP)/864e5;return!(s<61||s>2958465)?s:E(U)},
YEAR:a=>pt(a,0),MONTH:a=>pt(a,1),DAY:a=>pt(a,2)};
const wb=t=>{
const M={},H=[];
t.split('\n').forEach(l=>{
if(!l)return;
const[r,s]=l.split('\t'),z=at(r),x={r};
if(s[0]=='='){x.a=ps(s.slice(1));H.push(x)}
else x.v=s[0]=="'"?s.slice(1):({TRUE:!0,FALSE:!1}[s]??(/^-?\d+(\.\d+)?$/.test(s)?+s:s));
M[z[1]*32+z[0]]=x});
H.forEach(f=>{
const wk=([k,a,b,c])=>{
if(k==1){for(let r=a[1],q;r<=a[3];r++)for(q=a[0];q<=a[2];q++){const g=M[r*32+q];g?.a&&f.d.push(g)}}
else if(k==3)wk(b),wk(c);
else if(k==2)b.forEach(wk)};
f.d=[];wk(f.a)});
let T=0;
H.forEach(f=>{
T++;
const s=[...f.d];
for(let w;w=s.pop();){if(w==f){f.z=1;break}if(w.m!=T){w.m=T;s.push(...w.d)}}});
get=(c,r)=>{
const x=M[r*32+c];
if(!x?.a)return x?.v??null;
if(x.z)return E('#CIRC!');
x.v??=ev(x.a)??0;
return x.v};
ev=([k,a,b,c])=>{
if(k==0)return a;
if(k==1)return b?get(a[0],a[1]):E(V);
if(k==2)return FN[a]?FN[a](b):E(N);
const x=ev(b),y=ev(c);
if(a=='&')return((s,t)=>e(s)?s:e(t)?t:s+t)(txt(x),txt(y));
if('<=><>='.includes(a)){
if(e(x)||e(y))return e(x)?x:y;
const o=ord(x,y);
return{'=':o==0,'<>':o!=0,'<':o<0,'>':o>0,'<=':o<=0,'>=':o>=0}[a]}
const u=num(x),v=num(y);if(e(u)||e(v))return e(u)?u:v;
if(a=='/')return!v?E(D):fin(u/v);
if(a=='^'){
if(!u)return!v?E(U):v<0?E(D):0;
return fin(u**v)}
return fin(a=='+'?u+v:a=='-'?u-v:u*v)};
return H.map(x=>(v=>x.r+'\t'+(v?.charAt?'"'+v+'"':v===!0?'TRUE':v===!1?'FALSE':e(v)?v.e:`${v||0}`)+'\n')(get(...at(x.r)))).join('')}
F.readdirSync(I).forEach(i=>{
const d=O+'/'+i;
F.mkdirSync(d,{recursive:!0});
F.readdirSync(d).forEach(f=>F.rmSync(d+'/'+f,{recursive:!0}));
F.writeFileSync(d+'/values.txt',wb(F.readFileSync(I+'/'+i+'/workbook.txt')+''))})
