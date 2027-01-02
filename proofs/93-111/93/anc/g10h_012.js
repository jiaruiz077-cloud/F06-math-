/* Exact G10h outer012 construction, for the indicated face list. */
const data=(()=>{
const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a};
const trim=p=>{while(p.length>1&&p.at(-1)===0n)p.pop();return p};
const add=(a,b)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0n)+(b[i]||0n)));
const neg=a=>a.map(x=>-x);const sub=(a,b)=>add(a,neg(b));
const mul=(a,b)=>{let c=Array(a.length+b.length-1).fill(0n);a.forEach((x,i)=>b.forEach((y,j)=>c[i+j]+=x*y));return trim(c)};
const content=a=>a.reduce(gcd,0n);const primitive=a=>{let g=content(a);if(!g)return[0n];if(a.at(-1)<0n)g=-g;return a.map(x=>x/g)};
const zero=a=>a.length===1&&a[0]===0n;
const prem=(a,b)=>{a=a.slice();while(!zero(a)&&a.length>=b.length){let d=a.length-b.length,c=a.at(-1),s=b.at(-1);a=sub(a.map(x=>x*s),[...Array(d).fill(0n),...b.map(x=>x*c)]);a=primitive(a)}return a};
const pgcd=(a,b)=>{a=primitive(a);b=primitive(b);while(!zero(b))[a,b]=[b,prem(a,b)];return primitive(a)};
const divexact=(a,b)=>{if(a.length<b.length)throw Error("divdeg");let r=a.slice(),q=Array(a.length-b.length+1).fill(0n);while(!zero(r)&&r.length>=b.length){let d=r.length-b.length;if(r.at(-1)%b.at(-1))throw Error("divnotexact");q[d]=r.at(-1)/b.at(-1);r=sub(r,[...Array(d).fill(0n),...b.map(x=>x*q[d])]);}if(!zero(r))throw Error("divres");return trim(q)};
const Q=(p,q=[1n])=>{if(typeof p!=="object")p=[BigInt(p)];if(typeof q!=="object")q=[BigInt(q)];p=trim(p);q=trim(q);if(zero(q))throw Error("q0");if(zero(p))return[[0n],[1n]];let g=pgcd(p,q);if(g.length>1){p=divexact(p,g);q=divexact(q,g)}let c=gcd(content(p),content(q));if(q.at(-1)<0n)c=-c;return[p.map(x=>x/c),q.map(x=>x/c)]};
const A=(a,b)=>Q(add(mul(a[0],b[1]),mul(b[0],a[1])),mul(a[1],b[1])),N=a=>Q(neg(a[0]),a[1]),S=(a,b)=>A(a,N(b)),M=(a,b)=>Q(mul(a[0],b[0]),mul(a[1],b[1])),D=(a,b)=>Q(mul(a[0],b[1]),mul(a[1],b[0]));
const det=(a,b,c)=>S(M(S(b[0],a[0]),S(c[1],a[1])),M(S(b[1],a[1]),S(c[0],a[0])));
const symbol=Q([0n,1n]);
function orient(F,outer){
let f=F.map(x=>x.slice()),key=x=>x.slice().sort().join(","),idx=f.findIndex(x=>key(x)===key(outer));f[idx]=outer.slice();let done=new Set([idx]),todo=[idx];
for(let i of todo)for(let j=0;j<f.length;j++)if(!done.has(j)){let common=f[i].filter(v=>f[j].includes(v));if(common.length!==2)continue;let [a,b]=common;if(f[i][(f[i].indexOf(a)+1)%3]!==b)[a,b]=[b,a];let c=f[j].find(v=>v!==a&&v!==b);f[j]=[b,a,c];done.add(j);todo.push(j)}
return f.filter((_,j)=>j!==idx)}
function solve(F,outer=[1,4,2],area={}){let best=null;const ar=t=>Q(area[t.slice().sort().join('')]||1);
 const f=orient(F,outer),V=[...new Set(F.flat())],p={[outer[0]]:[Q(0),Q(0)],[outer[2]]:[Q(1),Q(0)],[outer[1]]:[Q(0),Q(Object.values(area).reduce((a,b)=>a+b,0)||11)]},firsts=f.filter(t=>t.filter(v=>p[v]).length===2);
 function rec(p,ord){let u=V.find(v=>!p[v]);if(u===undefined){let res=f.map(t=>S(det(...t.map(v=>p[v])),ar(t)));let r=res.filter(q=>!zero(q[0]));if(r.length===0)return null;let G=r[0][0];for(let q of r.slice(1))G=pgcd(G,q[0]);return{p,ord,eqs:res,poly:G}}
 for(let v of V.filter(v=>!p[v])){let edges=f.filter(t=>t.includes(v)&&t.filter(w=>!!p[w]).length===2).map(t=>{let i=t.indexOf(v);return [p[t[(i+1)%3]],p[t[(i+2)%3]],ar(t)]});
 for(let i=0;i<edges.length;i++)for(let j=i+1;j<edges.length;j++){
 let[a,b,A1]=edges[i],[c,d,A2]=edges[j];
 let a1=S(a[1],b[1]),b1=S(b[0],a[0]),c1=S(A1,S(M(a[0],b[1]),M(a[1],b[0])));
 let a2=S(c[1],d[1]),b2=S(d[0],c[0]),c2=S(A2,S(M(c[0],d[1]),M(c[1],d[0])));
 let detm=S(M(a1,b2),M(a2,b1));if(zero(detm[0]))continue;
 let np={...p,[v]:[D(S(M(c1,b2),M(c2,b1)),detm),D(S(M(a1,c2),M(a2,c1)),detm)]};
 let r=rec(np,[...ord,v]);if(r&&(!best||r.poly.length>best.poly.length))best=r;if(best&&best.poly.length>=6)return best;
 }}return best;}
 for(let t of firsts){let v=t.find(v=>!p[v]),i=t.indexOf(v),a=p[t[(i+1)%3]],b=p[t[(i+2)%3]],a1=S(a[1],b[1]),b1=S(b[0],a[0]),c1=S(ar(t),S(M(a[0],b[1]),M(a[1],b[0]))),xy;
 if(!zero(b1[0]))xy=[symbol,D(S(c1,M(a1,symbol)),b1)];else xy=[D(S(c1,M(b1,symbol)),a1),symbol];
 let r=rec({...p,[v]:xy},[v]);if(r&&(!best||r.poly.length>best.poly.length))best=r;if(best&&best.poly.length>=6)return best;
 }if(best)return best;throw Error("no order")
}
const stringify=x=>JSON.parse(JSON.stringify(x,(_,y)=>typeof y==="bigint"?String(y):y));
let F="012,013,025,035,124,136,146,247,257,358,368,469,479,578,689,789".split(",").map(s=>s.split("").map(Number)),base=F.filter(f=>!f.includes(9));
let rr=[];for(let j of [0,1]){let H=[...base,...(j===0?[[4,6,8],[4,8,7]]:[[4,6,7],[6,8,7]])],u=j===0?6:4;let A=[...new Set(H.filter(f=>f.includes(u)).flat())].filter(v=>v!==u),[a,b]=H.find(f=>f.includes(u)).filter(v=>v!==u),c=H.find(f=>f.includes(u)&&f.includes(b)&&!f.includes(a)).find(v=>v!==u&&v!==b),d=A.find(v=>![a,b,c].includes(v)),rest=H.filter(f=>!f.includes(u));
for(let i of [0,1]){let C=[...rest,...(i===0?[[a,b,c],[a,c,d]]:[[a,b,d],[b,c,d]])],area=Object.fromEntries(C.filter(f=>f.slice().sort().join("")!=="012").map((f,k)=>[f.slice().sort().join(""),k<C.length-3?1:2]));let r=solve(C,[0,2,1],area);rr.push({j,u,i,link:[a,b,c,d],H:C,area,...r})}}
return stringify(rr);
})();
const seeds=[{"j":0,"u":6,"i":0,"roots":[0.1274542143616293,0.19890664904822336,0.30331501640760483,0.35897435897437147,0.41647796633639056]},{"j":0,"u":6,"i":1,"roots":[0.11790373715406707,0.2307692307692285,0.2731161736320632,0.6499607494448567,0.7026090833587506]},{"j":1,"u":4,"i":0,"roots":[0.11072462965412921,0.12371077738176067,0.19126996521052503,0.37201571834473446,0.6552703624003029]},{"j":1,"u":4,"i":1,"roots":[0.12642146118579317,0.22267939928717,0.4331063509903952,0.6696282930205264,0.748164495516118]}];
(()=>{
const B=10n**60n;const floor=(a,b)=>{if(b<0n)return floor(-a,-b);let q=a/b,r=a%b;return r<0n?q-1n:q};const ceil=(a,b)=>-floor(-a,b);
const I=n=>[BigInt(n)*B,BigInt(n)*B],add=(a,b)=>[a[0]+b[0],a[1]+b[1]],neg=a=>[-a[1],-a[0]],sub=(a,b)=>add(a,neg(b));
const mm=a=>[a.reduce((x,y)=>x<y?x:y),a.reduce((x,y)=>x>y?x:y)];
const mul=(a,b)=>{let [x,y]=mm(a.flatMap(s=>b.map(t=>s*t)));return[floor(x,B),ceil(y,B)]};
const sg=a=>a[0]>0n?1:a[1]<0n?-1:0;
const div=(a,b)=>{if(!sg(b))throw Error("den0");let vals=a.flatMap(s=>b.map(t=>[floor(s*B,t),ceil(s*B,t)]));return[mm(vals.map(x=>x[0]))[0],mm(vals.map(x=>x[1]))[1]]};
const evI=(p,x)=>p.map(BigInt).reduceRight((s,a)=>add(mul(s,x),I(a)),I(0)),evQ=(q,x)=>div(evI(q[0],x),evI(q[1],x));
function pSign(p,x){let n=p.length-1,r=0n;for(let i=0;i<=n;i++)r+=BigInt(p[i])*x**BigInt(i)*B**BigInt(n-i);return r>0n?1:r<0n?-1:0}
function bracket(p,x){let X=BigInt(Math.floor(x*1e9));let a=(X-3n)*(B/10n**9n),b=(X+4n)*(B/10n**9n);if(pSign(p,a)*pSign(p,b)!==-1)throw Error("bracket");let s=pSign(p,a);while(b-a>10n**10n){let m=(a+b)/2n,t=pSign(p,m);if(!t){a=m-1n;b=m+1n;break;}if(t===s)a=m;else b=m}return[a,b]}
function orient(F,outer){let f=F.map(x=>x.slice()),key=x=>x.slice().sort().join(","),idx=f.findIndex(x=>key(x)===key(outer));f[idx]=outer.slice();let done=new Set([idx]),todo=[idx];for(let i of todo)for(let j=0;j<f.length;j++)if(!done.has(j)){let common=f[i].filter(v=>f[j].includes(v));if(common.length!==2)continue;let[a,b]=common;if(f[i][(f[i].indexOf(a)+1)%3]!==b)[a,b]=[b,a];let c=f[j].find(v=>v!==a&&v!==b);f[j]=[b,a,c];done.add(j);todo.push(j)}return f.filter((_,j)=>j!==idx)}
function det(a,b,c){return sub(mul(sub(b[0],a[0]),sub(c[1],a[1])),mul(sub(b[1],a[1]),sub(c[0],a[0])))}
function jac(F,p){let M=F.slice(0,-1).map(f=>{let row=[];for(let v=3;v<10;v++){if(!f.includes(v)){row.push(I(0),I(0));continue}let i=f.indexOf(v),j=f[(i+1)%3],k=f[(i+2)%3];row.push(sub(p[j][1],p[k][1]),sub(p[k][0],p[j][0]))}return row});let sign=1;for(let i=0;i<M.length;i++){let j=i;while(j<M.length&&!sg(M[j][i]))j++;if(j===M.length)throw Error("pivot");if(j!==i){[M[j],M[i]]=[M[i],M[j]];sign=-sign}sign*=sg(M[i][i]);for(let j=i+1;j<M.length;j++){let a=div(M[j][i],M[i][i]);for(let k=i+1;k<M.length;k++)M[j][k]=sub(M[j][k],mul(a,M[i][k]));M[j][i]=I(0)}}return sign}
const midpoint=(p,q)=>p.map((x,i)=>div(add(x,q[i]),I(2)));
let rr=data.map(x=>({...x,roots:seeds.find(s=>s.j===x.j&&s.u===x.u&&s.i===x.i).roots})),F=orient("012,013,025,035,124,136,146,247,257,358,368,469,479,578,689,789".split(",").map(s=>s.split("").map(Number)),[0,2,1]),out=[];
if(rr.length!==4||rr.some(R=>R.poly.length!==6||R.roots.length!==5))throw Error("expected four quintics with five isolated roots each");
for(let R of rr)for(let xi of R.roots){let x=bracket(R.poly,xi),p=Object.fromEntries(Object.entries(R.p).map(([v,xy])=>[v,xy.map(q=>evQ(q,x))]));let [a,b,c,d]=R.link,[u,v]=R.i===0?[a,c]:[b,d];p[R.u]=midpoint(p[u],p[v]);[u,v]=R.j===0?[4,8]:[6,7];p[9]=midpoint(p[u],p[v]);
let areas=F.map(f=>det(...f.map(v=>p[v]))),A=F.map((f,i)=>{let q=f.includes(9)?div(I(1),I(2)):I(1);return areas[i][0]<=q[0]&&areas[i][1]>=q[1]});
if(!A.every(Boolean)||!areas.every(a=>sg(a)>0))throw Error("area");
let js=jac(F,p);out.push({i:R.i,j:R.j,xi,js,bracket:x.map(String),p:Object.fromEntries(Object.entries(p).map(([v,xy])=>[v,xy.map(q=>q.map(String))]))})}
for(let i=0;i<out.length;i++)for(let j=i+1;j<out.length;j++){let p=out[i].p,q=out[j].p,sep=Object.keys(p).some(v=>p[v].some((a,k)=>BigInt(a[1])<BigInt(q[v][k][0])||BigInt(q[v][k][1])<BigInt(a[0])));if(!sep)throw Error("overlap")}
console.log(out.map(({i,j,xi,js})=>({i,j,xi,js})))
const sums={'+':{'-':0,'+':0},'-':{'-':0,'+':0}};
for(let R of out){let p=Object.fromEntries(Object.entries(R.p).map(([v,xy])=>[v,xy.map(q=>q.map(BigInt))]));let k;
if(R.j===0)k=sg(det(p[6],p[7],p[9]));
else{let q=midpoint(p[4],p[8]),a=sub(q[0],p[9][0]),b=sub(q[1],p[9][1]);k=sg(add(mul(a,sub(p[6][0],p[7][0])),mul(b,sub(p[6][1],p[7][1]))))}
if(!k)throw Error("sign uncertain");
for(let g of [1,-1]){let s=R.j===0?k:g*k;sums[g===1?"+":"-"][s===1?"+":"-"]+=R.js;}
}
if(out.length!==20||out.reduce((a,r)=>a+r.js,0)!==0||Object.values(sums).some(s=>!Object.values(s).some(x=>x!==0)))throw Error('certificate failed');console.log(JSON.stringify(sums));
})();
