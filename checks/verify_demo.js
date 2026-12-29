const fs = require("fs"),assert=require("node:assert");
const src=fs.readFileSync(require("node:path").resolve(__dirname,"../demo/interval-lab.html"),"utf8").split("<script>")[1].split("let m=model(")[0];
const api = Function(src+"\nreturn {bound,form,model,bestWindow,hit,near,displacement,attaining,quarterFamily};")();
const {bound,form,model,bestWindow,hit,near,displacement,attaining,quarterFamily}=api;
let ntest=0, seed=23985;
const rand=()=>((seed=Math.imul(seed,1664525)+1013904223>>>0)/4294967296);
for(let p of [1/6,1/4,1/3,2/5,1/2,3/5,2/3,3/4,4/5]){
  for(let i=0;i<500;i++){
    let kind=["sample","equal","one","optimal"][i];
    let a=1+17*rand();
    let m=model(...(i<4?form(p,kind):[a,1+(18-a)*rand(),55*rand(),55*rand()]),p);
    assert(Math.abs(m.A.reduce((n,[l,r])=>n+(r-l),0)-20)<1e-8);
    assert(m.len/20<bound(p)+1e-8);
    if(near(p,1/3)&&m.len>60+1e-8)assert(displacement(m.a,m.b,m.g,m.h)<=20*(61-m.len)+1e-8,JSON.stringify(m));
    if(kind==="optimal")assert(near(m.len/20,bound(p)));
    if(kind==="one")assert(near(m.len/20,Math.max(1,1/p-1)));
    if(near(p,1/3)&&kind==="sample"){
      assert(near(m.len,61)&&near(m.first,-2)&&near(m.last,59));
      assert(near(bestWindow(m.A,27).value,10/27));
      assert(near(hit(m.A,27,30),20));
    }
    for(let j=0;j<80;j++){
      let x=m.left+(m.right-m.left)*rand();
      let v=bestWindow(m.A,x);
      const inside=m.H.some(([l,r])=>x>=l-1e-10&&x<=r+1e-10);
      assert(inside===(v.value>=p-1e-10));
      const r=rand()*(m.right-m.left);
      assert(hit(m.A,x,r)/(2*r)<v.value+1e-8);
      ntest++;
    }
  }
}
for(let i=0;i<=300;i++){
  let e=i/1300;
  let a=attaining(e),m=model(...a,1/3);
  assert(near(m.len,61-e));assert(near(displacement(...a),20*e));
}
for(let i=0;i<=100;i++){
  const m=model(...quarterFamily(i),.25);
  assert(near(m.len,260/3));
  assert(m.H.length===1);
}
console.log("All 101 steps of the optimal quarter-level slider passed.");
console.log("301 sharp stability examples passed.");
console.log("Demo checks passed at all nine levels, "+ntest+" center/radius comparisons.");
