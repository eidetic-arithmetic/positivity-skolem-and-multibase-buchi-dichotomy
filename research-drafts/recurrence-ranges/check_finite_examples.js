// Illustrative exact arithmetic, not a general recurrence-classification proof.
let trace=[2n,5n];
for(let n=2;n<20;n++)trace.push(5n*trace[n-1]-5n*trace[n-2]);
const expected=[2n,5n,15n,50n,175n,625n,2250n,8125n];
expected.forEach((x,i)=>{if(trace[i]!==x)throw Error("trace: "+i);});
for(let n=0;n<19;n++){
  const a=2n**BigInt(n)+3n**BigInt(n),b=2n**BigInt(n+1)+3n**BigInt(n+1);
  if(3n*a-b!==2n**BigInt(n)||b-2n*a!==3n**BigInt(n))throw Error("two power decoding: "+n);
}
console.log("Trace:",trace.slice(0,8).map(String).join(", "));
console.log("Two power identities agree at indices 0–18.");
