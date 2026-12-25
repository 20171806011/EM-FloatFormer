// Usage: node test_p68_reference.mjs path/to/p68_reference.js path/to/p68_benchmark.json
import {execFileSync} from "node:child_process";
import {readFileSync} from "node:fs";
import assert from "node:assert/strict";
const [source,reference]=process.argv.slice(2);
if(!source||!reference)throw new Error("supply compiler and expected JSON paths");
const got=JSON.parse(execFileSync(process.execPath,[source],{encoding:"utf8"}));
const want=JSON.parse(readFileSync(reference,"utf8"));
function eq(x,y,path="root"){
  assert.equal(typeof x,typeof y,path);
  if(typeof y==="number"){assert.ok(Math.abs(x-y)<=1e-10*Math.max(1,Math.abs(y)),path+" number");return;}
  if(y!==null&&typeof y==="object"){
    assert.deepEqual(Object.keys(x).sort(),Object.keys(y).sort(),path+" keys");
    for(const key of Object.keys(y))eq(x[key],y[key],path+"."+key);
  }else assert.equal(x,y,path);
}
eq(got,want);
assert.equal(got.threshold.wrong_published,0);assert.equal(got.loweringChecks,25350);
assert.equal(got.certificateChecks,270400);assert.equal(got.budgetChecks,5076);
assert.equal(got.optional_dense_digital_fused.fusionChecks,4225);
console.log("OK: primitive lowerings, digital fusion, whole-graph error certificates, exact budget enumeration, abstention, and resource checks");
