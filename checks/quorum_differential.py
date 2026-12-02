"""Compare finite Lean local rows with an independently computed simulator."""
import ast
import subprocess
import tempfile
from pathlib import Path

source = r'''
import DistributedAlgorithms.QuorumReduction
open DistributedAlgorithms.QuorumReduction

def sample (k : Nat) : Execution 4 Bool where
  input := fun p => k.testBit p.val
  good := fun p => p.val != 3
  fallback := false
  firstWire := fun q _ => if k.testBit (4 + q.val) then some (some true) else some (some false)
  secondWire := fun q _ => if k.testBit (8 + q.val) then some (some true) else none

def enc (x : Option Bool) : Nat := match x with
  | none => 0
  | some false => 1
  | some true => 2

def encode (k : Nat) (q : Fin 4) : Nat := Id.run do
  let e := sample k
  return enc (candidate e 1 q) + 3 * enc (plurality e 1 q) +
    9 * (if vote e 1 q then 1 else 0) + 18 * (if decision e 1 (fun _ => true) q then 1 else 0)
#eval ((List.range 4096).flatMap fun k => (List.finRange 4).map (encode k))
'''

def bit(k, i):
    return bool(k & (1 << i))

def reference(k, q):
    inputs = [bit(k, i) for i in range(4)]
    first = [[inputs[p] if p < 3 or p == r else bit(k, 4 + r)
              for p in range(4)] for r in range(4)]
    candidates = [next((x for x in row if row.count(x) >= 3), None) for row in first]
    second = [candidates[p] if p < 3 or p == q else
              (True if bit(k, 8 + q) else None) for p in range(4)]
    values = [x for x in second if x is not None]
    plurality = max(values, key=values.count) if values else None
    vote = any(values.count(x) >= 3 for x in values)
    encode = lambda x: 0 if x is None else 2 if x else 1
    return encode(candidates[q]) + 3 * encode(plurality) + 9 * vote + 18 * (plurality is True)

with tempfile.TemporaryDirectory() as directory:
    path = Path(directory) / 'Differential.lean'
    path.write_text(source)
    output = subprocess.run(['lake', 'env', 'lean', str(path)], check=True,
                            capture_output=True, text=True).stdout
    actual = ast.literal_eval(output.strip())
expected = [reference(k, q) for k in range(4096) for q in range(4)]
assert actual == expected, next((i, x, y) for i, (x, y) in enumerate(zip(actual, expected)) if x != y)
print(f'{len(actual)} independent local-row comparisons passed')
