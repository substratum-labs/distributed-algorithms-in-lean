"""Compare Lean's local rows and decisions with an independent finite simulator."""
import ast
import subprocess
import tempfile
from pathlib import Path

source = r'''
import DistributedAlgorithms.TurpinCoan
open DistributedAlgorithms.TurpinCoan

def sample (k : Nat) : Execution 4 Bool where
  input := fun p => k.testBit p.val
  good := fun p => p.val != 3
  absent := false
  fallback := false
  valueWire := fun q _ => some (k.testBit (4 + q.val))
  flagWire := fun q _ => k.testBit (8 + q.val % 2)

def encode (k : Nat) (q : Fin 4) : Nat := Id.run do
  let e := sample k
  let b := fun x : Bool => if x then 1 else 0
  return differences e q + 8 * b (perplexed e 1 q) + 16 * b (alert e 1 q) +
    32 * b (recovery e 1 q) + 64 * b (decision e 1 (fun _ => false) q) +
    128 * b (decision e 1 (fun _ => true) q)
#eval ((List.range 1024).flatMap fun k => (List.finRange 4).map (encode k))
'''

def bit(k, i):
    return bool((k >> i) & 1)

def reference(k, q):
    inputs = [bit(k, i) for i in range(4)]
    rows = [[inputs[p] if p < 3 or p == r else bit(k, 4 + r)
             for p in range(4)] for r in range(4)]
    differences = [sum(v != inputs[r] for v in rows[r]) for r in range(4)]
    perplexed = [2*d >= 3 for d in differences]
    flags = [perplexed[p] if p < 3 or p == q else bit(k, 8 + q % 2)
             for p in range(4)]
    alert = sum(flags) >= 2
    retained = [rows[q][p] for p in range(4) if not flags[p]]
    recovery = sum(retained) * 2 > len(retained)
    decision = recovery if perplexed[q] else inputs[q]
    return (differences[q] + 8*perplexed[q] + 16*alert + 32*recovery + 64*decision)

with tempfile.TemporaryDirectory() as directory:
    path = Path(directory) / 'Differential.lean'
    path.write_text(source)
    output = subprocess.run(['lake', 'env', 'lean', str(path)], check=True,
                            capture_output=True, text=True).stdout
    actual = ast.literal_eval(output.strip())
expected = [reference(k, q) for k in range(1024) for q in range(4)]
assert len(actual) == len(expected)
for i, (got, want) in enumerate(zip(actual, expected)):
    assert got == want, f'configuration {i // 4}, receiver {i % 4}: {got} != {want}'
print(f'{len(actual)} local-row and decision comparisons passed')
