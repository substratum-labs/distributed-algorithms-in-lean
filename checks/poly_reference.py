"""Concrete round-by-round composition, independent of the per-tag Lean evaluator."""
from itertools import product
import subprocess
import sys
def simulate(n,f,bad,x,badinit,badecho):
    G=set(range(n))-bad
    first_round={}; states={}; accepted={q:set() for q in G}; rows=[]; total=0
    for t in range(1,2*(f+1)+1):
        logical=set()
        if t%2:
            s=(t-1)//2
            logical={p for p in G if p not in first_round and (x[p] if not s else len(accepted[p])>=f+s)}
            for p in logical:first_round[p]=t
            total+=len(logical)*(n-1)
            for p in range(n):
                seen_init={q for q in G if (p in logical if p in G else badinit(t,p,q))}
                states[t,p]=[seen_init,set(),{q:set() for q in G},set()]
        for (r,p),(initial,done,row,acks) in states.items():
            if t<=r:continue
            sends=initial-done if t==r+1 else {q for q in G-done if len(row[q])>=f+1}
            done.update(sends);total+=len(sends)*(n-1)
            for q in G:
                row[q].update(sends)
                row[q].update(a for a in bad if badecho(t,r,p,a,q))
                if len(row[q])>=n-f:acks.add(q);accepted[q].add(p)
        rows.append((sorted(logical),[sorted(accepted[q]) for q in sorted(G)],total))
    decisions={len(accepted[q])>=2*f+1 for q in G}; assert len(decisions)==1
    if len({x[q] for q in G})==1:assert decisions=={bool(x[min(G)])}
    return rows
def check():
    count=late=unequal=0
    for n,f,m in [(1,0,0),(4,1,0),(4,1,1),(7,2,2)]:
        for bits in range(1<<(n-m)):
            bad=set(range(m))
            x=[False]*m+[bool(bits>>i&1) for i in range(n-m)]
            for seed in range(32):
                rows=simulate(n,f,bad,x,lambda t,p,q:(seed+3*q+5*p+7*t)%11<5,
                    lambda t,r,p,a,q:(seed+5*t+7*r+2*p+3*a+q)%13<6)
                count+=1;late+=bool(f and rows[-2][0])
                unequal+=any(len({tuple(s) for s in row[1]})>1 for row in rows)
    rows = simulate(4, 1, {0}, [False, True, False, False],
        lambda t,p,q: (12+3*q+5*p+7*t)%11 < 5,
        lambda t,r,p,a,q: (12+5*t+7*r+2*p+3*a+q)%13 < 6)
    assert rows == [([1], [[], [], []], 3), ([], [[0,1], [0,1], [1]], 18),
                    ([2], [[0,1], [0,1], [0,1]], 24),
                    ([], [[0,1,2], [0,1,2], [0,1,2]], 36)]
    rows = simulate(4, 1, {0}, [False]*4, lambda *_: True, lambda *_: False)
    assert rows[-1] == ([], [[0], [0], [0]], 18)
    for f in (1,2,3,4):
        n=3*f+1;rows=simulate(n,f,set(range(f)),[False]*n,lambda *_: True,lambda *_: False)
        assert rows[-1][2]==f*(f+1)*(n-f)*(n-1)
    print(count,'finite PolyByz compositions;',late,'with final-stage honest activation;',unequal,'with differing good source sets at a boundary; repeated-origin cost family verified')

def compare(full):
    args = ['lake', 'env', 'lean', '--run', 'checks/PolyByzDifferential.lean']
    if full:
        args.append('full')
    records = {}
    for line in subprocess.check_output(args, text=True).splitlines():
        row = [int(field) for field in line.split(',')]
        key = tuple(row[:6])
        assert key not in records, key
        records[key] = row[6:]
    total = 0
    cases = 0
    for n, f, m in [(1, 0, 0), (4, 1, 0), (4, 1, 1), (7, 2, 2)]:
        for bits, seed in product(range(2**(n-m)), range(32)):
            if not full and (bits+3*seed)%79 and (n,m,bits,seed)!=(4,1,1,12):
                continue
            cases += 1
            inputs = [False]*m + [bool(bits>>i & 1) for i in range(n-m)]
            trace = simulate(n, f, set(range(m)), inputs,
                lambda t,p,q: (seed+3*q+5*p+7*t)%11 < 5,
                lambda t,r,p,a,q: (seed+5*t+7*r+2*p+3*a+q)%13 < 6)
            for t, (senders, source_sets, cost) in enumerate(trace, 1):
                key = n,f,m,bits,seed,t
                expected = [sum(2**p for p in senders), cost]
                expected.extend(sum(2**p for p in sources) for sources in source_sets)
                expected.extend(int(len(sources)>=2*f+1) if t==2*(f+1) else 9 for sources in source_sets)
                assert records.pop(key) == expected, key
                total += 1
    assert not records
    print(cases, 'Lean/reference executions and', total, 'round boundaries matched activations, honest source sets, physical traffic and decision observations')

if __name__ == '__main__':
    check()
    compare('--full' in sys.argv[1:])
