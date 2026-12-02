"""Independent local-cache relay and physical-port evaluator."""
import subprocess

CASES = [
    (5,1,[[0,4],[0,1,4],[0,2,3,4]],[5,1,2]),
    (5,1,[[0,1,4],[0,2,4],[0,3,4]],[5,1,2]),
    (5,1,[[0,1,4],[0,1,2,4],[0,3,4]],[5,1,2]),
    (4,0,[[0,1,2,3]],[4,1]),
    (4,0,[[0,1,2,1,3]],[4,1]),
    (2,1,[[0,1],[0,1],[0,1]],[2,0]),
    (5,1,[[0,4],[0,1,4],[0,2,3,4]],[5,1,2]),
]


def encode(value):
    return 0 if value is None else value+1


def flags(n, paths, missing=False):
    valid = all(path and path[0]==0 and path[-1]==n-1
                and len(set(path))==len(path)
                and all(a!=b and not (missing and a==1 and b==4) for a,b in zip(path,path[1:])) for path in paths)
    disjoint = all(set(a).intersection(b).issubset({0,n-1})
                   for i,a in enumerate(paths) for b in paths[i+1:])
    injective = len({tuple(path) for path in paths})==len(paths)
    return [int(valid),int(disjoint),int(injective)]


def faulty(f,seed,r,p,q):
    result=[(2*f+7,100+seed)]
    for tag in range(2*f+2):
        if (seed+3*r+5*p+7*q+tag)%4<2:
            value=(seed+r+tag+q)%11
            result += [(tag,value),(tag,30+value)]
    return result


def decode(f, slots):
    for value in slots:
        if slots.count(value)>=f+1:
            return value
    return None


def simulate(n,f,paths,seed,bad,input_value,missing=False):
    k=2*f+1
    state=[[input_value if p==0 else None for _ in range(k)] for p in range(n)]
    total=0
    output=[]
    for r in range(n+2):
        sent=[]
        if r:
            for i,path in enumerate(paths):
                if r<len(path):
                    p,q=path[r-1:r+1]
                    if p!=q and not (missing and p==1 and q==4) and p!=bad and state[p][i] is not None:
                        sent.append((p,q,i,state[p][i]))

        def wire(p,q):
            if not r or p==q or (missing and p==1 and q==4):
                return []
            if p==bad:
                return faulty(f,seed,r,p,q)
            return [(tag,value) for a,b,tag,value in sent if a==p and b==q]

        physical=sum(len(wire(p,q)) for p in range(n) if p!=bad
                     for q in range(n) if p!=q)
        updated=[row[:] for row in state]
        if r:
            for i,path in enumerate(paths):
                if r<len(path):
                    p,q=path[r-1:r+1]
                    updated[q][i]=next((v for tag,v in wire(p,q) if tag==i),None)
        state=updated
        total+=len(sent)
        assert physical==len(sent)
        output.append([len(sent),physical,total,encode(decode(f,state[n-1]))]+
                      [encode(v) for row in state for v in row])
    return output


def main():
    raw=subprocess.check_output(
        ["lake","env","lean","--run","checks/PathTransmissionDifferential.lean"],text=True)
    actual={}
    for line in raw.splitlines():
        row=[int(v) for v in line.split(",")]
        key=tuple(row[:7])
        assert key not in actual,key
        actual[key]=row[7:]
    scenarios=boundaries=slots=0
    for case,(n,f,paths,bads) in enumerate(CASES):
        certificate=flags(n,paths,case==6)
        for seed in range(4):
            for bad in bads:
                for input_code in [0,1,8]:
                    value=None if input_code==0 else input_code-1
                    scenarios+=1
                    for t,expected in enumerate(simulate(n,f,paths,seed,bad,value,case==6)):
                        key=case,n,f,seed,bad,input_code,t
                        assert actual.pop(key)==certificate+expected,key
                        if certificate[0]:
                            assert expected[2]<=(2*f+1)*(n-1),key
                        if (certificate[0] and certificate[1] and bad not in (0,n-1)
                                and int(bad<n)<=f and t>=n-1):
                            assert expected[3]==input_code,key
                        if input_code==0 and bad==n:
                            assert expected[2]==0,key
                        boundaries+=1
                        slots+=n*(2*f+1)
    assert not actual
    print(f"{scenarios} route scenarios; {boundaries} boundaries; {slots} Lean cache slots matched, together with parsing, decode and event/port counts.")


if __name__ == "__main__":
    main()
