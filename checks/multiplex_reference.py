"""Independent ordered physical-packet evaluator for the local multiplexed relay."""
import subprocess

SHAPES=[(0,0),(1,0),(2,0),(3,0),(4,1),(5,1),(4,1),(4,1),(4,1),(3,0)]

def edge(case,n,p,q):
    if case==3:return abs(p-q)==1
    if case==9:return (p+1)%n==q
    return not (case==8 and p==0 and q==1)

def routes(case,n,s,d,k):
    if s==d:return [[s] for _ in range(k)]
    if case==3:return [list(range(s,d+(1 if s<d else -1),1 if s<d else -1))]
    if case==9:
        around=list(range(s,n))+list(range(s));return [around[:around.index(d)+1]]
    if k==1:return [[s,d]]
    other=[v for v in range(n) if v not in (s,d)]
    second=[s,other[0],d]
    third=[s,*other[1:],d]
    if case==6:third=second[:]
    if case==7:third=[s,other[0],other[1],other[0],d]
    return [[s,d],second,third]

def source_value(seed,mode,s,d):
    return None if mode==0 or (mode==1 and (seed+7*s+11*d)%4==0) else (13*s+5*d+seed)%17

def malicious(n,k,seed,r,p,q):
    if seed==0:return []
    out=[(n+1,n+2,k+3,999)]
    for s in range(n+1):
        for d in range(n+1):
            for i in range(k+1):
                if (seed+2*r+3*p+5*q+7*s+11*d+13*i)%5<2:
                    value=(seed+r+p+3*q+5*s+7*d+i)%23
                    out.extend([(s,d,i,value),(s,d,i,value+100)])
    return out

def decode(f,values):
    return next((v for v in values if values.count(v)>=f+1),None)

def encode(v):return 0 if v is None else v+1

def simulate(case,seed,bad,mode):
    n,f=SHAPES[case];k=2*f+1
    paths=[[routes(case,n,s,d,k) for d in range(n)] for s in range(n)]
    state=[[[[source_value(seed,mode,s,d) if v==s else None for _ in range(k)] for d in range(n)] for s in range(n)] for v in range(n)]
    cumulative=0;rows=[]
    for r in range(n+3):
        ports=[[[] for _ in range(n)] for _ in range(n)]
        if r:
            for p in range(n):
                for q in range(n):
                    if p==q or not edge(case,n,p,q):continue
                    if p==bad:ports[p][q]=malicious(n,k,seed,r,p,q);continue
                    for s in range(n):
                        for d in range(n):
                            if s==d:continue
                            for i,path in enumerate(paths[s][d]):
                                if r<len(path) and path[r-1:r+1]==[p,q] and state[p][s][d][i] is not None:
                                    ports[p][q].append((s,d,i,state[p][s][d][i]))
            updated=[[[row[:] for row in node] for node in state[v]] for v in range(n)]
            for s in range(n):
                for d in range(n):
                    if s==d:continue
                    for i,path in enumerate(paths[s][d]):
                        if r<len(path):
                            p,q=path[r-1:r+1]
                            updated[q][s][d][i]=next((v for a,b,j,v in ports[p][q] if (a,b,j)==(s,d,i)),None)
            state=updated
        counts=[len(ports[p][q]) if p!=bad else 0 for p in range(n) for q in range(n)]
        sent=sum(counts);cumulative+=sent
        flat=[encode(state[v][s][d][i]) for v in range(n) for s in range(n) for d in range(n) for i in range(k)]
        decoded=[encode(decode(f,state[d][s][d])) for s in range(n) for d in range(n)]
        rows.append([case,n,f,seed,bad,mode,r,sent,cumulative,*flat,*counts,*decoded])
    return rows

def scenarios():
    for case,(n,f) in enumerate(SHAPES):
        for seed in [0,1]:
            for bad in ([n] if n<2 else [n,1]):
                for mode in [0,1,2]:yield case,seed,bad,mode

def main():
    result=subprocess.run(["lake","env","lean","--run","checks/MultiplexedTransmissionDifferential.lean"],check=True,capture_output=True,text=True)
    actual=[list(map(int,line.split(","))) for line in result.stdout.splitlines()]
    expected=[];count=slots=0
    for args in scenarios():
        rows=simulate(*args);count+=1;n,f=SHAPES[args[0]];slots+=len(rows)*n**3*(2*f+1)
        if args[1]==0 and args[3]==0:assert all(row[8]==0 for row in rows)
        if args[0] in [0,1,2,3,4,5,6,9]:assert all(row[8]<=n*(n-1)*(2*f+1)*max(0,n-1) for row in rows)
        if args[0] in [0,1,2,3,4,5,9] and (args[2]==n or f>=1):
            for row in rows:
                if row[6]<n-1:continue
                decoded=row[9+n**3*(2*f+1)+n*n:]
                for src in range(n):
                    for dst in range(n):
                        if src!=dst and src!=args[2] and dst!=args[2]:
                            assert decoded[src*n+dst]==encode(source_value(args[1],args[3],src,dst)),(args,row[6],src,dst)
        expected.extend(row+[row[7],row[8]] for row in rows)
    assert len(actual)==len(expected)==678,(len(actual),len(expected))
    for number,(a,b) in enumerate(zip(actual,expected)):
        if a!=b:
            diff=next((i for i,(x,y) in enumerate(zip(a,b)) if x!=y),min(len(a),len(b)))
            raise AssertionError((number,a[:9],b[:9],len(a),len(b),diff,a[diff:diff+5],b[diff:diff+5]))
    print(f"{count} multiplexed scenarios; {len(actual)} boundaries; {slots} cache slots plus decodes, actual port counts and counters matched.")

if __name__=="__main__":main()
