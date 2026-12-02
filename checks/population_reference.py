"""Independent original-network and three-simulator port execution."""
import subprocess


def send(seed, p, q, t, old):
    return None if (p+2*q+t+seed)%4 == 0 else 100*p+10*q+3*t+old


def faulty(seed, t, b, c, p, q):
    if (t+b+2*c+seed)%5 == 0 or (3*t+b+c+p+q+seed)%3 == 0:
        return None
    return 10000+100*t+10*p+q+seed


def advance(p, t, old, received):
    return (3*old+11*p+7*t+sum(
        (q+1)*(value if value is not None else q+1)
        for q, value in enumerate(received)))%997


def simulate(n, seed, bad):
    original = [10*p+(7 if seed>> (p%3)&1 else 2) for p in range(n)]
    blocks = [[10*p+(7 if seed>>b&1 else 2) for p in range(n)] for b in range(3)]
    trace = []
    for t in range(4):
        trace.append(original + [blocks[p%3][p] for p in range(n)])
        next_original = []
        for q in range(n):
            received = [send(seed,p,q,t,original[p]) if p==q or p%3!=bad
                        else faulty(seed,t,p%3,q%3,p,q) for p in range(n)]
            next_original.append(advance(q,t,original[q],received))
        next_blocks = [block[:] for block in blocks]
        for b in range(3):
            for q in range(n):
                if q%3!=b:
                    continue
                received = []
                for p in range(n):
                    a = p%3
                    if a==b or a!=bad:
                        received.append(send(seed,p,q,t,blocks[a][p]))
                    else:
                        received.append(faulty(seed,t,a,b,p,q))
                next_blocks[b][q]=advance(q,t,blocks[b][q],received)
        original, blocks = next_original, next_blocks
    return trace


def main():
    output = subprocess.check_output(
        ["lake","env","lean","--run","checks/ByzantinePopulationDifferential.lean"],text=True)
    actual = {}
    for line in output.splitlines():
        values = [int(x) for x in line.split(",")]
        key = tuple(values[:4])
        assert key not in actual, key
        actual[key] = values[4:]
    boundaries = states = 0
    for n in [3,4,5,7]:
        for seed in range(4):
            for bad in range(4):
                for t, expected in enumerate(simulate(n,seed,bad)):
                    key = n,seed,bad,t
                    assert actual.pop(key)==expected, key
                    for p in range(n):
                        if p%3!=bad:
                            assert expected[p]==expected[n+p], (key,p)
                    boundaries += 1
                    states += len(expected)
    assert not actual
    print(f"64 original/reduced runs; {boundaries} boundaries; {states} Lean states matched independent port execution.")


if __name__ == "__main__":
    main()
