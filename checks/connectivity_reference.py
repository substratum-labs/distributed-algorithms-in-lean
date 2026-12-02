"""Independent doubled-graph and ordinary-run evaluator, including hostile nonedges."""
import subprocess

FAMILIES = ["ABCD", "AABBCD", "ABBCCDD", "AABB", "AABBD", "ABBC"]
VIEWS = ["zero", "one", "seam"]


def edge(roles, seed, p, q):
    return {roles[p], roles[q]} != {"A", "B"} and (
        seed == 0 or (p+q+seed)%4 != 0)


def send(seed, p, q, t, old):
    return None if (p+2*q+t+seed)%4 == 0 else 100*p+10*q+3*t+old


def advance(p, t, old, incoming):
    return (3*old+11*p+7*t+sum(
        (q+1)*(v if v is not None else q+1)
        for q,v in enumerate(incoming)))%997


def copy_for(view, role):
    return view == "one" or (view == "seam" and role == "A")


def good(view, role):
    return role != ("C" if view == "seam" else "D")


def selected_copy(roles, c, p, q):
    return c ^ ({roles[p], roles[q]} == {"A", "D"})


def simulate(roles, seed):
    n = len(roles)
    reference = [[10*p+(7 if c else 2) for p in range(n)] for c in (False, True)]
    ordinary = [[10*p+(7 if copy_for(v,roles[p]) else 2) for p in range(n)] for v in VIEWS]
    poisoned = [s[:] for s in ordinary]
    rows = []
    for t in range(4):
        rows.append([v for block in reference+ordinary+poisoned for v in block])
        next_reference = []
        for c in (False, True):
            state = []
            for q in range(n):
                incoming = [send(seed,p,q,t,reference[selected_copy(roles,c,p,q)][p])
                            if p==q or edge(roles,seed,p,q) else None for p in range(n)]
                state.append(advance(q,t,reference[c][q],incoming))
            next_reference.append(state)

        def next_normal(view, old, inject_noise):
            result = []
            for q in range(n):
                incoming = []
                for p in range(n):
                    if p==q or good(view,roles[p]):
                        raw = send(seed,p,q,t,old[p])
                    elif inject_noise and not edge(roles,seed,p,q):
                        raw = 99999+100*t+10*p+q
                    else:
                        c = selected_copy(roles,copy_for(view,roles[q]),p,q)
                        raw = send(seed,p,q,t,reference[c][p])
                    incoming.append(raw if p==q or edge(roles,seed,p,q) else None)
                result.append(advance(q,t,old[q],incoming))
            return result

        ordinary_next = [next_normal(v,s,False) for v,s in zip(VIEWS,ordinary)]
        poisoned_next = [next_normal(v,s,True) for v,s in zip(VIEWS,poisoned)]
        reference, ordinary, poisoned = next_reference, ordinary_next, poisoned_next
    return rows


def main():
    output = subprocess.check_output(
        ["lake","env","lean","--run","checks/ByzantineConnectivityDifferential.lean"],text=True)
    actual = {}
    for line in output.splitlines():
        row = [int(v) for v in line.split(",")]
        key = tuple(row[:4])
        assert key not in actual, key
        actual[key] = row[4:]
    boundaries = states = 0
    for index,roles in enumerate(FAMILIES):
        n = len(roles)
        for seed in range(8):
            for t, expected in enumerate(simulate(roles,seed)):
                key = index,n,seed,t
                assert actual.pop(key)==expected, key
                reference = [expected[:n],expected[n:2*n]]
                for j,view in enumerate(VIEWS):
                    normal = expected[(2+j)*n:(3+j)*n]
                    hostile = expected[(5+j)*n:(6+j)*n]
                    assert normal==hostile, key
                    for p in range(n):
                        if good(view,roles[p]):
                            assert normal[p]==reference[copy_for(view,roles[p])][p], (key,view,p)
                boundaries += 1
                states += len(expected)
    assert not actual
    print(f"48 graph/label scenarios; {boundaries} boundaries; {states} Lean states matched independent normal, doubled and hostile-nonedge executions.")


if __name__ == "__main__":
    main()
