"""Independent finite-graph reachability and cut-representation comparison."""
import subprocess


def connected(adjacency, deleted, source):
    if source in deleted:
        return set()
    seen, pending = {source}, [source]
    while pending:
        p = pending.pop()
        for q in adjacency[p]:
            if q not in seen and q not in deleted:
                seen.add(q)
                pending.append(q)
    return seen


def main():
    result = subprocess.run(["lake", "env", "lean", "--run", "checks/VertexConnectivityDifferential.lean"],
                            check=True, capture_output=True, text=True)
    cases = slots = 0
    for line in result.stdout.splitlines():
        row = list(map(int, line.split(",")))
        n, mask, diagonal, deleted_mask = row[:4]
        deleted = {p for p in range(n) if deleted_mask & (1 << p)}
        adjacency = [set() for _ in range(n)]
        index = 0
        for high in range(n):
            for low in range(high):
                if mask & (1 << index):
                    adjacency[low].add(high)
                    adjacency[high].add(low)
                index += 1
        expected = [n, mask, diagonal, deleted_mask, len(deleted), len(deleted)]
        expected += [int(p in deleted) for p in range(n)]
        expected += [int(q in adjacency[p]) for p in range(n) for q in range(n)]
        expected += [int(q in connected(adjacency, deleted, p)) for p in range(n) for q in range(n)]
        assert row == expected, (row[:4], row, expected)
        cases += 1
        slots += n*n
    assert cases == 2518, cases
    print(f"{cases} graph/cut/diagonal cases; {slots} adjacency and {slots} reachable entries match independent BFS.")


if __name__ == "__main__":
    main()
