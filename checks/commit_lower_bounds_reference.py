"""Compare finite directed communication patterns with Lean's executable observations."""
from itertools import product
import json
from random import Random
import subprocess


def masks_for(n):
    edges = [1 << (p*n+q) for p in range(n) for q in range(n) if p != q]
    return [sum(edge for i, edge in enumerate(edges) if choice & (1 << i))
            for choice in range(1 << len(edges))]


def patterns():
    cases = set()
    for n in (1, 2, 3):
        masks = masks_for(n)
        for length in range({1: 5, 2: 5, 3: 3}[n]):
            cases.update((n, rounds) for rounds in product(masks, repeat=length))
    rng = Random(725)
    for n in range(1, 5):
        gather = sum(1 << (i*n) for i in range(1, n))
        broadcast = sum(1 << i for i in range(1, n))
        cases.update((n, r) for r in ((gather, broadcast), (broadcast, gather),
                                     (gather | broadcast,), (0, gather, 0, broadcast)))
        for _ in range(120):
            rounds = tuple(rng.randrange(1 << (n*n)) for _ in range(rng.randrange(1, 7)))
            cases.add((n, rounds))
    return sorted(cases)


def boundaries(n, rounds):
    # Walk backwards in time from each observer, taking at most one wire per round.
    records = []
    for t in range(len(rounds) + 1):
        edges = [[(p, q) for p in range(n) for q in range(n)
                  if p != q and mask & (1 << (p*n+q))] for mask in rounds[:t]]
        origins = []
        for observer in range(n):
            past = {observer}
            for step in reversed(edges):
                senders = {p for p, q in step if q in past}
                past.update(senders)
            origins.append(sum(1 << i for i in past))
        records.append([sum(map(len, edges)), origins])
    return records


def main():
    assert boundaries(3, [72, 6]) == [[0, [1, 2, 4]], [2, [7, 2, 4]], [4, [7, 7, 7]]]
    assert boundaries(3, [78])[-1] == [4, [7, 3, 5]]
    assert boundaries(3, [6, 72])[-1] == [4, [7, 3, 5]]
    assert boundaries(1, [1, 0])[-1] == [0, [1]]
    cases = patterns()
    payload = ''.join(json.dumps(case) + '\n' for case in cases)
    proc = subprocess.run(['lake', 'env', 'lean', '--run', 'checks/CommitLowerBoundsTrace.lean'],
                          input=payload, text=True, capture_output=True, check=True)
    actual = proc.stdout.splitlines()
    assert len(actual) == len(cases), (len(actual), len(cases))
    count = 0
    for (n, rounds), line in zip(cases, actual):
        expected = boundaries(n, rounds)
        assert json.loads(line) == expected, (n, rounds, line, expected)
        for packets, masks in expected:
            common = (1 << n) - 1
            for mask in masks:
                common &= mask
            m = common.bit_count()
            assert not m or packets >= n + m - 2
        count += len(expected)
    print(f'Commit lower bounds matched {len(cases)} temporal patterns and {count} boundaries.')


if __name__ == '__main__':
    main()
