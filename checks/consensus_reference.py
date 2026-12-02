"""Independent finite interpreter for the whole-packet EIG protocol.

Trees are ordinary dictionaries and wire packets are finite key/value lists.
The reference executes sends, validates whole packets, then updates a fresh
tree level simultaneously. Decisions recursively count names, including equal
values as separate votes. It never imports or calls the Lean implementation.
"""
import argparse
from collections import Counter
from itertools import permutations
from pathlib import Path
import subprocess


def paths(n, depth):
    return list(permutations(range(n), depth))


def labels(n):
    return [p for h in range(n + 1) for p in paths(n, h)] + [(0, 0), (0,) * (n + 1)]


def bundle(n, t, sender, tree):
    return [(p, tree.get(p)) for p in paths(n, t) if sender not in p]


def hostile(n, t, sender, receiver, seed, mode):
    entries = [(p, None if (sum(p) + t + sender + receiver + seed) % 3 == 0
                else (sum(p) + t + 2 * sender + receiver + seed) % 2 == 1)
               for p in paths(n, t) if sender not in p]
    if mode == 0:
        return None
    if mode == 1:
        return []
    if mode == 2:
        return entries
    if mode == 3:
        return list(reversed(entries))
    if mode == 4:
        return entries + entries[:1]
    if mode == 5:
        return entries[1:]
    if mode == 6:
        return entries + [((sender, sender), True)]
    assert mode == 7
    return [(p, None) for p, _ in entries]


def parsed(n, t, sender, packet):
    expected = [p for p in paths(n, t) if sender not in p]
    if packet is None or Counter(p for p, _ in packet) != Counter(expected):
        return {}
    return dict(packet)


def resolve(n, tree, default, depth, prefix=()):
    if depth == 0:
        value = tree.get(prefix)
        return default if value is None else value
    votes = [resolve(n, tree, default, depth - 1, prefix + (p,))
             for p in range(n) if p not in prefix]
    counts = Counter(votes)
    return next((v for v in votes if 2 * counts[v] > len(votes)), default)


def advance(n, t, trees, inboxes):
    updated = [tree.copy() for tree in trees]
    for q in range(n):
        decoded = [parsed(n, t, p, inboxes[q][p]) for p in range(n)]
        for label in paths(n, t + 1):
            p, parent = label[-1], label[:-1]
            updated[q][label] = (trees[q] if p == q else decoded[p]).get(parent)
    return updated


def encode(value):
    return -1 if value is None else int(value)


def complete_trace(n, f, bad, seed, mode, default):
    trees = [{(): bool((seed >> p) & 1)} for p in range(n)]
    good = [p for p in range(n) if p != bad]
    decision = None
    for t in range(n + 1):
        observations = [None if t < f + 1 else resolve(n, tree, default, f + 1)
                        for tree in trees]
        if t >= f + 1:
            values = [observations[q] for q in good]
            assert len(set(values)) == 1
            if decision is None:
                decision = values[0]
            assert values[0] == decision
            inputs = {bool((seed >> p) & 1) for p in good}
            if len(inputs) == 1:
                assert values[0] in inputs
        for q in range(n):
            yield [n, f, bad, seed, mode, int(default), t, q,
                   encode(observations[q]), *[encode(trees[q].get(l)) for l in labels(n)]]
        inboxes = [[hostile(n, t, p, q, seed, mode) if p == bad
                    else bundle(n, t, p, trees[p]) for p in range(n)] for q in range(n)]
        trees = advance(n, t, trees, inboxes)


def scenarios():
    for n in (2, 3, 4):
        f = int(n == 4)
        for bad in ([-1, 0, 1, 2, 3] if n == 4 else [-1]):
            for seed in range(2 ** n):
                for mode in (range(8) if n == 4 else [2]):
                    for default in (False, True):
                        yield n, f, bad, seed, mode, default


def expected_rows():
    rows = [row for case in scenarios() for row in complete_trace(*case)]
    assert len(list(scenarios())) == 1304
    assert len(rows) == 25840
    assert sum(len(r) - 9 for r in rows) == 1718992
    return rows


def physical_scenarios():
    for n in (2, 3, 4):
        for bad in ([-1, 0, 1, 2, 3] if n == 4 else [-1]):
            for seed in range(2 ** n):
                for default in (False, True):
                    yield n, int(n == 4), bad, seed, default


def physical_trace(n, f, bad, seed, default):
    routes = {}
    for s, d in permutations(range(n), 2):
        if n == 4:
            routes[s, d] = [[s, d]] + [[s, p, d] for p in range(n) if p not in (s, d)]
        else:
            inc = 1 if s < d else -1
            routes[s, d] = [list(range(s, d + inc, inc))]
    trees = [{(): bool((seed >> p) & 1)} for p in range(n)]
    good = [p for p in range(n) if p != bad]
    previous = None
    for epoch in range(4):
        # Three complete windows, including one after the EIG deadline.
        values = [None if epoch < f + 1 else resolve(n, tree, default, f + 1)
                  for tree in trees]
        if epoch >= f + 1:
            assert len({values[q] for q in good}) == 1
            if previous is not None:
                assert previous == values[good[0]]
            previous = values[good[0]]
            inputs = {bool((seed >> p) & 1) for p in good}
            if len(inputs) == 1:
                assert previous in inputs
        for q in range(n):
            yield [n, f, bad, seed, int(default), epoch * (n - 1), q,
                   encode(values[q]), *[encode(trees[q].get(l)) for l in labels(n)]]
        if epoch == 3:
            break
        sources = [[bundle(n, epoch, s, trees[s]) for d in range(n)] for s in range(n)]
        caches = {(s, s, d, i): sources[s][d] for (s, d), ps in routes.items()
                  for i in range(len(ps))}
        for hop in range(1, n):
            rho = epoch * (n - 1) + hop - 1
            arrivals = {}
            for (s, d), ps in routes.items():
                for i, path in enumerate(ps):
                    if hop >= len(path):
                        continue
                    p, q = path[hop - 1:hop + 1]
                    value = caches.get((p, s, d, i))
                    if p == bad:
                        mode = (seed + rho + p + 2 * q + s + d + i) % 8
                        value = hostile(n, epoch, s, d, seed + rho + q + i, mode)
                    arrivals[q, s, d, i] = value
            caches.update(arrivals)
            if hop < n - 1:
                for q in range(n):
                    yield [n, f, bad, seed, int(default), rho + 1, q, -1,
                           *[encode(trees[q].get(l)) for l in labels(n)]]
        inboxes = [[None] * n for _ in range(n)]
        for q in range(n):
            for p in range(n):
                if p == q:
                    value = sources[q][q]
                else:
                    vals = [caches.get((q, p, q, i)) for i in range(len(routes[p, q]))]
                    value = next((v for v in vals if 2 * vals.count(v) > len(vals)), None)
                if p in good and q in good:
                    assert value == sources[p][q]
                inboxes[q][p] = value
        trees = advance(n, epoch, trees, inboxes)


def expected_physical_rows():
    rows = [row for case in physical_scenarios() for row in physical_trace(*case)]
    assert len(list(physical_scenarios())) == 184
    assert len(rows) == 6800
    assert sum(len(r) - 8 for r in rows) == 435296
    return rows


def compare(output, physical=False):
    expected = expected_physical_rows() if physical else expected_rows()
    actual = [[int(x) for x in line.split(',')] for line in output.splitlines()]
    assert len(actual) == len(expected), ('row count', len(actual), len(expected))
    for index, (got, want) in enumerate(zip(actual, expected), 1):
        assert got == want, ('row', index, 'case', want[:8], 'got', got, 'expected', want)
    slots = sum(len(row) - (8 if physical else 9) for row in expected)
    cases = physical_scenarios() if physical else scenarios()
    kind = 'physical EIG' if physical else 'complete-network EIG'
    print(f'{len(list(cases))} {kind} scenarios; {len(expected)} observer boundaries; '
          f'{slots} tree slots and {len(expected)} observations matched.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--self-check', action='store_true')
    parser.add_argument('--lean-output', type=Path)
    parser.add_argument('--physical', action='store_true')
    args = parser.parse_args()
    if args.self_check:
        if args.physical:
            rows = expected_physical_rows()
            print(f'Physical reference self-check: {len(list(physical_scenarios()))} scenarios, '
                  f'{len(rows)} observer boundaries, {sum(len(r)-8 for r in rows)} slots.')
            return
        rows = expected_rows()
        print(f'Reference self-check: {len(list(scenarios()))} scenarios, {len(rows)} rows, '
              f'{sum(len(r)-9 for r in rows)} slots; consensus and stability hold.')
        return
    if args.lean_output:
        output = args.lean_output.read_text()
    else:
        root = Path(__file__).resolve().parents[1]
        command = ['lake', 'env', 'lean', '--run', 'checks/NetworkConsensusDifferential.lean']
        if args.physical:
            command.append('physical')
        result = subprocess.run(command,
                                cwd=root, capture_output=True, text=True, timeout=180, check=True)
        assert not result.stderr.strip(), result.stderr
        output = result.stdout
    compare(output, args.physical)


if __name__ == '__main__':
    main()
