"""Compare named, nested observations against explicit directed last sends."""

from functools import lru_cache
from itertools import combinations, product
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]


def subsets(items):
    items = tuple(items)
    for size in range(len(items) + 1):
        yield from combinations(items, size)


def successors(state, budget):
    active = tuple(i for i, history in enumerate(state) if history is not None)
    for crashed in subsets(active):
        if len(crashed) > budget:
            continue
        live = tuple(i for i in active if i not in crashed)
        ports = tuple(product(crashed, live))
        for sent in subsets(ports):
            def observation(receiver):
                return (state[receiver], tuple(
                    value if sender in live or (sender, receiver) in sent else None
                    for sender, value in enumerate(state)
                ))
            yield tuple(observation(i) if i in live else None for i in range(len(state)))


@lru_cache(maxsize=None)
def faces(parent, budgets):
    states = {tuple(value or None for value in parent)}
    for budget in budgets:
        states = {result for state in states for result in successors(state, budget)}
    return frozenset(
        frozenset(face)
        for state in states
        for face in subsets((i, value) for i, value in enumerate(state) if value is not None)
    )


def intersection(parents):
    return tuple(col[0] if len(set(col)) == 1 else 0 for col in zip(*parents, strict=True))


def replacements(parents):
    shared = intersection(parents)
    largest = max(sum(bool(v) for v in parent) for parent in parents)
    for candidate in product(range(3), repeat=len(shared)):
        if (sum(bool(v) for v in candidate) <= largest
                and all(not v or v == new for v, new in zip(shared, candidate, strict=True))):
            yield candidate


def expected(parents, budgets):
    shared = intersection(parents)
    cost = max(sum(bool(v) for v in p) for p in parents) - sum(bool(v) for v in shared)
    common = frozenset.intersection(*(faces(p, budgets) for p in parents))
    residual = faces(shared, (max(0, budgets[0] - cost), *budgets[1:]))
    if cost <= budgets[0]:
        assert common == residual
    else:
        assert common == {frozenset()}
    return common, residual, cost


def freeze(value):
    return tuple(map(freeze, value)) if isinstance(value, list) else value


def decode(collection):
    result = set()
    for rows in collection:
        frozen = frozenset(map(freeze, rows))
        assert len(frozen) == len(rows) == len({r[0] for r in rows})
        assert frozen not in result
        result.add(frozen)
    return result


def example_rows():
    parents = ((1, 1, 1), (1, 1, 2))
    rows = []
    for budgets in [(0, 1), (1, 0), (1, 1), (1, 1, 1)]:
        common, _, _ = expected(parents, budgets)
        rows.append([','.join(map(str, budgets)), str(sum(len(x) == 1 for x in common)),
                     str(sum(len(x) == 2 for x in common))])
    return rows


def cases():
    parents = list(product(range(3), repeat=2))
    families = [(p,) for p in parents] + list(combinations(parents, 2))
    families += [((1, 0), (0, 2), (1, 2)), ((2, 1), (2, 0), (2, 2))]
    for family in families:
        for schedule in [(0,), (1,), (0, 1), (1, 0), (1, 1), (0, 1, 1), (1, 1, 1)]:
            yield schedule, family
    for family in [((1, 1, 1), (1, 1, 2)), ((1, 2, 1), (1, 0, 1), (1, 2, 0)),
                   ((1, 0, 0), (1, 2, 1)), ((0, 0, 0), (1, 1, 1))]:
        for schedule in [(0, 1), (1, 0), (1, 1), (1, 1, 1), (2, 0, 0)]:
            yield schedule, family


def main():
    corpus = list(cases())
    queries = list(dict.fromkeys(corpus + [
        (budgets, (candidate,)) for budgets, parents in corpus for candidate in replacements(parents)
    ]))
    inputs = ''.join(json.dumps(case) + '\n' for case in queries)
    proc = subprocess.run(['lake', 'env', 'lean', '--run', 'checks/IteratedCrashOverlapTrace.lean'],
                          input=inputs, cwd=ROOT, text=True, capture_output=True, check=False)
    if proc.returncode:
        raise RuntimeError((proc.stdout + proc.stderr)[-2400:])
    lines = proc.stdout.splitlines()
    results = {}
    for (budgets, parents), line in zip(queries, lines, strict=True):
        observed, remaining = map(decode, json.loads(line))
        common, residual, cost = expected(parents, budgets)
        assert (observed, remaining) == (common, residual), (budgets, parents)
        results[budgets, parents] = (observed, remaining, cost)
    total = over = charged = transports = 0
    for budgets, parents in corpus:
        common, residual, cost = results[budgets, parents]
        for candidate in replacements(parents):
            assert common <= results[budgets, (candidate,)][0]
            transports += 1
        total += len(common) + len(residual)
        over += cost > budgets[0]
        charged += cost > 0 and residual != faces(intersection(parents), budgets)
    assert over and charged and transports
    # One extra process in the replacement would send its label in the first clean round.
    assert not results[(0, 1), ((1, 0),)][0] <= results[(0, 1), ((1, 2),)][0]
    assert example_rows()[0][1:] == ['0', '0'] and int(example_rows()[1][1]) > 0
    print(f'Iterated crash overlap matched {len(corpus)} cases and {total} observed faces, '
          f'including {over} over-budget cases and {transports} replacement checks. Removing the initial charge changed {charged} residual images.')


if __name__ == '__main__':
    main()
