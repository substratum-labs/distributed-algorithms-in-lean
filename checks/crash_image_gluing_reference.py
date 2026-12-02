"""Compare overlapping crash images with independent directed delivery schedules."""

import itertools
import json
import subprocess
from functools import lru_cache

from crash_complex_reference import boundary, boundary_rank, outcomes


@lru_cache(maxsize=None)
def faces(parent, budget):
    n = len(parent)
    active = sum(1 << i for i, value in enumerate(parent) if value)
    image = set()
    for run in outcomes(n, active, budget):
        vertices = []
        for receiver, inbox in enumerate(run):
            if inbox:
                word = sum(value * 3**p for p, value in enumerate(parent) if inbox & (1 << p))
                vertices.append(receiver * 3**n + word)
        for size in range(len(vertices) + 1):
            image.update(itertools.combinations(vertices, size))
    return frozenset(image)


def intersection(parents):
    return tuple(values[0] if len(set(values)) == 1 else 0 for values in zip(*parents))


def population(parent):
    return sum(bool(v) for v in parent)


def codimension(parents):
    return max(map(population, parents)) - population(intersection(parents))


def case_table():
    # All binary labeled full parents on two receivers, plus smaller/empty parents.
    small = tuple(itertools.product(range(3), repeat=2))
    cases = [(budget, family) for size in (1, 2, 3)
             for family in itertools.combinations(small, size) for budget in (0, 1, 2)]
    for n in (1, 3, 4):
        full = (1,) * n
        variants = [full, full[:-1] + (2,), full[:-1] + (0,), (2,) + full[1:], (0,) * n]
        for size in range(1, 5):
            for family in itertools.combinations(variants, size):
                for budget in range(min(2, n) + 1):
                    cases.append((budget, family))
        cases.append((1, (full, full)))
    return cases


def decode(raw):
    result = set()
    for row in raw:
        face = tuple(sorted(row))
        assert len(set(row)) == len(row) and face not in result, row
        result.add(face)
    return result


def verify_rank(union, size):
    cells = {cell for cell in union if len(cell) == size}
    upper = {cell for cell in union if len(cell) == size + 1}
    assert len(cells) == boundary_rank(cells) + boundary_rank(upper)


def fixtures():
    a, b = (1, 1, 1), (1, 1, 2)
    # Receiver 0 hears only 0 and 1. In both runs sender 2 reaches receiver 1.
    # Those outcomes disagree at receiver 1, so one whole output cannot equal both.
    def vertex(q, inbox):
        return q * 27 + sum(v * 3**j for j, v in enumerate(inbox))
    shared = vertex(0, (1, 1, 0))
    left = vertex(1, a)
    right = vertex(1, b)
    edge_a, edge_b = (shared, left), (shared, right)
    fa, fb = faces(a, 1), faces(b, 1)
    assert edge_a in fa - fb and edge_b in fb - fa
    assert (shared, vertex(1, (1, 1, 0))) in fa & fb
    assert boundary(edge_a) ^ boundary(edge_b) == {(left,), (right,)}
    assert (left,) not in fb and (right,) not in fa and (left, right) not in fa | fb
    assert boundary(edge_a) != {(left,), (right,)}
    assert faces(a, 0) & faces(b, 0) == {()}
    assert faces(intersection((a, b)), 0) != {()}
    # The three edges cover a triangle outline. Each pair meets at a vertex.
    # The three pieces have no common vertex and the cycle has no triangle to fill it.
    edges = {(0, 1), (1, 2), (0, 2)}
    assert boundary_rank(edges) == 2 and len(edges) == 3
    table = []
    for budget in (0, 1):
        common = faces(a, budget) & faces(b, budget)
        union = faces(a, budget) | faces(b, budget)
        table.append([budget, sum(len(x)==1 for x in common), sum(len(x)==2 for x in common),
                      sum(len(x)==1 for x in union), sum(len(x)==2 for x in union)])
    return table


def main():
    cases = case_table()
    process = subprocess.run(['lake', 'env', 'lean', '--run', 'checks/CrashImageGluingTrace.lean'],
                             input=''.join(json.dumps(case) + '\n' for case in cases),
                             text=True, capture_output=True, check=True)
    lines = process.stdout.splitlines()
    assert len(lines) == len(cases), (len(lines), len(cases))
    ranks = overcharged = comparisons = sensitive = 0
    mixed_ranks = set()
    for (budget, family), line in zip(cases, lines):
        raw = json.loads(line)
        assert len(raw) == 3
        observed = [decode(collection) for collection in raw]
        images = [faces(parent, budget) for parent in family]
        common = frozenset.intersection(*images)
        union = frozenset.union(*images)
        c = codimension(family)
        reduced = faces(intersection(family), max(0, budget - c))
        assert observed == [common, union, reduced], (budget, family)
        comparisons += sum(map(len, observed))
        if c <= budget:
            assert common == reduced
            sensitive += common != faces(intersection(family), budget)
        else:
            assert common == {()}
            overcharged += 1
        for size in range(1, min(map(population, family)) - budget):
            if all(codimension(group) <= budget for j in range(1, min(size+1, len(family))+1)
                   for group in itertools.combinations(family, j)):
                verify_rank(observed[1], size)
                ranks += 1
                if len(set(family)) > 1:
                    mixed_ranks.add(size)
    assert mixed_ranks >= {1, 2} and sensitive > 0 and overcharged > 0
    print(f'Crash image gluing matched {len(cases)} family/budget cases, {comparisons} faces, '
          f'{overcharged} over-budget intersections and {ranks} augmented rank checks. '
          f'Omitting the codimension charge changed {sensitive} affordable intersections.')
    print('Budget, common vertices/edges, union vertices/edges:', fixtures())


if __name__ == '__main__':
    main()
