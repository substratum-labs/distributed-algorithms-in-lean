"""Check one-round crash complexes against directed sends and augmented binary boundaries."""

import itertools
import json
import subprocess


def subsets(items, size):
    return itertools.combinations(sorted(items), size)


def outcomes(n, present, budget):
    active = {q for q in range(n) if present & (1 << q)}
    result = set()
    for count in range(min(len(active), budget) + 1):
        for stopped in subsets(active, count):
            survivors = active.difference(stopped)
            links = list(itertools.product(stopped, sorted(survivors)))
            for delivery in itertools.product((False, True), repeat=len(links)):
                rows = [0] * n
                for q in survivors:
                    rows[q] = sum(1 << p for p in survivors)
                for (p, q), sent in zip(links, delivery):
                    if sent:
                        rows[q] |= 1 << p
                result.add(tuple(rows))
    return result


def complex_faces(runs, n):
    faces = [set() for _ in range(n + 1)]
    for rows in runs:
        vertices = [(q, view) for q, view in enumerate(rows) if view]
        for size in range(len(vertices) + 1):
            faces[size].update(subsets(vertices, size))
    return faces


def boundary(cell):
    return {cell[:i] + cell[i + 1:] for i in range(len(cell))}


def boundary_rank(cells):
    """Column reduction over F₂, with each nonzero column indexed by its last face."""
    basis = {}
    for cell in sorted(cells):
        column = boundary(cell)
        while column:
            pivot = max(column)
            if pivot not in basis:
                basis[pivot] = column
                break
            column ^= basis[pivot]
    return len(basis)


def square(rows, with_apex):
    # The crashing process 0 sends independently to the first two survivors.
    cycle = {((1, a), (2, b)) for a, b in itertools.product(rows, repeat=2)}
    if not with_apex:
        return cycle
    return {edge + ((3, rows[0]),) for edge in cycle}


def fixtures():
    # Each singleton-only receipt is isolated, even though the empty face is shared.
    pair = complex_faces(outcomes(2, 3, 1), 2)
    isolated = {((0, 1),), ((1, 2),)}
    assert isolated <= pair[1] and all(not (boundary(edge) & isolated) for edge in pair[2])
    assert len(pair[2]) == 1
    full = (15, 15, 15, 15)
    fault_free = outcomes(4, 15, 0)
    assert fault_free == {full}
    assert ((0, 15), (1, 15), (2, 15)) in complex_faces(fault_free, 4)[3]
    # Row 3 is absent from A and nonfull in B. Giving 3 a full inbox preserves row 0.
    allowed = outcomes(4, 15, 2)
    earlier = (15, 15, 15, 0)
    later = (15, 0, 0, 9)
    enlarged = (15, 0, 0, 15)
    assert {earlier, later, enlarged} <= allowed
    assert (15, 15, 0, 9) not in allowed
    faces = complex_faces(outcomes(4, 15, 1), 4)
    cycle, filling = square((14, 15), False), square((14, 15), True)
    assert cycle <= faces[2] and filling <= faces[3]
    edges = set()
    for triangle in filling:
        edges ^= boundary(triangle)
    assert edges == cycle
    # Removing just one triangle from this particular chain changes its boundary.
    edges ^= boundary(next(iter(filling)))
    assert edges != cycle

    small = complex_faces(outcomes(3, 7, 1), 3)
    critical = square((6, 7), False)
    assert critical <= small[2]
    ends = set()
    for edge in critical:
        ends ^= boundary(edge)
    assert not ends
    # At three processes there is only one physical triangle, the fault-free one.
    assert len(small[3]) == 1 and critical != boundary(next(iter(small[3])))
    return faces, small


def main():
    cases = [(n, mask, budget) for n in range(1, 5) for mask in range(1 << n)
             for budget in range(n + 1)]
    driver = subprocess.run(['lake', 'env', 'lean', '--run', 'checks/CrashComplexTrace.lean'],
                            input=''.join(json.dumps(case) + '\n' for case in cases),
                            capture_output=True, text=True, check=True)
    lines = driver.stdout.splitlines()
    assert len(lines) == len(cases), (len(lines), len(cases))
    total = checked = 0
    for case, line in zip(cases, lines):
        n, present, budget = case
        rows = json.loads(line)
        observed = {tuple(row) for row in rows}
        expected = outcomes(*case)
        assert len(rows) == len(observed) and observed == expected, case
        faces = complex_faces(observed, n)
        guarantee = present.bit_count() - budget
        if guarantee > 0:
            assert faces[1], case
        for size in range(1, guarantee):
            assert len(faces[size]) == boundary_rank(faces[size]) + boundary_rank(faces[size+1]), (case, size)
            checked += 1
        total += len(rows)
    faces, small = fixtures()
    print(f'Crash filling comparison matched {total} full outcomes for {len(cases)} predecessors/budgets '
          f'and {checked} exact augmented chain ranks.')
    print('One crash with 3 then 4 processes: vertices, edges, triangles, tetrahedra =',
          [list(map(len, small[1:])) + [0], list(map(len, faces[1:]))])


if __name__ == '__main__':
    main()
