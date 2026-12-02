"""Check augmented homology of finite full-information crash-round examples."""

from itertools import product
import json
from pathlib import Path
import subprocess

from crash_complex_reference import boundary_rank
from iterated_crash_overlap_reference import decode, faces

ROOT = Path(__file__).resolve().parents[1]
READER_PARENT = (1, 1, 1)
READER_SCHEDULES = ((0, 1), (1, 0), (1, 1))


def layers(image):
    """Give each complete named observation a distinct column index."""
    vertices = {vertex for face in image for vertex in face}
    order = {v: i for i, v in enumerate(sorted(vertices, key=repr))}
    cells = [set() for _ in range(max(map(len, image)) + 2)]
    for face in image:
        cells[len(face)].add(tuple(sorted(order[v] for v in face)))
    return cells


def homology(image):
    cells = layers(image)
    ranks = [boundary_rank(layer) for layer in cells]
    return [len(layer) - ranks[s] - ranks[s + 1] for s, layer in enumerate(cells[:-1])]


def reader_row(schedule, image):
    cells = layers(image)
    return [','.join(map(str, schedule)), str(len(cells[1])), str(len(cells[2])),
            str(homology(image)[1])]


def example_rows():
    return [reader_row(bs, faces(READER_PARENT, bs)) for bs in READER_SCHEDULES]


def lean_images(cases):
    # The previously proved enumerator exports all supported faces of one parent.
    inputs = ''.join(json.dumps([bs, [p]]) + '\n' for p, bs in cases)
    run = subprocess.run(['lake', 'env', 'lean', '--run', 'checks/IteratedCrashOverlapTrace.lean'],
                         cwd=ROOT, input=inputs, text=True, capture_output=True)
    if run.returncode:
        raise RuntimeError((run.stderr + run.stdout)[-2000:])
    for (p, bs), line in zip(cases, run.stdout.splitlines(), strict=True):
        raw, residual = json.loads(line)
        actual = decode(raw)
        assert actual == decode(residual), (p, bs)
        yield actual


def main():
    parents = [*product(range(3), repeat=2), (1,), (0,), READER_PARENT, (1, 0, 2), (2, 1, 2)]
    schedules = [(0,), (1,), (2,), *product(range(2), repeat=2), *product(range(2), repeat=3)]
    cases = list(product(parents, schedules))
    count = comparisons = covered = 0
    results = {}
    for (p, bs), actual in zip(cases, lean_images(cases), strict=True):
        assert actual == faces(p, bs), (p, bs)
        betti = homology(actual)
        assert all(value >= 0 for value in betti)
        count += len(actual)
        comparisons += len(betti)
        for s, value in enumerate(betti):
            if sum(bs) + s < sum(bool(v) for v in p) and all(b >= s for b in bs[1:]):
                assert value == 0, (p, bs, s, value)
                covered += 1
        results[p, bs] = betti
    assert results[READER_PARENT, (0, 1)][1] == 0
    assert results[READER_PARENT, (1, 0)][1] > 0  # Dropping the later-round premise.
    assert results[(1, 1), (1,)][1] > 0  # Equality in the population bound.
    assert results[(0,), (0,)][0] == 1  # Only the empty face is present.
    print(f'Iterated crash fillings matched {len(cases)} cases and {count} labeled faces. '
          f'Computed {comparisons} augmented homology dimensions, including {covered} in the proved range.')


if __name__ == '__main__':
    main()
