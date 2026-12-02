"""Compare timed crash executions with whole paths and check augmented incidences."""
from collections import Counter, defaultdict, deque
from itertools import combinations, product
import json
from pathlib import Path
import subprocess

from iterated_crash_fillings_reference import lean_images
from iterated_crash_overlap_reference import freeze, subsets

ROOT = Path(__file__).resolve().parents[1]


def lean_trace(cases):
    run = subprocess.run(
        ['lake', 'env', 'lean', '--run', 'checks/SetAgreementLowerBoundTrace.lean'],
        cwd=ROOT, input=''.join(json.dumps(case) + '\n' for case in cases),
        text=True, capture_output=True)
    if run.returncode:
        raise RuntimeError((run.stdout + run.stderr)[-2200:])
    assert len(run.stdout.splitlines()) == len(cases)
    return [json.loads(line) for line in run.stdout.splitlines()]


def timed_runs(inputs, budgets):
    """Choose one absolute stop time per name before choosing its last sends."""
    for stops in product((None, *range(len(budgets))), repeat=len(inputs)):
        if any(stops.count(t) > b for t, b in enumerate(budgets)):
            continue
        masks = []
        for t in range(len(budgets)):
            ports = [(u, q) for u, stop in enumerate(stops) if stop == t
                     for q, end in enumerate(stops) if end is None or t < end]
            masks.append([sum(1 << (u*len(inputs) + q) for u, q in sent)
                          for sent in subsets(ports)])
        for fragments in product(*masks):
            yield inputs, stops, fragments


def replay(inputs, stops, fragments):
    state = tuple(inputs)
    for t, wires in enumerate(fragments):
        receivers = {q for q, s in enumerate(stops) if s is None or s > t}
        state = tuple(
            (state[q], tuple(value if u in receivers or
                             (stops[u] == t and wires & (1 << (u*len(inputs) + q)))
                             else None for u, value in enumerate(state)))
            if q in receivers else None for q in range(len(state)))
    return state


def support(rows):
    return {frozenset(face) for face in subsets(
        (q, h) for q, h in enumerate(rows) if h is not None)}


def boundary(chain):
    return Counter(tuple(v for v in cell if v != u) for cell in chain for u in cell)


def odd(counts):
    return {d for d, n in counts.items() if n % 2}


def path_chain(images):
    """An actual chain joining unanimous endpoints across a two-label palette."""
    graph = defaultdict(set)
    for image in images.values():
        for face in image:
            if len(face) == 2:
                a, b = face
                graph[a].add(b)
                graph[b].add(a)
    def vertex(inputs):
        clean = replay(inputs, (None,) * len(inputs), (0,))
        return 0, clean[0]

    start, end = vertex((1, 1, 1)), vertex((2, 2, 2))
    parents, queue = {start: None}, deque([start])
    while end not in parents:
        v = queue.popleft()
        for w in sorted(graph[v], key=repr):
            if w not in parents:
                parents[w] = v
                queue.append(w)
    current, path = end, [end]
    while current != start:
        current = parents[current]
        path.append(current)
    assert len(path) >= 3
    # Adjacent pairs must have a common execution. A pair of different
    # histories at the same observer can never occur in one endpoint.
    assert frozenset((start, end)) not in set.union(*map(set, images.values()))
    return [(i, i+1) for i in range(len(path)-1)]


READER_MASKS = (0, 1 << 6, (1 << 6) | (1 << 7))


def reader_run(mask):
    return (1, 2, 1), (None, None, 0), (mask, 0)


def reader_row(mask, state):
    a, b, gone = state
    assert gone is None and b[1][2] is None and b[1][0] == a[0]
    return [str(mask.bit_count()), str(int(a[0][1][2] is not None)),
            str(int(b[0][1][2] is not None)), str(int(b[1][0][1][2] is not None))]


def example_rows():
    return [reader_row(mask, replay(*reader_run(mask))) for mask in READER_MASKS]


def main():
    parents = list(product((1, 2), repeat=3))
    schedules = [(0,), (1,), (2,), (1, 0), (0, 1), (1, 1), (0, 1, 0)]
    cases = list(product(parents, schedules))
    runs = [(case, run) for case in cases for run in timed_runs(*case)]
    observed = lean_trace([run for _, run in runs])
    from_time = defaultdict(set)
    for ((case, run), output) in zip(runs, observed, strict=True):
        actual = freeze(output)
        assert actual == replay(*run), run
        from_time[case].update(support(actual))
    for case, from_paths in zip(cases, lean_images(cases), strict=True):
        assert from_paths == from_time[case], case

    exported = lean_trace([reader_run(m) for m in READER_MASKS])
    assert [reader_row(m, freeze(state)) for m, state in zip(READER_MASKS, exported, strict=True)] == example_rows()

    # A last sender reaches q=0 but misses q=1. At the next round q=1
    # sees that asymmetry through q=0's old inbox; the sender stays silent.
    example = ((1, 2, 1), (None, None, 0), (1 << 6, 0))
    a, b, gone = replay(*example)
    assert gone is None and a[0][1][2] == 1 and b[0][1][2] is None
    assert a[1][2] is None and b[1][0] == a[0]

    # After its first-round partial send, all later bits for the dead name
    # may be enabled. Compare both later boundaries to runs with clear bits.
    silence_runs = []
    for depth in (2, 3):
        clear = (example[0], example[1], (1 << 6,) + (0,) * (depth - 1))
        stale = (clear[0], clear[1], (1 << 6,) + (7 << 6,) * (depth - 1))
        silence_runs.extend((clear, stale))
    silent_rows = lean_trace(silence_runs)
    for i in (0, 2):
        stale = silence_runs[i+1]
        left, right = map(freeze, silent_rows[i:i+2])
        assert left == right == replay(*stale)
        assert left[2] is None and all(left[p][1][2] is None for p in (0, 1))

    chain = path_chain({p: from_time[p, (1,)] for p in parents})
    chains = [tuple(k) for size in range(1, 5)
              for k in subsets(combinations(range(4), size))]
    chains.extend((chain, chain[1:]))
    raw = lean_trace([[c] for c in chains])
    for c, value in zip(chains, raw, strict=True):
        counts = {tuple(d): m for d, m in value}
        assert counts == boundary(c)
        # Every ridge of a cell occurs twice in its iterated boundary.
        assert not odd(boundary(odd(counts)))
    # Two triangles glued along 23. On the boundary side a backtracking
    # pair records edge 01 twice. The two presentations have the same parity
    # but need different doubled correction terms for exact incidence.
    subdivision = [(0, 2, 3), (1, 2, 3)]
    facets, = lean_trace([[subdivision]])
    left = Counter({tuple(d): m for d, m in facets})
    right = Counter([(0, 2), (0, 3), (1, 2), (1, 3), (0, 1), (0, 1)])
    correction_left, correction_right = Counter({(0, 1): 1}), Counter({(2, 3): 1})
    assert left + correction_left + correction_left == right + correction_right + correction_right
    assert odd(left) == odd(right)
    broken = left.copy()
    broken[(2, 3)] -= 1
    assert odd(broken) != odd(right)
    ends = {(0,), (len(chain),)}
    assert odd(boundary(chain)) == ends and odd(boundary(chain[1:])) != ends
    print(f'Set agreement lower bound matched {len(runs)} timed executions and '
          f'{len(cases)} path carriers; checked {len(chains)} chain boundaries. '
          f'A chain of {len(chain)} jointly realizable edges joins the two unanimous observations.')


if __name__ == '__main__':
    main()
