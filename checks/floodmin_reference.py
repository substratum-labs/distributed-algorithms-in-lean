"""Compare FloodMin against sets of input origins carried over each surviving path."""
from itertools import product
import json
from random import Random
import subprocess


READER = [[0, 1, 4, 5, 6], [0, 0, None, None, None], [260, 0], 2, 2]


def reference(case):
    inputs, stops, fragments, f, k = case
    n = len(inputs)
    horizon = f // k + 1
    assert len(fragments) == horizon
    assert sum(stop is not None for stop in stops) <= f
    origins = [{p} for p in range(n)]
    packets = 0
    rows = []
    for t in range(horizon + 1):
        live = {p for p in range(n) if stops[p] is None or stops[p] >= t}
        values = [min(inputs[q] for q in known) for known in origins]
        decisions = [values[p] if t == horizon and p in live else None for p in range(n)]
        rows.append([values, sum(1 << p for p in live), packets, decisions])
        if t == horizon:
            assert len(set(decisions) - {None}) <= k
            break

        following = [known.copy() for known in origins]
        for sender in live:
            for receiver in range(n):
                if sender == receiver:
                    continue
                if stops[sender] == t and not fragments[t] & (1 << (sender*n + receiver)):
                    continue
                packets += 1
                if receiver in live and stops[receiver] != t:
                    following[receiver].update(origins[sender])
        origins = following
    return rows


def cases():
    yield READER
    yield [[0, 3, 4], [0, None, None], [2], 1, 2]
    yield [[4], [None], [1], 0, 1]
    yield [[1, 1], [0, 0], [15, 0, 0], 2, 1]
    # Exhaust every crash-round recipient subset and binary input for three nodes
    # with one faulty process, including crashes after the decision.
    for inputs in product((0, 1), repeat=3):
        for faulty, time, mask, k in product(range(3), (0, 1, 2), range(8), (1, 2)):
            stops = [None] * 3
            stops[faulty] = time
            yield [inputs, stops, [mask << (faulty*3)] * (1 // k + 1), 1, k]
    rng = Random(701)
    for _ in range(320):
        n = rng.randrange(1, 7)
        k = rng.randrange(1, n + 1)
        f = rng.randrange(n + 1)
        horizon = f // k + 1
        stops = [None] * n
        for p in rng.sample(range(n), rng.randrange(f + 1)):
            stops[p] = rng.randrange(horizon + 2)
        yield [[rng.randrange(8) for _ in stops], stops,
               [rng.getrandbits(n*n) for _ in range(horizon)], f, k]


def main():
    assert reference(READER) == [
        [[0, 1, 4, 5, 6], 31, 0, [None]*5],
        [[0, 1, 0, 1, 4], 28, 14, [None]*5],
        [[0, 1, 0, 0, 0], 28, 26, [None, None, 0, 0, 0]],
    ]
    fixtures = list(cases())
    assert reference(fixtures[1])[-1] == [[0, 0, 3], 6, 5, [None, 0, 3]]
    result = subprocess.run(
        ["lake", "env", "lean", "--run", "checks/FloodMinTrace.lean"],
        input="".join(json.dumps(case) + "\n" for case in fixtures),
        capture_output=True, text=True, check=True,
    )
    lines = result.stdout.splitlines()
    assert len(lines) == len(fixtures), (len(lines), len(fixtures))
    count = 0
    packets = 0
    for case, line in zip(fixtures, lines):
        expected = reference(case)
        actual = json.loads(line)
        assert actual == expected, (case, expected, actual)
        count += len(expected)
        packets += expected[-1][2]
    print(f"FloodMin matched {len(fixtures)} executions, {count} boundaries and {packets} directed sends.")


if __name__ == "__main__":
    main()
