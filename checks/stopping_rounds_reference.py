"""Compare observed crash-stop histories with an independent port-by-port simulation."""
import subprocess


def stops(n, case):
    if case == 0:
        return {}
    if case == 5:
        return {n - 1: (1, set(range(0, n, 2)))}
    if case == 9:
        return {0: (2, set())}
    if case == 8:
        return {0: (0, {2}), 1: (0, set(range(0, n, 2)))}
    receivers = {1: set(), 2: set(range(n)), 3: {1}, 4: {1}, 6: set(), 7: {1}}
    schedule = {0: (0, receivers[case])}
    if case == 4:
        schedule[1] = (1, {2})
    if case in (6, 7):
        schedule[1] = (1, set())
    return schedule


def trace(n, seed, case):
    schedule = stops(n, case)
    states = [3*p + (7 if seed & (1 << p) else 2) for p in range(n)]
    first = [0] * n
    for t in range(4):
        for q, x in enumerate(states):
            alive = q not in schedule or schedule[q][0] >= t
            if alive and not first[q] and (x+t+q) % 4 == 0:
                first[q] = 2 if x % 3 == 0 else 1
            yield (n, seed, case, t, q), (int(alive), x, first[q])
        incoming = [0] * n
        for p, x in enumerate(states):
            when, recipients = schedule.get(p, (4, set()))
            for q in range(n):
                if p == q or when < t or (when == t and q not in recipients):
                    continue
                if (x+p+2*q+t) % 5:
                    message = (x+3*p+q+2*t) % 29
                    incoming[q] += (p+1)*(message+1)
        states = [(3*x+q+t+incoming[q]) % 97 if q not in schedule or t < schedule[q][0] else x
                  for q, x in enumerate(states)]


def compare():
    expected = dict(row for n in (2, 3, 4) for seed in (0, 1, 2, 5, 15)
                    for case in range(10) for row in trace(n, seed, case))
    output = subprocess.check_output(
        ["lake", "env", "lean", "--run", "checks/StoppingRoundsTrace.lean"], text=True)
    observed = {}
    for line in output.splitlines():
        fields = tuple(map(int, line.split(",")))
        key, values = fields[:5], fields[5:]
        assert key not in observed, ("duplicate row", key)
        assert expected[key] == values, (key, expected[key], values)
        observed[key] = values
    assert observed.keys() == expected.keys(), ("missing rows", expected.keys() - observed.keys())
    # Changing the first sender's input is invisible after it crashes silently.
    for t in range(1, 4):
        for q in (1, 2, 3):
            assert observed[4, 0, 1, t, q] == observed[4, 1, 1, t, q]
    # With the same crash, adding exactly one delivered message singles out its recipient.
    for q in (1, 2, 3):
        changed = observed[4, 1, 1, 1, q] != observed[4, 1, 3, 1, q]
        assert changed == (q == 1)
        assert observed[4, 1, 0, 1, q] == observed[4, 1, 2, 1, q]
    assert observed[4, 1, 0, 1, 0][0] == 1 and observed[4, 1, 2, 1, 0][0] == 0
    # The moved exception (recipient 1) can stop before relaying the difference.
    assert observed[4, 1, 6, 1, 1] != observed[4, 1, 7, 1, 1]
    for t in (2, 3):
        for q in (2, 3):
            assert observed[4, 1, 6, t, q] == observed[4, 1, 7, t, q]
        for case in (6, 7):
            assert observed[4, 1, case, t, 1][1:] == observed[4, 1, case, 1, 1][1:]
    print(f"150 runs, 600 boundaries, {len(observed)} survivor/state/first-decision rows matched.")


if __name__ == "__main__":
    compare()
