"""Compare the §6.5 physical compiler with an independent finite interpreter.

The original send/advance/decide/execute reference logic is kept unchanged.
Run from any directory with Python 3 and the repository's existing Lake setup;
no third-party Python modules are required. By default this runs the Lean
driver. --lean-output can instead compare a saved CSV stream from that driver.

CSV: n,f,bad,seed,rho, then four n-element vectors: physical bases, physical
observations, good virtual bases, good virtual observations. Decisions use
-1/0/1 for absent/false/true. Virtual entries are -1 at intermediate physical
boundaries and faulty observers. Physical ghost bases ARE compared; equality
with virtual faulty ghosts is deliberately not required.
"""
import argparse
from itertools import permutations
import os
from pathlib import Path
import signal
import subprocess
import time


def send(src, dst, epoch, base):
    if (2 * src + dst + epoch + base) % 7 == 0:
        return None
    return (base + 7 * epoch + 5 * src + 3 * dst) % 29


def advance(dst, epoch, base, slots):
    return (11 * base + epoch + dst + sum((p+1) * (31 if v is None else v)
                                           for p, v in enumerate(slots))) % 37


def decide(p, epoch, base):
    return None if (p + epoch) % 3 == 1 else (p + base + epoch) % 2


def execute(n, bad, seed, epochs=3):
    # K4 uses its direct route and both length-two routes. For n=2,3 the
    # underlying graph is a line and each pair has its unique shortest path.
    routes = {}
    for s, d in permutations(range(n), 2):
        if n == 4:
            routes[s, d] = [[s, d]] + [[s, p, d] for p in range(n) if p not in (s, d)]
        else:
            inc = 1 if s < d else -1
            routes[s, d] = [list(range(s, d+inc, inc))]
    good = [p for p in range(n) if p != bad]
    bases = [5*p + ((seed >> p) & 1) for p in range(n)]
    virtual = bases.copy()
    observations = []
    for epoch in range(epochs):
        observations.append((epoch*(n-1), bases.copy(), [decide(p,epoch,b) for p,b in enumerate(bases)]))
        caches = {(s,s,d,i):send(s,d,epoch,bases[s]) for (s,d),paths in routes.items()
                  for i in range(len(paths))}
        for hop in range(1,n):
            rho = epoch*(n-1) + hop-1
            arrivals = {}
            for (s,d), paths in routes.items():
                for i, path in enumerate(paths):
                    if hop >= len(path):
                        continue
                    p,q = path[hop-1:hop+1]
                    v = caches.get((p,s,d,i))
                    if p == bad:
                        # Project this hostile physical sender's list: an unrelated
                        # channel plus duplicate matches, sometimes omitted entirely.
                        v = None if (rho+p+q+s+d+i+seed)%4 == 0 else (3*rho+5*q+s+d+i+seed)%29
                    arrivals[q,s,d,i] = v
            caches.update(arrivals)
            if hop < n-1:
                observations.append((rho+1, bases.copy(), [None]*n))
        inboxes = [[None]*n for q in range(n)]
        for q in range(n):
            for p in range(n):
                if p == q:
                    value = send(q,q,epoch,bases[q])
                else:
                    vals = [caches.get((q,p,q,i)) for i in range(len(routes[p,q]))]
                    value = next((v for v in vals if 2*vals.count(v)>len(vals)),None)
                inboxes[q][p] = value
                if p in good and q in good:
                    assert value == send(p,q,epoch,virtual[p])
        next_virtual = virtual.copy()
        for q in good:
            inputs = [send(p,q,epoch,virtual[p]) if p in good else inboxes[q][p] for p in range(n)]
            next_virtual[q] = advance(q,epoch,virtual[q],inputs)
        bases = [advance(q,epoch,bases[q],inboxes[q]) for q in range(n)]
        virtual = next_virtual
        assert all(bases[q]==virtual[q] for q in good)
    observations.append((epochs*(n-1),bases,[decide(p,epochs,b) for p,b in enumerate(bases)]))
    return observations


def scenarios():
    for n in (2, 3, 4):
        for bad in ([-1, 0, 2] if n == 4 else [-1]):
            for seed in range(8):
                yield n, bad, seed


def encode_decision(value):
    return -1 if value is None else value


def expected_rows():
    rows = []
    cases = list(scenarios())
    assert len(cases) == 40
    for n, bad, seed in cases:
        trace = execute(n, bad, seed)
        assert len(trace) == 3 * (n - 1) + 1
        for expected_rho, (rho, bases, decisions) in enumerate(trace):
            assert rho == expected_rho, (n, bad, seed, rho, expected_rho)
            assert len(bases) == len(decisions) == n
            boundary = rho % (n - 1) == 0
            # execute independently checks good virtual replay after each
            # macro step, so its good physical bases also specify the replay.
            virtual = [base if boundary and q != bad else -1
                       for q, base in enumerate(bases)]
            virtual_decisions = [encode_decision(value) if boundary and q != bad else -1
                                 for q, value in enumerate(decisions)]
            rows.append([n, int(n == 4), bad, seed, rho, *bases,
                         *map(encode_decision, decisions), *virtual, *virtual_decisions])
    assert len(rows) == 328
    assert sum(row[0] for row in rows) == 1192
    return rows


def compare(output):
    expected = expected_rows()
    actual = []
    for line_number, line in enumerate(output.splitlines(), 1):
        try:
            actual.append([int(field) for field in line.split(",")])
        except ValueError as error:
            raise AssertionError(f"non-CSV driver output on line {line_number}: {line!r}") from error
    assert len(actual) == len(expected) == 328, ("row count", len(actual), len(expected))
    physical_values = good_virtual_values = 0
    groups = ("physical base", "physical observation", "good virtual base", "good virtual observation")
    for row_number, (got, want) in enumerate(zip(actual, expected), 1):
        n, f, bad, seed, rho = want[:5]
        context = f"row {row_number}, n={n}, f={f}, bad={bad}, seed={seed}, rho={rho}"
        assert len(got) == len(want) == 5 + 4 * n, (context, "width", len(got), len(want))
        assert got[:5] == want[:5], (context, "case/boundary header", got[:5], want[:5])
        for offset, (value, reference) in enumerate(zip(got[5:], want[5:])):
            group, q = divmod(offset, n)
            assert value == reference, (context, groups[group], q, value, reference)
        physical_values += n
        if rho % (n - 1) == 0:
            for q in range(n):
                if q == bad:
                    continue
                # Compare the two genuinely executed Lean runs as well as
                # each against the independent reference.
                assert got[5 + q] == got[5 + 2 * n + q], (context, "replay base", q)
                assert got[5 + n + q] == got[5 + 3 * n + q], (context, "replay observation", q)
                good_virtual_values += 1
        else:
            assert got[5 + n:5 + 2 * n] == [-1] * n, (context, "intermediate observations")
    assert physical_values == 1192
    assert good_virtual_values == 480
    print("40 compiler scenarios; 328 physical boundaries; "
          "1192 base states and 1192 observations matched; "
          "480 good macro-boundary virtual states and observations matched.")


def run_lean(root):
    """One attached, bounded driver process; reap it on every exit path."""
    command = ["lake", "env", "lean", "--run", "checks/NetworkSimulationDifferential.lean"]
    with subprocess.Popen(command, cwd=root, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, text=True, start_new_session=True) as child:
        try:
            output, _ = child.communicate(timeout=180)
        except subprocess.TimeoutExpired as error:
            raise SystemExit("Lean driver timed out after 180 seconds; no comparison success.") from error
        finally:
            if child.poll() is None:
                os.killpg(child.pid, signal.SIGKILL)
                child.communicate()
    if child.returncode:
        raise SystemExit(f"Lean driver exited {child.returncode}; no comparison success.\n{output}")
    return output


def main():
    started = time.monotonic()
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-output", type=Path, help="compare an existing Lean driver CSV file")
    args = parser.parse_args()
    if args.lean_output is not None:
        output = args.lean_output.read_text()
    else:
        root = Path(__file__).resolve().parents[1]
        output = run_lean(root)
    compare(output)
    print(f"Differential check completed in {time.monotonic() - started:.3f} seconds.")


if __name__ == "__main__":
    main()
