"""Compare the four-process FloodSet and EIGStop exercise traces with Lean."""
import itertools
import json
from pathlib import Path
import subprocess
import sys

PROCESSES = range(4)
INPUT = (1, 0, 0, 0)
# Receiver lists for *actual outgoing physical ports*, before the sender stops.
CRASH_SENDS = {(0, 0): (1,), (1, 1): (0, 2)}
STOP = (0, 1, None, None)


def ports(round_no, sender):
    if round_no == 3 or (STOP[sender] is not None and round_no > STOP[sender]):
        return []
    if (round_no, sender) in CRASH_SENDS:
        return list(CRASH_SENDS[round_no, sender])
    return [q for q in PROCESSES if q != sender]


def rows():
    values = [{bit} for bit in INPUT]
    trees = [{(): bit} for bit in INPUT]
    for t in range(4):
        paths = [path for k in range(t + 1) for path in itertools.permutations(PROCESSES, k)]
        for q in PROCESSES:
            alive = STOP[q] is None or t <= STOP[q]
            decision = None
            if t == 3 and alive:
                decision = next(iter(values[q])) if len(values[q]) == 1 else 0
            tree_values = set(trees[q].values())
            tree_decision = None
            if t == 3 and alive:
                tree_decision = next(iter(tree_values)) if len(tree_values) == 1 else 0
            yield dict(t=t, q=q, live=alive, values=sorted(values[q]), flood=decision,
                       tree=tree_decision, ports=ports(t, q),
                       labels=[[list(path), trees[q].get(path)] for path in paths])
        if t == 3:
            break
        next_sets = [old.copy() for old in values]
        next_trees = [old.copy() for old in trees]
        for sender in PROCESSES:
            # Self is a local copy, not an emitted port.
            for q in [sender, *ports(t, sender)]:
                if STOP[q] is not None and STOP[q] <= t:
                    continue
                next_sets[q].update(values[sender])
                for path, bit in trees[sender].items():
                    if len(path) == t and sender not in path:
                        next_trees[q][path + (sender,)] = bit
        values, trees = next_sets, next_trees


def normalized(row):
    return {**row, 'labels': sorted(row['labels'], key=lambda item: (len(item[0]), item[0]))}


def main():
    expected = list(rows())
    output = subprocess.check_output(
        ['lake', 'env', 'lean', '--run', 'checks/StoppingExerciseTrace.lean'],
        cwd=Path(__file__).resolve().parents[1], text=True)
    actual = sorted((normalized(json.loads(line)) for line in output.splitlines()),
                    key=lambda row: (row['t'], row['q']))
    if len(actual) != len(expected):
        raise SystemExit(f'Expected {len(expected)} process rows, saw {len(actual)}')
    for got, want in zip(actual, expected):
        # JSON encoding distinguishes booleans, numbers and null even in nested slots.
        if json.dumps(got, sort_keys=True) != json.dumps(want, sort_keys=True):
            fields = sorted(k for k in set(got) | set(want) if
                            json.dumps(got.get(k)) != json.dumps(want.get(k)))
            raise SystemExit(f'Boundary {want["t"]}, process {want["q"]}: mismatch in {fields}')
    if '--show' in sys.argv[1:]:
        for row in actual:
            print(json.dumps(row, separators=(',', ':')))
    else:
        print(f'{len(actual)} process rows, {sum(len(r["labels"]) for r in actual)} EIG labels, '
              'all sends, values and observations agree')


if __name__ == '__main__':
    main()
