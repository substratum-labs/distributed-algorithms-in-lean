"""Compare local early decisions with a round-by-round crash simulator."""
import json
from pathlib import Path
import subprocess


INPUT_MASKS = (0, 1, 5, 15)
# Each pair gives the zero-based crash round and the recipient bit mask.
# Position is the sender. None denotes a permanent survivor.
CASES = (
    (0, (None, None, None, None)),
    (3, (None, None, None, None)),
    (3, ((0, 2), None, None, None)),
    (3, ((0, 2), (1, 4), None, None)),
    (3, ((1, 2), None, None, None)),
    (3, ((2, 4), None, None, None)),
    (2, ((0, 0), (0, 8), None, None)),
    (2, ((0, 14), None, None, (5, 3))),
    (3, ((0, 2), (1, 4), (2, 8), None)),
)


def simulate(case, mask):
    budget, crashes = CASES[case]
    states = [{(mask >> q) & 1} for q in range(4)]
    decisions = [None] * 4
    for boundary in range(6):
        inbox = [[None] * 4 for _ in range(4)]
        if boundary:
            step = boundary - 1
            for sender, crash in enumerate(crashes):
                for q in range(4):
                    if q == sender:
                        continue
                    if crash is None or step < crash[0] or (
                            crash[0] == step and crash[1] & (1 << q)):
                        inbox[q][sender] = states[sender].copy()
        for q, crash in enumerate(crashes):
            live = crash is None or boundary <= crash[0]
            missing = None
            if live and boundary:
                missing = sum(slot is None for p, slot in enumerate(inbox[q]) if p != q)
                for packet in inbox[q]:
                    if packet is not None:
                        states[q].update(packet)
                if decisions[q] is None and (
                        boundary >= missing + 2 or boundary == budget + 1):
                    decisions[q] = next(iter(states[q])) if len(states[q]) == 1 else 0
            yield [case, mask, boundary, q, live, sorted(states[q]), missing, decisions[q]]


def compare(lines):
    expected = [row for case in range(len(CASES)) for mask in INPUT_MASKS
                for row in simulate(case, mask)]
    if len(lines) != len(expected):
        raise ValueError(f'Expected {len(expected)} process rows, saw {len(lines)}')
    for number, (got, want) in enumerate(zip(lines, expected), 1):
        if json.dumps(got) != json.dumps(want):
            raise ValueError(f'Row {number}: got {got}, expected {want}')
    return len(expected)


def main():
    root = Path(__file__).resolve().parents[1]
    run = subprocess.run(['lake', 'env', 'lean', '--run', 'checks/EarlyStoppingTrace.lean'],
                         cwd=root, capture_output=True, text=True, check=True)
    count = compare([json.loads(line) for line in run.stdout.splitlines()])
    print(f'Early stopping matched on {len(CASES) * len(INPUT_MASKS)} runs and {count} process rows.')


if __name__ == '__main__':
    main()
