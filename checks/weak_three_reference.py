"""Compare finite cyclic arrays against the Lean reference evolution and pair runs."""
import json
import subprocess
from pathlib import Path


def packet(p, q, t, old):
    if (p + 2 * q + t + old) % 5 == 0:
        return None
    return (2 * old + 3 * p + q + t) % 11


def advance(p, t, old, inbox):
    weighted = sum((q + 1) * (0 if value is None else value + 1)
                   for q, value in enumerate(inbox))
    return (3 * old + 2 * p + t + weighted) % 17


def observation(p, t, old):
    if (t + p) % 3 != 1:
        return -1
    return (old + p) % 2


def trajectories(k):
    length = 6 * k
    state = [2 * (i % 3) + int(i >= length // 2) for i in range(length)]
    for t in range(5):
        for i in range(length):
            j = (i + 1) % length
            yield [k, t, i, state[i], state[j], observation(i % 3, t, state[i]),
                   observation(j % 3, t, state[j]), state[i], state[j]]
        following = []
        for i, old in enumerate(state):
            slots = [None] * 3
            for j in ((i - 1) % length, i, (i + 1) % length):
                slots[j % 3] = packet(j % 3, i % 3, t, state[j])
            following.append(advance(i % 3, t, old, slots))
        state = following


def main():
    root = Path(__file__).resolve().parents[1]
    expected = [row for k in (1, 2, 3) for row in trajectories(k)]
    proc = subprocess.run(['lake', 'env', 'lean', '--run', 'checks/WeakThreeDifferential.lean'],
                          cwd=root, text=True, capture_output=True, check=True)
    actual = [json.loads(line) for line in proc.stdout.splitlines()]
    if len(actual) != len(expected):
        raise SystemExit(f'Expected {len(expected)} rows, got {len(actual)}')
    for i, (want, got) in enumerate(zip(expected, actual)):
        if want != got:
            raise SystemExit(f'Row {i}: expected {want}, got {got}')
    print(f'{len(expected)} adjacent-pair rows matched on rings of 6, 12 and 18 copies at boundaries 0–4.')


if __name__ == '__main__':
    main()
