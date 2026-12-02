#!/usr/bin/env python3
"""Independent one-round weak-agreement evaluator and executable comparison.

The local machine sends its Boolean input once to the other identity, stores
its conjunction with that first delivery (omission means false), and freezes.
This enumerates 432 adversarial scenarios; it is validation, not a general proof.
"""
import argparse
import json
from pathlib import Path
import subprocess


def cases():
    for mask in range(4):
        for inputs in range(4):
            for wire01 in range(3):
                for wire10 in range(3):
                    for later in range(3):
                        yield mask, inputs, wire01, wire10, later


def packet(code):
    return (None, False, True)[code]


def reference_rows():
    rows = []
    for case, (mask, bits, wire01, wire10, later) in enumerate(cases()):
        good = [bool(mask & (1 << p)) for p in range(2)]
        inputs = [bool(bits & (1 << p)) for p in range(2)]
        local = [(value, None) for value in inputs]
        emitted = 0
        for time in range(6):
            for p, (own, decision) in enumerate(local):
                encoded = -1 if decision is None else int(decision)
                rows.append([case, time, p, int(own), encoded, encoded, emitted])
            outgoing = [[None, None], [None, None]]
            for sender in range(2):
                for receiver in range(2):
                    if time == 0 and sender != receiver:
                        outgoing[sender][receiver] = local[sender][0]
                    if good[sender] and outgoing[sender][receiver] is not None:
                        emitted += 1
            next_local = []
            for receiver in range(2):
                sender = 1 - receiver
                if good[sender]:
                    received = outgoing[sender][receiver]
                elif time == 0:
                    received = packet(wire01 if sender == 0 else wire10)
                else:
                    received = packet((time + sender + receiver + later) % 3)
                own, decision = local[receiver]
                if time == 0:
                    decision = own and (False if received is None else received)
                next_local.append((own, decision))
            local = next_local
    return rows


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--self-check', action='store_true')
    args = parser.parse_args()
    expected = reference_rows()
    assert len(list(cases())) == 432 and len(expected) == 5184
    assert all(row[4:6] == [-1, -1] and row[6] == 0 for row in expected if row[1] == 0)
    for row in expected:
        case, time, p, own, stored, observation, cost = row
        mask, bits, _, _, _ = list(cases())[case]
        if time:
            assert cost == mask.bit_count()
            if mask == 3:
                assert stored == int(bits == 3)
    if args.self_check:
        print('PASS reference self-check: 432 runs, 2592 boundaries, 5184 observer rows')
        return
    root = Path(__file__).resolve().parents[1]
    result = subprocess.run(['lake', 'env', 'lean', '--run',
                             'checks/WeakByzantineDifferential.lean'],
                            cwd=root, text=True, capture_output=True, check=True)
    actual = [json.loads(line) for line in result.stdout.splitlines() if line.startswith('[')]
    if actual != expected:
        for index, (got, want) in enumerate(zip(actual, expected)):
            if got != want:
                raise AssertionError(f'row {index}: actual={got}, expected={want}')
        raise AssertionError(f'row count: actual={len(actual)}, expected={len(expected)}')
    print('PASS weak boundary comparison: 432 runs, 2592 boundaries, 5184 observer rows; states, observations and honest emissions')


if __name__ == '__main__':
    main()
