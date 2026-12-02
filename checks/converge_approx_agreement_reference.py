"""Replay named wires, halt memories, sorted samples and local decision times over rationals."""

import json
import subprocess
from fractions import Fraction
from pathlib import Path


def update(slots, faults):
    ordered = sorted(slots)
    ranks = ordered[faults:len(ordered) - faults:faults] if faults else ordered
    return sum(ranks, Fraction(0)) / len(ranks)


def local_deadline(slots, faults, epsilon):
    if not faults:
        return 1
    count = len(range(faults, len(slots) - faults, faults))
    width = max(slots) - min(slots)
    rounds, capacity = 1, epsilon * count
    while capacity < width:
        rounds += 1
        capacity *= count
    return rounds


def constant(value):
    return lambda _round, _receiver, _sender: ('estimate', value)


def unequal_wire(r, receiver, _sender):
    return ('estimate', (2, 64, -8)[receiver]) if r == 1 else ('silent', None)


def tagged_wire(r, receiver, _sender):
    if r == 1:
        return [('halt', 7), ('malformed', None), ('silent', None)][receiver]
    return 'estimate', 99


def zero_default(_round, _receiver, _sender):
    return 0


def cases():
    # The final f names are Byzantine in each test family.
    return {
        'unequal': ([0, 2, 4, 0], 1, 2, 7, unequal_wire, zero_default),
        'epsilon-ge-width': ([1, 2, 3, 0], 1, 3, 3, constant(2), zero_default),
        'singleton': ([-7], 0, 1, 3, None, zero_default),
        'no-fault': ([0, 1, 4], 0, 1, 3, None, zero_default),
        'exact-threshold': ([0, 2, 4, 0], 1, 2, 3, constant(8), zero_default),
        'zero-width': ([2] * 4, 1, 1, 2, constant(2), zero_default),
        'late-unanimous': ([0] * 4, 1, 2, 5, constant(64), zero_default),
        'stride-repeats': ([0, 0, 2, 6, 6, 9, 12, 0, 0], 2, 12, 3,
                           lambda _r, _q, sender: ('estimate', -4 if sender == 7 else 30), zero_default),
        'faulty-tag': ([0, 2, 4, 0], 1, 2, 3, tagged_wire,
                       lambda _r, q, _p: -1 if q == 1 else -2),
    }


def optional_string(value):
    return None if value is None else str(value)


def replay(label, case):
    inputs, faults, epsilon, rounds, byzantine, fallback = case
    n = len(inputs)
    assert 3 * faults < n and epsilon > 0
    honest = range(n - faults)
    values = [Fraction(v) for v in inputs[:len(honest)]]
    deadlines = [None for _ in honest]
    memory = [{} for _ in honest]
    history = []
    for r in range(rounds + 1):
        following = list(values)
        wires = {}
        for p in honest:
            if deadlines[p] is None or r <= deadlines[p]:
                wires[p] = ('estimate', values[p])
            elif r == deadlines[p] + 1:
                wires[p] = ('halt', values[p])
            else:
                wires[p] = ('silent', None)
        for q in honest:
            observed = []
            slots = []
            if r:
                for p in range(n):
                    tag, payload = wires[p] if p in honest else byzantine(r, q, p)
                    before = memory[q].get(p)
                    value = payload if tag in ('estimate', 'halt') else fallback(r, q, p)
                    if before is not None:
                        value = before
                    elif tag == 'halt':
                        memory[q][p] = payload
                    value = Fraction(value)
                    slots.append(value)
                    observed.append(dict(sender=p, wire=tag, payload=optional_string(payload),
                                         effective=str(value), memoryBefore=optional_string(before),
                                         memoryAfter=optional_string(memory[q].get(p))))
                if r == 1:
                    deadlines[q] = local_deadline(slots, faults, epsilon)
                if r <= deadlines[q]:
                    following[q] = update(slots, faults)
            decision = following[q] if r and r >= deadlines[q] else None
            history.append(dict(case=label, n=n, f=faults, epsilon=str(epsilon), round=r, observer=q,
                                slots=observed, value=str(following[q]), deadline=deadlines[q],
                                decision=optional_string(decision)))
        values = following
    return history


def worked_trace():
    return replay('unequal', cases()['unequal'])


def reader_rows(history):
    selected = {(1, 0), (1, 1), (1, 2), (3, 2), (5, 1)}
    return [[str(r['round']), str(r['observer']), r['value'], str(r['deadline']), r['decision'] or '—']
            for r in history if r['case'] == 'unequal' and (r['round'], r['observer']) in selected]


def lean_trace():
    root = Path(__file__).resolve().parents[1]
    command = ['lake', 'env', 'lean', '--run', 'checks/ConvergeApproxAgreementTrace.lean']
    result = subprocess.check_output(command, cwd=root, text=True)
    return [json.loads(line) for line in result.splitlines() if line.strip()]


def compare(actual):
    expected = [r for name, case in cases().items() for r in replay(name, case)]
    def key(r):
        return r['case'], r['round'], r['observer']
    by_key = {key(r): r for r in actual}
    assert len(by_key) == len(actual) == len(expected)
    for r in expected:
        seen = by_key.pop(key(r))
        assert seen == r, (key(r), seen, r)
    assert not by_key
    assert reader_rows(actual) == [['1', '0', '2', '1', '2'], ['1', '1', '3', '5', '—'],
                                   ['1', '2', '1', '3', '—'], ['3', '2', '3/2', '3', '3/2'],
                                   ['5', '1', '3/2', '5', '3/2']]
    assert local_deadline([0, 2, 4, 64], 1, 2) == 5
    assert local_deadline([2, 4], 0, 2) == 1
    assert update([0, 1, 1, 2, 4, 5, 100], 2) == Fraction(5, 2)
    for desired in range(1, 21):
        assert local_deadline([0, 2, 4, 2 ** (desired + 2)], 1, 2) > desired
    slots = sum(len(r['slots']) for r in actual)
    print(f'ConvergeApproxAgreement matched {len(cases())} executions, {len(actual)} honest observations and {slots} named slots.')


if __name__ == '__main__':
    compare(lean_trace())
