"""Execute both stopping schedules from scratch and compare every observer with Lean."""
import json
from pathlib import Path
import subprocess

SCHEDULES = ({}, {0: 1}, {0: 0, 2: 1}, {0: 1, 2: 1})
IDS = range(3)


def simulate(stops, mask):
    states = [p + 1 + ((mask >> p) & 1) for p in IDS]
    seen = [None] * len(states)
    rows = {}
    for t in range(4):
        incoming = [[None] * len(states) for _ in IDS]
        for sender in IDS:
            crash = stops.get(sender)
            for receiver in IDS:
                if sender == receiver:
                    continue
                if crash is None or t < crash or (t == crash and receiver == {0: 1, 2: 0}[sender]):
                    incoming[receiver][sender] = states[sender]
        next_states = states.copy()
        for q in IDS:
            crash = stops.get(q)
            alive = crash is None or t <= crash
            event = bool(states[q] % 2) if alive and t == 1 else None
            if seen[q] is None:
                seen[q] = event
            rows[t, q] = dict(stop=crash, live=alive, state=states[q], event=event,
                               seen=seen[q], wire=incoming[q])
            if crash is None or t < crash:
                next_states[q] = states[q] + sum(m for m in incoming[q] if m is not None)
        states = next_states
    return rows


def expected_rows():
    result = {}
    for c, stops in enumerate(SCHEDULES):
        for mask in range(8):
            original = simulate(stops, mask)
            for h in range(4):
                extended = simulate({p: k for p, k in stops.items() if k < h}, mask)
                for (t, q), obs in original.items():
                    result[c, mask, h, t, q] = dict(c=c, mask=mask, h=h, t=t, q=q,
                                                      original=obs, extended=extended[t, q])
    return result


def index(rows):
    result = {}
    for row in rows:
        key = tuple(row[field] for field in ('c', 'mask', 'h', 't', 'q'))
        if key in result:
            raise ValueError(f'duplicate observer {key}')
        result[key] = row
    return result


def compare(actual, expected):
    if actual.keys() != expected.keys():
        raise ValueError('missing or extra observer')
    for key, row in expected.items():
        # Preserve JSON types. Python otherwise equates false and zero.
        if json.dumps(row, sort_keys=True) != json.dumps(actual[key], sort_keys=True):
            raise ValueError(f'observer mismatch at {key}')


def cell(value):
    if value is None:
        return '–'
    if isinstance(value, bool):
        return str(int(value))
    return str(value)


def reader_rows(rows):
    # At h=1, identity 0 has already crashed and identity 2 is still alive.
    table = []
    for t in (0, 1, 2):
        row = rows[2, 5, 1, t, 2]
        old, ext = row['original'], row['extended']
        table.append([cell(v) for v in (t, old['live'], ext['live'], old['state'],
                                         ext['state'], old['event'], ext['event'], old['seen'])])
    return table


def main():
    proc = subprocess.run(['lake', 'env', 'lean', '--run', 'checks/StoppingPrefixTrace.lean'],
                          check=True, capture_output=True, text=True)
    actual = index(json.loads(line) for line in proc.stdout.splitlines() if line.strip())
    expected = expected_rows()
    compare(actual, expected)
    # Distinguish an off-by-one cut, a resurrected prior crash, an invented
    # boundary packet, a frozen state overwritten by a ghost, and latch/event errors.
    corruptions = [
        ((2, 5, 1, 1, 2), 'extended', 'stop', 1),
        ((2, 5, 1, 1, 0), 'extended', 'live', True),
        ((2, 5, 1, 0, 2), 'extended', 'wire', [2, 2, None]),
        ((2, 5, 1, 1, 1), 'original', 'wire', [None, None, 6]),
        ((2, 5, 1, 2, 2), 'original', 'state', 14),
        ((2, 5, 1, 2, 2), 'original', 'seen', None),
        ((2, 5, 1, 2, 2), 'extended', 'event', True),
        ((3, 0, 0, 0, 0), 'extended', 'stop', 0),
    ]
    for key, run, field, value in corruptions:
        row = actual[key]
        damaged = actual.copy()
        damaged[key] = {**row, run: {**row[run], field: value}}
        try:
            compare(damaged, expected)
        except ValueError:
            continue
        raise AssertionError(f'undetected corruption {key}, {run}.{field}')
    questions = json.loads(Path('docs/reader/questions.json').read_text())
    question = next(q for q in questions if q['id'] == 'stopping-prefix')
    assert question['table']['rows'] == reader_rows(actual)
    print(f'Stopping prefix matched {len(actual)} observer pairs across 128 cutoff scenarios. '
          f'{len(corruptions)} field corruptions rejected. The reader table matched Lean.')


if __name__ == '__main__':
    main()
