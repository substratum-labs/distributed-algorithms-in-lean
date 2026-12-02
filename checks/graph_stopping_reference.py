"""Compare graph stopping observations with an independent three-process interpreter."""
from itertools import product
import json
from pathlib import Path
import subprocess


def expected_rows():
    rows = {}
    assignments = ((2, 2, 2), (2, 4, 7), (7, 4, 2))
    schedules = ((None, None, None), (None, 0, None), (None, 1, None), (0, 1, None))
    for graph, inputs, schedule in product(range(2), range(3), range(4)):
        state = list(assignments[inputs])
        seen = [None] * 3
        stops = schedules[schedule]
        for t in range(4):
            incoming = [[None] * 3 for _ in state]
            for sender, receiver in product(range(3), repeat=2):
                if sender == receiver or (graph == 0 and abs(sender - receiver) != 1):
                    continue
                crash = stops[sender]
                if crash is None or t < crash or (t == crash and (sender, receiver) in ((0, 1), (1, 0))):
                    incoming[receiver][sender] = state[sender]
            after = state.copy()
            for q, crash in enumerate(stops):
                live = crash is None or t <= crash
                event = state[q] if live and t == 1 else None
                if event is not None and seen[q] is None:
                    seen[q] = event
                rows[graph, inputs, schedule, t, q] = dict(
                    graph=graph, inputs=inputs, schedule=schedule, t=t, q=q,
                    live=live, state=state[q], event=event, seen=seen[q], wire=incoming[q])
                if crash is None or t < crash:
                    after[q] = state[q] + sum(value for value in incoming[q] if value is not None)
            state = after
    return rows


def index(lines):
    rows = {}
    for line in lines:
        row = json.loads(line)
        key = tuple(row[k] for k in ('graph', 'inputs', 'schedule', 't', 'q'))
        if key in rows:
            raise ValueError(f'duplicate row {key}')
        rows[key] = row
    return rows


def compare(actual, expected):
    if actual.keys() != expected.keys():
        raise ValueError('missing or extra observer rows')
    for key, row in expected.items():
        if json.dumps(actual[key], sort_keys=True) != json.dumps(row, sort_keys=True):
            raise ValueError(f'wrong observer data for {key}')


def reader_rows(rows):
    # At time 1 the middle process observes a Nat and sends only to the left.
    table = []
    for t in range(3):
        for q in range(3):
            row = rows[0, 1, 2, t, q]
            def cell(x):
                return '–' if x is None else str(x)
            table.append([str(t), str(q), str(int(row['live'])), str(row['state']),
                          cell(row['event']), cell(row['seen']), ', '.join(map(cell, row['wire']))])
    return table


def main():
    proc = subprocess.run(['lake', 'env', 'lean', '--run', 'checks/GraphStoppingTrace.lean'],
                          check=True, capture_output=True, text=True)
    actual = index(proc.stdout.splitlines())
    expected = expected_rows()
    compare(actual, expected)
    corruptions = [
        ((0, 1, 2, 0, 0), 'wire', [None, 4, 7]),  # invented nonedge arrival
        ((0, 1, 2, 1, 2), 'wire', [None, 13, None]),  # ignored crash fragment
        ((0, 1, 2, 1, 1), 'event', None),
        ((0, 1, 2, 2, 1), 'event', 13),
        ((0, 1, 2, 2, 1), 'seen', None),
        ((0, 1, 2, 2, 1), 'state', 30),
        ((0, 1, 2, 0, 0), 'live', 1),
    ]
    for key, field, value in corruptions:
        damaged = actual.copy()
        damaged[key] = {**actual[key], field: value}
        try:
            compare(damaged, expected)
        except ValueError:
            continue
        raise AssertionError(f'undetected corruption at {key}.{field}')
    questions = json.loads(Path('docs/reader/questions.json').read_text())
    question = next(q for q in questions if q['id'] == 'graph-stopping')
    assert question['table']['rows'] == reader_rows(actual)
    print(f'Graph stopping matched {len(actual)} observer rows across 24 scenarios. '
          f'{len(corruptions)} corruptions rejected. The reader table matched Lean.')


if __name__ == '__main__':
    main()
