"""Compare the actual first-decision observer and cutoff execution to chronological records."""
import json
from itertools import product
from pathlib import Path
import subprocess


INPUTS = ((6, 6, 6), (4, 4, 4), (6, 4, 5))
STOPS = ((None, None, None), (1, 2, 3), (0, None, 1))
KEY = ('inputs', 'schedule', 'h', 't', 'q')


def history(value, crash):
    first_value = None
    boundaries = []
    for t in range(5):
        live = crash is None or t <= crash
        event = None
        if live:
            if t == value % 3:
                event = value
            elif t == 3:
                event = 9
        first = None
        if first_value is None and event is not None:
            first = first_value = event
        boundaries.append((live, event, first, first_value))
    return boundaries


def expected_rows():
    rows = {}
    for i, s, h, q in product(range(3), range(3), range(4), range(3)):
        crash = STOPS[s][q]
        kept = crash if crash is not None and crash < h else None
        actual = history(INPUTS[i][q], crash)
        extended = history(INPUTS[i][q], kept)
        for t, (live, event, first, seen) in enumerate(actual):
            rows[i, s, h, t, q] = dict(inputs=i, schedule=s, h=h, t=t, q=q, live=live,
                                       event=event, first=first, seen=seen, rescuedGood=kept is None,
                                       extendedEvent=extended[t][1], extendedFirst=extended[t][2])
    return rows


def index(lines):
    rows = {}
    for line in lines:
        row = json.loads(line)
        key = tuple(row[k] for k in KEY)
        if key in rows:
            raise ValueError(f'duplicate row {key}')
        rows[key] = row
    return rows


def compare(rows, expected):
    if rows.keys() != expected.keys():
        raise ValueError('missing or extra times, executions or observers')
    for k, item in expected.items():
        if json.dumps(rows[k], sort_keys=True) != json.dumps(item, sort_keys=True):
            raise ValueError(f'observation differs at {k}')


def reader_rows(rows):
    table = []
    for t in range(5):
        for q in (0, 2):
            row = rows[2, 1, 1, t, q]
            def cell(k):
                value = row[k]
                return '–' if value is None else str(value)
            table.append([str(t), str(q), str(int(row['live'])), cell('event'),
                          cell('first'), cell('seen'), cell('extendedEvent')])
    return table


def main():
    trace = subprocess.check_output(
        ['lake', 'env', 'lean', '--run', 'checks/SimultaneousStoppingTrace.lean'], text=True)
    rows = index(trace.splitlines())
    expected = expected_rows()
    compare(rows, expected)
    # Each mutation reproduces a plausible confusion of boundaries or observations.
    mutations = [
        ((1, 1, 1, 1, 0), 'live', False),       # The crash transition is still live.
        ((2, 1, 1, 3, 0), 'event', 9),          # A dead process has no new event.
        ((2, 0, 1, 3, 0), 'first', 9),          # A common late event can be a repeat.
        ((2, 0, 1, 3, 2), 'seen', 9),           # Later reports cannot overwrite the first.
        ((2, 1, 1, 1, 0), 'rescuedGood', False), # A crash exactly at cutoff is cancelled.
        ((2, 1, 1, 3, 0), 'extendedEvent', None), # The extension may diverge after cutoff.
        ((2, 2, 0, 2, 2), 'extendedFirst', None), # Rescuing this node permits a new first event.
    ]
    for k, field, replacement in mutations:
        broken = {**rows, k: {**rows[k], field: replacement}}
        try:
            compare(broken, expected)
        except ValueError:
            continue
        raise AssertionError(f'{field} corruption went undetected')
    root = Path(__file__).resolve().parents[1] / 'docs' / 'reader'
    questions = json.loads((root / 'questions.json').read_text())
    question = next(q for q in questions if q['id'] == 'simultaneous-stopping')
    if question['table']['rows'] != reader_rows(rows):
        raise ValueError('reader table differs from the executable observer')
    print(f'Simultaneous stopping matched {len(rows)} observer rows across 36 execution/cutoff pairs. '
          '7 corruptions rejected. The reader table matched Lean.')


if __name__ == '__main__':
    main()
