"""Compare both execution models to direct synchronous reference transitions."""
import json
from pathlib import Path
import subprocess


def send(p, q, t, state):
    if (state + q + t) % 5 == 4:
        return None
    return (state + 2 * p + q + 1) % 11


def advance(q, t, state, inbox):
    total = sum((p + 1) * (m + 1) for p, m in enumerate(inbox) if m is not None)
    return (state + total + q + t) % 17


def observe(t, state):
    return state % 2 == 1 if t == 1 else None


def reference(case, mask):
    schedules = [{}, {0: (1, 1)}, {2: (0, 0)}, {0: (1, 1), 2: (2, 0)}]
    stops = schedules[case]
    ids = range(3)
    stop_state = [2 * p + ((mask >> p) & 1) for p in ids]
    byz_state = stop_state.copy()
    seen = [None] * 3
    for t in range(4):
        arrivals, byz_inboxes = [], []
        for q in ids:
            wire, inbox = [], []
            for p in ids:
                stop = stops.get(p)
                delivered = p != q and (stop is None or t < stop[0] or (t, q) == stop)
                msg = send(p, q, t, stop_state[p]) if delivered else None
                wire.append(msg)
                inbox.append(send(p, q, t, byz_state[p]) if p == q or p not in stops else msg)
            live = q not in stops or t <= stops[q][0]
            event = observe(t, stop_state[q]) if live else None
            if seen[q] is None:
                seen[q] = event
            yield dict(case=case, mask=mask, t=t, q=q, good=q not in stops, live=live,
                       state=stop_state[q], arrival=wire, inbox=inbox, byzState=byz_state[q],
                       byzObs=observe(t, byz_state[q]), event=event, seen=seen[q])
            arrivals.append(wire)
            byz_inboxes.append(inbox)
        next_stop = stop_state.copy()
        for q in ids:
            if q not in stops or t < stops[q][0]:
                local = arrivals[q].copy()
                local[q] = send(q, q, t, stop_state[q])
                next_stop[q] = advance(q, t, stop_state[q], local)
        byz_state = [advance(q, t, byz_state[q], byz_inboxes[q]) for q in ids]
        stop_state = next_stop


def index(rows):
    result = {}
    for row in rows:
        key = tuple(row[field] for field in ("case", "mask", "t", "q"))
        if key in result:
            raise ValueError(f"duplicate row {key}")
        result[key] = row
    return result


def compare(actual, expected):
    if actual.keys() != expected.keys():
        raise ValueError("observer keys differ")
    for key in expected:
        # JSON equality is type-sensitive, including booleans versus integers.
        if json.dumps(actual[key], sort_keys=True) != json.dumps(expected[key], sort_keys=True):
            raise ValueError(f"observer {key} differs: {actual[key]} != {expected[key]}")


def cell(value):
    if isinstance(value, list):
        return "[" + ", ".join(cell(x) for x in value) + "]"
    if value is None:
        return "–"
    if isinstance(value, bool):
        return "1" if value else "0"
    return str(value)


def reader_rows(actual):
    return [[cell(actual[1, 5, t, q][k]) for k in
             ("t", "q", "arrival", "inbox", "state", "byzState", "event", "seen")]
            for t in (1, 2) for q in range(3)]


def main():
    trace = subprocess.check_output(["lake", "env", "lean", "--run",
                                     "checks/StoppingReplayTrace.lean"], text=True)
    actual = index(json.loads(line) for line in trace.splitlines() if line.strip())
    expected = index(row for case in range(4) for mask in range(8) for row in reference(case, mask))
    compare(actual, expected)
    # Each change represents a plausible error on a specific boundary.
    controls = [
        ((1, 5, 0, 0), "good", True),         # Count the future crash too late.
        ((1, 5, 1, 0), "live", False),        # Stop one boundary too soon.
        ((1, 5, 2, 0), "state", 14),          # Advance a stopped process.
        ((1, 5, 1, 2), "arrival", [7, 1, None]),  # Broadcast the crash fragment.
        ((1, 5, 1, 0), "inbox", [None, 10, 6]),  # Drop a local self send.
        ((1, 5, 2, 0), "byzState", 15),       # Freeze the Byzantine ghost.
        ((1, 5, 2, 1), "byzObs", True),       # Substitute the latched decision.
        ((1, 5, 1, 0), "event", None),        # Erase a decision before a crash.
        ((1, 5, 2, 0), "seen", None),         # Lose the earlier decision.
    ]
    for key, field, altered in controls:
        damaged = actual.copy()
        damaged[key] = {**damaged[key], field: altered}
        try:
            compare(damaged, expected)
        except ValueError:
            continue
        raise AssertionError(f"undetected corruption of {field}")
    questions = json.loads(Path('docs/reader/questions.json').read_text())
    question = next(q for q in questions if q['id'] == 'stopping-replay')
    assert question['table']['rows'] == reader_rows(actual)
    print(f"Stopping replay matched {len(actual)} observer rows in 32 executions, "
          "including crash fragments and faulty ghosts; 9 field corruptions rejected; "
          "the reader table matched Lean.")


if __name__ == "__main__":
    main()
