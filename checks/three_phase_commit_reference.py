"""Independently replay the vote, recovery poll and two broadcasts in each triple."""
import itertools
import json
import random
import subprocess
from pathlib import Path

UNCERTAIN, READY, ABORT, COMMIT = range(4)
VOTE_NO, VOTE_YES = 1, 2
REPORT = (3, 4, 5, 6)
ANNOUNCE = {READY: 7, ABORT: 8, COMMIT: 9}
READ_ANNOUNCE = {wire: state for state, wire in ANNOUNCE.items()}


def replay(case):
    n, yes_mask, crashes, fragment = case
    votes = [bool(yes_mask & (1 << i)) for i in range(n)]
    states = [UNCERTAIN] * n
    sent = 0
    rows = []
    for t in range(3 * n + 2):
        coordinator, phase = divmod(t, 3)
        wires = [0] * (n * n)

        def emit(src, dst, code):
            stopped = crashes[src]
            port = n * src + dst
            if not stopped or stopped > t + 1 or (stopped == t + 1 and fragment & (1 << port)):
                wires[port] = code

        if coordinator < n:
            current = states[coordinator]
            peers = [p for p in range(n) if p != coordinator]
            if phase == 0:
                for p in peers:
                    vote = VOTE_YES if votes[p] else VOTE_NO
                    emit(p, coordinator, vote if coordinator == 0 else REPORT[states[p]])
            elif phase == 1 and current in ANNOUNCE:
                for p in peers:
                    emit(coordinator, p, ANNOUNCE[current])
            elif phase == 2 and current == COMMIT:
                for p in peers:
                    emit(coordinator, p, ANNOUNCE[COMMIT])

        rows.append([states.copy(), wires, sent])
        sent += sum(bool(slot) for slot in wires)
        for p, old in enumerate(rows[-1][0]):
            if coordinator >= n or (crashes[p] and crashes[p] <= t + 1) or old in (ABORT, COMMIT):
                continue
            if phase == 0 and p == coordinator:
                inbox = wires[p::n]
                if coordinator == 0:
                    all_yes = votes[p] and all(inbox[q] == VOTE_YES for q in peers)
                    states[p] = READY if all_yes else ABORT
                else:
                    heard = {REPORT.index(code) for code in inbox if code} | {old}
                    if ABORT in heard:
                        states[p] = ABORT
                    elif COMMIT in heard:
                        states[p] = COMMIT
                    else:
                        states[p] = READY if READY in heard else ABORT
            elif phase == 0 and coordinator == 0 and not votes[p]:
                states[p] = ABORT
            elif phase == 1 and p == coordinator:
                states[p] = COMMIT
            elif phase != 0 and p != coordinator:
                states[p] = READ_ANNOUNCE.get(wires[n * coordinator + p], old)
    return rows


def cases():
    # Exhaust all vote vectors, stopping times, and fragments for n <= 2.
    for n in (1, 2):
        for votes, crashes, fragment in itertools.product(
            range(1 << n), itertools.product(range(3 * n + 2), repeat=n), range(1 << (n * n))
        ):
            yield [n, votes, crashes, fragment]
    # Vary every coordinator and crash phase, including the silent suffix.
    sample = random.Random(724)
    for n in (3, 4):
        full = (1 << (n * n)) - 1
        for votes in range(1 << n):
            for crash in range(3 * n + 2):
                participant = sample.randrange(n)
                for fragment in (0, full, sample.randrange(full + 1)):
                    schedule = [0] * n
                    schedule[participant] = crash
                    yield [n, votes, schedule, fragment]
        for _ in range(240):
            schedule = [sample.choice([0, 0, 0, sample.randrange(1, 3 * n + 2)]) for _ in range(n)]
            yield [n, sample.randrange(1 << n), schedule, sample.randrange(full + 1)]
    yield [4, 15, [2, 5, 0, 0], 68]


def reader_rows(trace, n):
    symbols = ('', 'N', 'Y', '?U', '?R', '?A', '?C', '!R', '!A', '!C')
    rows = []
    for t, (states, packets, total) in enumerate(trace):
        statuses = ' '.join('URAC'[s] for s in states)
        emitted = ', '.join(
            f'{port // n}→{port % n} {symbols[code]}'
            for port, code in enumerate(packets) if code
        )
        rows.append([str(t), statuses, emitted or '∅', str(total)])
    return rows


def check_reader(trace):
    expected = reader_rows(trace, 4)
    questions = json.loads(Path('docs/reader/questions.json').read_text())
    question = next(q for q in questions if q['id'] == 'three-phase-commit')
    assert question['table']['rows'] == expected


def check():
    fixtures = list(cases())
    process = subprocess.run(
        ['lake', 'env', 'lean', '--run', 'checks/ThreePhaseCommitTrace.lean'],
        input=''.join(json.dumps(case) + '\n' for case in fixtures),
        stdout=subprocess.PIPE, text=True, check=True,
    )
    lines = process.stdout.splitlines()
    assert len(lines) == len(fixtures)
    boundaries = sends = 0
    seen_wires = set()
    for case, line in zip(fixtures, lines):
        expected = replay(case)
        observed = json.loads(line)
        assert len(observed) == len(expected), case
        for t, (row, actual) in enumerate(zip(expected, observed)):
            assert actual == row, (case, t, actual, row)
            seen_wires.update(row[1])
        boundaries += len(expected)
        sends += expected[-1][-1]
    assert seen_wires == set(range(10)), seen_wires
    worked = replay(fixtures[-1])
    check_reader(worked)
    assert worked[2][0] == [READY, UNCERTAIN, READY, UNCERTAIN]
    assert worked[5][0] == [READY, READY, READY, UNCERTAIN]
    assert worked[9][0] == [READY, READY, COMMIT, COMMIT]
    # A stopped prior coordinator retains its decision while its survivor
    # recovers from a ready report (or its own ready state).
    frozen_commit = replay([3, 7, [3, 0, 0], 0])
    assert frozen_commit[3][0] == [COMMIT, READY, READY]
    assert frozen_commit[6][0] == [COMMIT] * 3
    # An uncertain successor that hears only uncertain after split ready
    # may safely abort, since the stopped ready reporter never committed.
    only_uncertain = replay([3, 7, [2, 0, 3], 1 << 2])
    assert only_uncertain[4][0] == [READY, ABORT, READY]
    assert replay([1, 0, [0], 0])[-1] == [[ABORT], [0], 0]
    print(f'ThreePhaseCommit matched {len(fixtures)} executions, {boundaries} boundaries '
          f'and {sends} actual sends.')


if __name__ == '__main__':
    check()
