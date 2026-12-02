"""Check Byzantine early decisions by delivering three synchronous rounds per phase."""
from collections import Counter
import json
from pathlib import Path
import subprocess


# Values 0 and 1 are ordinary inputs. The common fallback is 2.
# Case 1 has an equivocating first king and a split in decision times.
# Case 2 sends no messages from process 0. Case 3 uses process 2 as the fault.
# Cases 4 and 5 allow two faults in seven processes.
CASES = (
    (4, 1, ()), (4, 1, (0,)), (4, 1, (0,)), (4, 1, (2,)),
    (7, 2, (0,)), (7, 2, (0, 1)), (1, 0, ()),
)
MASKS = (0, 1, 8, 21, 42)
PHASES = 4
FALLBACK = 2


def faulty(case, phase, sender, receiver):
    """Estimate, candidate, flag, king proposal on this directed faulty port."""
    if case == 1 and phase == 0:
        support = 0 if receiver in (1, 2) else None
        return support, support, receiver == 1, receiver % 2
    if case == 2:
        return None, None, False, FALLBACK
    k = (case + 2 * phase + 3 * sender + receiver) % 5
    return (None if k == 4 else k % 3, None if k <= 1 else (k + 1) % 3,
            k in (1, 3), FALLBACK if k == 4 else k % 2)


def simulate(case, mask):
    n, budget, bad = CASES[case]
    estimates = [(mask >> i) & 1 for i in range(n)]
    latched = [None] * n
    for phase in range(PHASES):
        leader = phase % n
        wires = [[faulty(case, phase, p, q) for p in range(n)] for q in range(n)]

        def deliver(values, slot, q):
            return [values[p] if p == q or p not in bad else wires[q][p][slot]
                    for p in range(n)]

        received = [deliver(estimates, 0, q) for q in range(n)]
        candidates = [next((v for v, count in Counter(row).items()
                            if v is not None and count >= n - budget), None)
                      for row in received]
        echoes = [deliver(candidates, 1, q) for q in range(n)]
        votes, proposals = [], []
        for row in echoes:
            counts = Counter(v for v in row if v is not None)
            votes.append(any(count >= n - budget for count in counts.values()))
            proposals.append(counts.most_common(1)[0][0] if counts else FALLBACK)
        next_estimates = []
        for q in range(n):
            flags = deliver(votes, 2, q)
            king_value = deliver(proposals, 3, q)[leader]
            count = sum(flags)
            value = proposals[q] if count > budget else king_value
            event = value if count >= n - budget else None
            if latched[q] is None:
                latched[q] = event
            next_estimates.append(value)
            if q not in bad:
                yield [case, mask, phase, q, estimates[q], received[q], candidates[q],
                       echoes[q], votes[q], proposals[q], flags, king_value,
                       count, value, event, latched[q]]
        estimates = next_estimates


def compare(actual):
    expected = [row for c in range(len(CASES)) for mask in MASKS for row in simulate(c, mask)]
    if len(actual) != len(expected):
        raise ValueError(f'Expected {len(expected)} receiver rows, saw {len(actual)}')
    for index, (got, want) in enumerate(zip(actual, expected), 1):
        if json.dumps(got) != json.dumps(want):
            raise ValueError(f'Row {index}: got {got}, expected {want}')
    return len(expected)


def check_rejections(actual):
    """Each single-field change must break the comparison with the interpreter."""
    idx = next(i for i, row in enumerate(actual) if row[:4] == [1, 8, 0, 1])
    mutations = ((5, [0, 1, 0, 1]), (6, None), (7, [None] * 4), (8, False),
                 (9, 1), (10, [False] * 4), (11, 0), (12, 2), (13, 1),
                 (14, None), (15, None))
    for field, replacement in mutations:
        changed = actual.copy()
        changed[idx] = actual[idx].copy()
        if changed[idx][field] == replacement:
            raise AssertionError(f'Mutation of field {field} left the row unchanged')
        changed[idx][field] = replacement
        try:
            compare(changed)
        except ValueError:
            continue
        raise AssertionError(f'Accepted corrupted transcript field {field}')
    return len(mutations)


def check_reader_tables(root, actual):
    rows = []
    for phase in (0, 1):
        obs = [row for row in actual if row[:3] == [1, 8, phase]]
        if [row[3] for row in obs] != [1, 2, 3]:
            raise ValueError('Missing receiver in the reader example')
        cells = [f"{row[12]} / {row[15] if row[15] is not None else '—'}" for row in obs]
        rows.append([str(3 * (phase + 1)), *cells])
    reader = root / 'docs' / 'reader'
    key = 'byzantine-early-decision'
    questions = json.loads((reader / 'questions.json').read_text())
    question = next(q for q in questions if q['id'] == key)
    if question['table']['rows'] != rows:
        raise ValueError(f'Reader table disagrees with case 1, mask 8: {rows}')


def main():
    root = Path(__file__).resolve().parents[1]
    run = subprocess.run(['lake', 'env', 'lean', '--run', 'checks/ByzantineEarlyTrace.lean'],
                         cwd=root, text=True, capture_output=True, check=True)
    actual = [json.loads(row) for row in run.stdout.splitlines()]
    count = compare(actual)
    check_reader_tables(root, actual)
    rejected = check_rejections(actual)
    print(f'Byzantine early decision matched {len(CASES) * len(MASKS)} runs and {count} honest receiver rows.')
    print(f'Rejected {rejected} corrupted transcript fields and verified both reader tables.')


if __name__ == '__main__':
    main()
