"""Compare the two voting rounds and their silent suffix against the Lean execution."""
import itertools
import json
import subprocess
from pathlib import Path


def cases():
    for n in (1, 2, 3):
        # Every vote vector, coordinator and joint crash timing. Mix empty,
        # partial and full crash fragments, including asymmetric partial sends.
        all_ports = (1 << (n * n)) - 1
        for leader, votes, crashes in itertools.product(range(n), range(1 << n), range(4 ** n)):
            for mask in sorted({0, all_ports, (0x52 ^ (19 * crashes + votes)) & all_ports}):
                yield (n, leader, votes, crashes, mask)
    # Four sites make a split broadcast to two surviving peers visible while
    # another participant crashes during the vote round.
    for leader, votes, crashes, mask in itertools.product(
        range(4), (0, 3, 7, 13, 15), (0, 2, 6, 9, 24, 36, 66, 144), (0, 0x6996, 0xFFFF)
    ):
        yield (4, leader, votes, crashes, mask)


def replay(case):
    n, leader, yes_mask, crash_codes, fragments = case
    # Crash digits are wire-round numbers, zero denotes a permanent survivor.
    crash = [(crash_codes // 4 ** p) % 4 for p in range(n)]
    votes = [1 + ((yes_mask >> p) & 1) for p in range(n)]
    decisions = [0] * n
    sent = 0
    result = []
    for wire_round in range(1, 5):
        if wire_round == 1:
            offers = [(p, leader, votes[p]) for p in range(n) if p != leader]
        elif wire_round == 2 and decisions[leader]:
            offers = [(leader, p, decisions[leader]) for p in range(n) if p != leader]
        else:
            offers = []

        packets = [0] * (n * n)
        for src, dst, value in offers:
            port = src * n + dst
            if crash[src] == 0 or wire_round < crash[src] or (
                wire_round == crash[src] and fragments & (1 << port)
            ):
                packets[port] = value
        result.append([decisions.copy(), packets, sent])
        sent += sum(value != 0 for value in packets)
        for p in range(n):
            if crash[p] and crash[p] <= wire_round:
                continue
            if wire_round == 1:
                if p == leader:
                    received = [packets[peer * n + p] for peer in range(n) if peer != p]
                    decisions[p] = 2 if votes[p] == 2 and all(v == 2 for v in received) else 1
                elif votes[p] == 1:
                    decisions[p] = 1
            if wire_round == 2 and not decisions[p]:
                decisions[p] = packets[leader * n + p]
    return result


def check_reader(trace):
    # The worked example uses a four-process partial broadcast.
    n = 4
    rows = []
    for t, (decisions, packets, total) in enumerate(trace):
        states = ', '.join(('–', 'A', 'C')[d] for d in decisions)
        ports = ', '.join(f'{i // n}→{i % n}' for i, value in enumerate(packets) if value)
        rows.append([str(t), states, ports or '∅', str(total)])
    questions = json.loads(Path('docs/reader/questions.json').read_text())
    question = next(q for q in questions if q['id'] == 'two-phase-commit')
    assert question['table']['rows'] == rows


def check():
    fixtures = list(cases())
    fixtures.append((4, 2, 15, 99, (1 << 14) | (1 << 8) | (1 << 11)))
    request = ''.join(json.dumps(case) + '\n' for case in fixtures)
    process = subprocess.run(
        ['lake', 'env', 'lean', '--run', 'checks/TwoPhaseCommitTrace.lean'],
        input=request, text=True, stdout=subprocess.PIPE, check=True,
    )
    actual = process.stdout.splitlines()
    assert len(actual) == len(fixtures), (len(actual), len(fixtures))
    total_sends = 0
    for case, line in zip(fixtures, actual):
        expected = replay(case)
        observed = json.loads(line)
        assert observed == expected, (case, observed, expected)
        total_sends += expected[-1][-1]
    check_reader(json.loads(actual[-1]))
    # Coordinator commits at boundary one and then stops. Its send to site
    # one succeeds, while site two waits forever in the protocol's silent tail.
    split = replay((3, 0, 7, 2, 1 << 1))
    assert split[1][0] == [2, 0, 0] and split[-1] == [[2, 2, 0], [0] * 9, 3]
    failed_yes = replay((2, 0, 3, 2, 0))
    failed_no = replay((2, 0, 2, 2, 0))
    assert failed_yes[-1][0] == [2, 0] and failed_no[-1][0] == [1, 0]
    assert all(a[0][1] == b[0][1] and a[1][1] == b[1][1] for a, b in zip(failed_yes, failed_no))
    print(f'TwoPhaseCommit matched {len(fixtures)} executions, {len(fixtures) * 4} boundaries '
          f'and {total_sends} actual sends.')


if __name__ == '__main__':
    check()
