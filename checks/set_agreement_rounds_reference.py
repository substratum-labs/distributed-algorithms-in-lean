"""Compare Lean's full-information round with explicit directed message delivery."""

import itertools
import json
import subprocess


def scenarios():
    for n in (1, 2, 3):
        for status in itertools.product(range(3), repeat=n):
            # 0 was stopped, 1 crashes in this round, 2 survives.
            live = [p for p in range(n) if status[p] == 2]
            crashes = [p for p in range(n) if status[p] == 1]
            destinations = list(itertools.product(crashes, live))
            for choices in itertools.product((False, True), repeat=len(destinations)):
                mask = sum(1 << (u * n + v) for (u, v), on in zip(destinations, choices) if on)
                for labels in (list(range(n)), [2] * n):
                    old = [labels[p] if status[p] else None for p in range(n)]
                    after = sum(1 << p for p in live)
                    yield [old, after, mask]
                    # Irrelevant slots, including dead and self slots, must not affect views.
                    ignored = sum(1 << (u*n + v) for u in range(n) for v in range(n)
                                  if (u, v) not in destinations)
                    yield [old, after, mask | ignored]
    yield [[3, 5, 7, 11, None], 12, 260]


def transition(case):
    old, after, fragments = case
    n = len(old)
    inbox = [[None] * n if after & (1 << p) else None for p in range(n)]
    for sender, state in enumerate(old):
        if state is None:
            continue
        for q in range(n):
            if inbox[q] is None:
                continue
            if after & (1 << sender) or fragments & (1 << (sender*n + q)):
                inbox[q][sender] = state
    return inbox


def intersection_checks():
    # Construct the carrier from complete wire executions, independently of
    # any algebraic criterion used in the formal intersection proof.
    parents = list(itertools.product((None, 0, 1), repeat=3))
    images = {}
    for parent in parents:
        active = {i for i, x in enumerate(parent) if x is not None}
        for budget in range(4):
            reachable = set()
            for count in range(min(budget, len(active)) + 1):
                for failed in itertools.combinations(active, count):
                    live = active.difference(failed)
                    after = sum(1 << p for p in live)
                    links = list(itertools.product(failed, live))
                    for bits in itertools.product((False, True), repeat=len(links)):
                        fragments = sum(1 << (u * 3 + v) for (u, v), on in zip(links, bits) if on)
                        obs = transition([parent, after, fragments])
                        reachable.add(tuple(None if row is None else tuple(row) for row in obs))
            images[parent, budget] = reachable
    checks = strict = 0
    for size in (2, 3):
        for family in itertools.combinations(parents, size):
            common = tuple(row[0] if all(x == row[0] for x in row) else None
                           for row in zip(*family))
            loss = max(sum(x is not None for x in p) for p in family) - sum(
                x is not None for x in common)
            for budget in range(loss, 4):
                shared = set.intersection(*(images[p, budget] for p in family))
                assert shared == images[common, budget - loss], (family, budget)
                strict += shared != images[common, budget]
                checks += 1
    assert strict > 0
    return checks, strict


def main():
    checks, strict = intersection_checks()
    print(f'Crash-round intersections matched {checks} family/budget choices; '
          f'{strict} changed when the codimension charge was omitted.')
    cases = list(scenarios())
    data = ''.join(json.dumps(case) + '\n' for case in cases)
    lean = subprocess.run(['lake', 'env', 'lean', '--run', 'checks/SetAgreementRoundsTrace.lean'],
                          input=data, text=True, capture_output=True)
    if lean.returncode:
        raise RuntimeError(lean.stdout[-2000:] + lean.stderr[-2000:])
    rows = [json.loads(line) for line in lean.stdout.splitlines() if line.strip()]
    assert len(rows) == len(cases), (len(rows), len(cases))
    for case, actual in zip(cases, rows):
        assert actual == transition(case), (case, actual, transition(case))
    assert rows[-1] == [None, None, [3, None, 7, 11, None], [None, 5, 7, 11, None], None]
    print(f'Set agreement round views matched {len(cases)} transitions and '
          f'{sum(len(case[0]) for case in cases)} process observations.')


if __name__ == '__main__':
    main()
