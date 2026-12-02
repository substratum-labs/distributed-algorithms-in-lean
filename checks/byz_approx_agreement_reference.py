"""Replay the initial broadcasts, then deliver named EIG records round by round."""
from collections import Counter
from itertools import permutations
import json
import subprocess


def payload(code):
    return [[], [None], [90, 90], [-90], [90], [25]][code % 6]


def receive(slot):
    return slot[0] if len(slot) == 1 and slot[0] is not None else -40


def observations(n, f, faults, seed):
    names = range(n)
    honest = [p for p in names if (p + (0 if seed < 2 else seed)) % n < n - faults]
    inputs = [10*p if seed < 2 else (p+seed) % 3 for p in names]
    initial = []
    for q in names:
        row = []
        for origin in names:
            if origin in honest:
                row.append(inputs[origin])
            elif seed == 0:
                row.append(25)
            elif seed == 1:
                row.append([-90, 90][q % 2])
            else:
                row.append(receive(payload(seed + origin + q)))
        initial.append(row)
    resolved = [[] for _ in names]
    for origin in names:
        level = [{(): initial[q][origin]} for q in names]
        for depth in range(f + 1):
            inbox = [{} for _ in names]
            for path in permutations(names, depth + 1):
                sender = path[-1]
                prefix = path[:-1]
                for q in names:
                    if sender in honest:
                        value = level[sender][prefix]
                    else:
                        value = receive(payload(seed + origin + depth + 2*q + sender + sum(prefix)))
                    inbox[q][path] = value
            level = inbox
        for q in honest:
            votes = level[q]
            for depth in reversed(range(f+1)):
                parents = {}
                for prefix in permutations(names, depth):
                    counts = Counter(votes[prefix+(p,)] for p in names if p not in prefix)
                    winner, count = counts.most_common(1)[0]
                    parents[prefix] = winner if 2*count > n-depth else -40
                votes = parents
            resolved[q].append(votes[()])
    for q in honest:
        result = sorted(resolved[q], reverse=True)[max(n//2, 1)-1]
        yield {'case': [n,f,faults,seed], 'q': q, 'initial': initial[q], 'resolved': resolved[q],
               'decision': result, 'observe': [None]*(f+2) + [result]*2}


def reader_rows(rows):
    return [[str(r['q']), str(r['initial'][-1]), str(r['resolved'][-1]),
             str(r['observe'][3])] for r in rows if r['case'] == [5,1,1,1]]


def lean_trace():
    output = subprocess.check_output(['lake','env','lean','--run',
                                      'checks/ByzApproxAgreementTrace.lean'], text=True)
    return [json.loads(line) for line in output.splitlines()]


def compare():
    cases = [(n,f,faults,seed) for n,f,faults in
             [(1,0,0),(2,0,0),(3,0,0),(4,1,0),(4,1,1),(5,1,1),(6,1,1)] for seed in range(8)]
    expected = [row for case in cases for row in observations(*case)]
    rows = lean_trace()
    assert len(rows) == len(expected)
    for actual, predicted in zip(rows, expected):
        assert actual == predicted, (actual, predicted)
    worked = [row for row in rows if row['case']==[5,1,1,1]]
    assert len({sorted(r['initial'], reverse=True)[1] for r in worked}) > 1
    assert len({r['decision'] for r in worked}) == 1
    odd = next(r for r in rows if r['case']==[5,1,1,0])
    assert odd['decision']==25 and sorted(odd['resolved'])[2]==20
    assert odd['decision'] not in [0,10,20,30]
    print(f'ByzApproxAgreement matched {len(cases)} executions, {len(rows)} honest observations '
          f'and {sum(len(r["resolved"]) for r in rows)} named EIG results.')


if __name__ == '__main__':
    compare()
