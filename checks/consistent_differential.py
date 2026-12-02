"""Independent finite state reference; compare every boundary with Lean's traces."""
import ast
import subprocess


def reference(mask, echoes, release):
    good = {1, 2, 3}
    done, accepted = set(), set()
    seen = {q: set() for q in good}
    result = []
    for t in range(2, 9):
        out = ({q for q in good if mask & (1 << (q - 1))} if t == 2 else
               {q for q in good - done if len(seen[q]) >= 2}) - done
        done |= out
        for q in good:
            seen[q] |= out
            if t >= release and echoes & (1 << (q - 1)):
                seen[q].add(0)
            if len(seen[q]) >= 3:
                accepted.add(q)
        result.append(([int(q in accepted) for q in sorted(good)], len(done) * 3))
    return result

text = subprocess.check_output(['lake', 'env', 'lean', 'checks/ConsistentDifferential.lean'], text=True)
rows = ast.literal_eval(text.strip())
expected = [reference(a, b, d) for a in range(8) for b in range(8) for d in range(2, 6)]
assert rows == expected
print(f'{len(rows)} schedules: all acceptance and physical-cost prefixes match')
