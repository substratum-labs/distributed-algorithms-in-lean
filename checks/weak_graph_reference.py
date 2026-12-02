"""Compare sheet-local states and both graph projections across a step in the inputs."""
from functools import cache
import subprocess

from connectivity_reference import FAMILIES, advance, edge, send


def cover_sender(roles, sheet, sender, receiver):
    if roles[sender] == "D" and roles[receiver] == "A":
        return sheet - 1
    if roles[sender] == "A" and roles[receiver] == "D":
        return sheet + 1
    return sheet


def observation(p, t, state):
    if t < p % 3 + 1:
        return 0
    return 2 if state % 2 == 0 else 1


def evaluator(roles, seed):
    ids = range(len(roles))

    @cache
    def cover(t, sheet, q):
        if t == 0:
            return 10*q + (7 if sheet >= 0 else 2)
        incoming = []
        for p in ids:
            message = None
            if p == q or edge(roles, seed, p, q):
                src = cover_sender(roles, sheet, p, q)
                message = send(seed, p, q, t-1, cover(t-1, src, p))
            incoming.append(message)
        return advance(q, t-1, cover(t-1, sheet, q), incoming)

    def scenario(sheet, seam):
        sheets = [sheet + int(seam and role == "A") for role in roles]
        good = [role != ("C" if seam else "D") for role in roles]
        inputs = [i >= 0 for i in sheets]
        facts = [good.count(False), int(all(good)), int(not any(inputs)), int(all(inputs))]

        @cache
        def ordinary(t, q, poison):
            if t == 0:
                return 10*q + (7 if inputs[q] else 2)
            received = []
            for p in ids:
                if p == q or good[p]:
                    packet = send(seed, p, q, t-1, ordinary(t-1, p, poison))
                elif poison and not edge(roles, seed, p, q):
                    packet = 99999 + 100*(t-1) + 10*p + q
                else:
                    src = cover_sender(roles, sheets[q], p, q)
                    packet = send(seed, p, q, t-1, cover(t-1, src, p))
                received.append(packet if p == q or edge(roles, seed, p, q) else None)
            return advance(q, t-1, ordinary(t-1, q, poison), received)

        for t in range(4):
            fields = list(facts)
            for p in ids:
                ref = cover(t, sheets[p], p)
                local = ordinary(t, p, False)
                hostile = ordinary(t, p, True)
                assert local == hostile
                assert not good[p] or ref == local
                fields.extend([ref, local, hostile, observation(p, t, ref),
                               observation(p, t, local), observation(p, t, hostile)])
            yield t, fields
    return scenario


def expected_rows():
    for family, roles in enumerate(FAMILIES):
        for seed in (0, 1, 3):
            model = evaluator(roles, seed)
            for sheet in (-4, -1, 0, 1, 4):
                for seam in (False, True):
                    for t, fields in model(sheet, seam):
                        yield (family, seed, sheet, int(seam), t), fields


def main():
    expected = dict(expected_rows())
    assert expected[(0, 0, -1, 1, 1)][:4] == [1, 0, 0, 0]
    assert expected[(3, 0, -4, 0, 2)][:4] == [0, 1, 1, 0]
    assert expected[(3, 0, 4, 0, 2)][:4] == [0, 1, 0, 1]
    output = subprocess.check_output(
        ["lake", "env", "lean", "--run", "checks/ByzantineConnectivityDifferential.lean", "--weak"],
        text=True,
    )
    boundaries = len(expected)
    samples = 0
    for line in output.splitlines():
        row = list(map(int, line.split(",")))
        key = tuple(row[:5])
        assert row[5:] == expected.pop(key), key
        samples += len(FAMILIES[key[0]])
    assert not expected
    print(f"{boundaries} projected boundaries, {3*samples} states and {3*samples} observations matched.")


if __name__ == "__main__":
    main()
