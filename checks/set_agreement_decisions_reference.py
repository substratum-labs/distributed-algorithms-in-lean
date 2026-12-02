"""Compare survivor history decoding with directed, round-by-round packet delivery."""

import itertools
import json
import subprocess


def run(case):
    values, stops, masks = case
    n = len(values)
    states = list(values)
    first = [None] * n
    rows = []
    for t in range(len(masks) + 1):
        live = [p for p in range(n) if stops[p] is None or t <= stops[p]]
        row = [None] * n
        for p in live:
            event = (states[p] + t) % 7 if (p + t) % 3 == 0 else None
            if first[p] is None:
                first[p] = event
            row[p] = [states[p], event, first[p]]
        rows.append(row)
        if t == len(masks):
            break
        inbox = [0] * n
        for sender in live:
            for dest in live:
                if stops[dest] == t:
                    continue
                bit = 1 << (sender * n + dest)
                if sender != dest and stops[sender] == t and not masks[t] & bit:
                    continue
                if (states[sender] + sender + 2 * dest + t) % 4:
                    msg = (states[sender] + 3 * sender + 5 * dest + t) % 17
                    inbox[dest] += (sender + 1) * (msg + 1)
        for dest in live:
            if stops[dest] != t:
                states[dest] = (2 * states[dest] + dest + t + inbox[dest]) % 23
    return rows


def scenarios():
    yield [[3, 5, 7], [0, None, None], [2, 0, 0]]
    yield [[1, 1, 2, 3, 4], [0, 1, None, None, 3], [12, 128, 0]]
    for n in (1, 2, 3):
        values = [2 + 3 * p for p in range(n)]
        for stops in itertools.product((None, 0, 1, 2), repeat=n):
            links = [(t, s, d) for s, t in enumerate(stops) if t is not None
                     for d, last in enumerate(stops) if last is None or last > t]
            for flags in itertools.product((False, True), repeat=len(links)):
                masks = [0, 0, 0]
                for on, (t, s, d) in zip(flags, links):
                    if on:
                        masks[t] |= 1 << (s * n + d)
                yield [values, list(stops), masks]


def parity_checks():
    # Barycentric subdivision of a filled triangle. A small vertex is a
    # nonempty original face. Its assigned colour must belong to that face.
    faces = [tuple(i for i in range(3) if bits >> i & 1) for bits in range(1, 8)]
    cells = [tuple(tuple(sorted(perm[:i])) for i in (1, 2, 3))
             for perm in itertools.permutations(range(3))]
    def boundary(triangles):
        odd = set()
        for triangle in triangles:
            for edge in itertools.combinations(triangle, 2):
                odd.symmetric_difference_update([edge])
        return odd
    outer = {(a, b) for a, b in itertools.permutations(faces, 2)
             if len(a) == 1 and len(b) == 2 and set(a) < set(b)}
    assert boundary(cells) == outer and boundary(cells[:-1]) != outer
    checked = 0
    missing_triangle_matters = False
    for palette in itertools.product(*faces):
        colors = dict(zip(faces, palette))
        rainbow = [cell for cell in cells if len({colors[v] for v in cell}) == 3]
        assert len(rainbow) % 2 == 1
        missing_triangle_matters |= rainbow == [cells[-1]]
        checked += 1
    assert missing_triangle_matters
    # A constant coloring has no rainbow cell and fails the singleton carriers.
    assert any(0 not in face for face in faces)
    # Collapsing two source vertices produces two equal colored edges. They
    # cancel in mod 2. Deduplicating after projection would invent an edge.
    images = (0, 0, 1)
    projected = [tuple(sorted(pair)) for pair in itertools.combinations(images, 2)
                 if len(set(pair)) == 2]
    assert projected == [(0, 1), (0, 1)] and len(projected) % 2 == 0
    return checked



def check_witnesses():
    directed = [[3, 5, 7], [0, None, None], [2, 0, 0]]
    base = run(directed)
    # Reversing the direction of the last partial send changes both local states.
    swapped = run([directed[0], directed[1], [4, 0, 0]])
    assert base[1][1][0] != swapped[1][1][0]
    assert base[1][2][0] != swapped[1][2][0]
    # The crashed sender has no vertex at 1. Survivor 2 recalls a decision
    # through two later silent boundaries, and process 1 first decides at 2.
    assert base[1][0] is None and base[1][2] == [18, 5, 5]
    assert base[3][2] == [4, None, 5] and base[2][1] == [7, 2, 2]
    # With only its self port, value 3 sends; value 4 intentionally stays silent.
    assert run([[3], [None], [0]])[1][0][0] == 10
    assert run([[4], [None], [0]])[1][0][0] == 8


def main():
    check_witnesses()
    cases = list(scenarios())
    proc = subprocess.run(["lake", "env", "lean", "--run", "checks/SetAgreementDecisionsTrace.lean"],
                          input="".join(json.dumps(case) + "\n" for case in cases),
                          text=True, capture_output=True, check=True)
    actual = [json.loads(line) for line in proc.stdout.splitlines()]
    assert len(actual) == len(cases)
    rows = 0
    for case, observed in zip(cases, actual):
        expected = run(case)
        assert observed == expected, (case, observed, expected)
        rows += sum(len(row) for row in expected)
    print(f"Set agreement decision histories matched {len(cases)} executions and {rows} observer slots.")
    print(f"Sperner parity checked {parity_checks()} carried triangle labelings and a broken boundary.")


if __name__ == "__main__":
    main()
