"""Compare weak-validity premises and observer events across the three-block lift."""
import subprocess

from population_reference import simulate


def mask(bits):
    return sum(int(value) << i for i, value in enumerate(bits))


def observation(representative, t, state):
    if t < representative + 1:
        return 0
    return 2 if state % 2 == 0 else 1


def expected_rows():
    for n in (3, 4, 5, 6, 7):
        for seed in range(8):
            inputs = [bool(seed & (1 << (p % 3))) for p in range(n)]
            for bad in range(4):
                honest = [p % 3 != bad for p in range(n)]
                for t, states in enumerate(simulate(n, seed, bad)):
                    original = [observation(b, t, states[b]) for b in range(3)]
                    compiled = [observation(b, t, states[n + b]) for b in range(3)]
                    assert all(original[b] == compiled[b] for b in range(3) if b != bad)
                    yield (n, seed, bad, t), [
                        mask(honest), mask(inputs), honest.count(False),
                        int(all(honest)), int(not any(inputs)), int(all(inputs)),
                        *original, *compiled,
                    ]


def main():
    output = subprocess.check_output([
        "lake", "env", "lean", "--run", "checks/ByzantinePopulationDifferential.lean", "--weak"
    ], text=True)
    expected = dict(expected_rows())
    # With five identities, a faulty block 0 owns both 0 and 3. Its two
    # representative observations are independently simulated and may differ.
    split = expected[(5, 7, 0, 1)]
    assert split[:6] == [22, 31, 2, 0, 0, 1]
    assert (split[6], split[9]) == (1, 2)  # false in the original, true in the block
    count = len(expected)
    for line in output.splitlines():
        fields = list(map(int, line.split(",")))
        key = tuple(fields[:4])
        assert fields[4:] == expected.pop(key), (key, fields[4:])
    assert not expected, list(expected)[:1]
    print(f"{count // 4} block runs, {count} boundaries, "
          f"{6 * count} original and compiled representative observations matched.")


if __name__ == "__main__":
    main()
