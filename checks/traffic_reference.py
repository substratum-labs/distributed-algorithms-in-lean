"""Compare actual compiler prefix counts with a route-by-route line-graph model."""
import csv
import io
from pathlib import Path
import subprocess


def virtual_send(mode, source, destination, epoch):
    return mode == 0 or (mode == 2 and (source + 2 * destination + epoch) % 3 != 0)


def expected_run(n, bad, mode):
    """Walk each virtual route independently, then group its copies by physical port."""
    entries = envelopes = 0
    yield (n, bad, mode, 0, entries, envelopes)
    for epoch in range(3):
        traversals = [[] for _ in range(n - 1)]
        for source in range(n):
            for destination in range(n):
                if source == destination:
                    continue
                step = 1 if destination > source else -1
                held = virtual_send(mode, source, destination, epoch)
                for hop, sender in enumerate(range(source, destination, step)):
                    recipient = sender + step
                    if sender == bad:
                        # The designated predecessor can inject a matching tag even
                        # when its own virtual source has supplied no payload.
                        held = mode == 3
                    elif held:
                        traversals[hop].append((sender, recipient))
        for hop, copies in enumerate(traversals, 1):
            entries += len(copies)
            envelopes += len(set(copies))
            yield (n, bad, mode, epoch * (n - 1) + hop, entries, envelopes)


def main():
    expected = [row for n in (2, 3) for bad in range(-1, n) for mode in range(4)
                for row in expected_run(n, bad, mode)]
    root = Path(__file__).resolve().parents[1]
    result = subprocess.run(
        ['lake', 'env', 'lean', '--run', 'checks/WindowTrafficTrace.lean'],
        cwd=root, check=True, text=True, stdout=subprocess.PIPE, timeout=180,
    )
    actual = [tuple(map(int, fields)) for fields in csv.reader(io.StringIO(result.stdout))]
    if len(actual) != len(expected):
        raise ValueError(f'Expected {len(expected)} prefix rows, received {len(actual)}')
    for observed, reference in zip(actual, expected):
        if observed != reference:
            raise ValueError(f'Physical traffic mismatch: observed {observed}, expected {reference}')
    print(f'28 line-graph runs, {len(actual)} physical prefixes: all honest entry and envelope counts agree.')


if __name__ == '__main__':
    main()
