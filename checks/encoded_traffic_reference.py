"""Check each encoded physical port against an independent line-graph interpreter."""
import csv
import io
from itertools import product
from pathlib import Path
import subprocess


def field(value, width):
    if value >= 1 << width:
        raise ValueError(f"{value} does not fit in {width} bits")
    return "".join(str((value >> offset) & 1) for offset in range(width))


def envelope(reports, node_width, route_width):
    words = []
    for source, destination, route, payload in reports:
        tags = field(source, node_width) + field(destination, node_width) + field(route, route_width)
        body = "".join("1" + str(bit) for bit in payload) + "0"
        words.append("1" + tags + body)
    return "".join(words) + "0" if words else ""


def port_events(n, f, bad, mode):
    """Reconstruct ordered report lists for each physical directed port and round."""
    ports = [(p, q) for p in range(n) for q in range(n) if p != q]
    for epoch in range(2):
        hops = [{} for _ in range(n - 1)]
        for source, dest in ports:
            step = 1 if dest > source else -1
            for route in range(2 * f + 1):
                payload = None
                if mode == 1:
                    payload = []
                elif mode == 2:
                    payload = [source % 2, dest % 2, epoch % 2]
                for k, sender in enumerate(range(source, dest, step)):
                    if sender == bad:
                        # The first matching injected report wins on this route.
                        payload = [1] * 9 if mode == 3 else None
                    elif payload is not None:
                        port = sender, sender + step
                        hops[k].setdefault(port, []).append((source, dest, route, payload))
        for k, outgoing in enumerate(hops):
            rho = epoch * (n - 1) + k
            yield rho, [(p, q, sorted(outgoing.get((p, q), []))) for p, q in ports]


def port_rows(n, f, bad, mode):
    total = 0
    for rho, ports in port_events(n, f, bad, mode):
        frames = [envelope(reports, (n - 1).bit_length(), (2 * f).bit_length())
                  for _, _, reports in ports]
        total += sum(map(len, frames))
        for (p, q, _), frame in zip(ports, frames):
            yield (n, f, bad, mode, rho, p, q, frame or "-", total)


def compare(output):
    runs = list(product((2, 3), (0, 1), (-1, 0), range(4)))
    expected = [row for case in runs for row in port_rows(*case)]
    actual = list(csv.reader(io.StringIO(output)))
    if len(actual) != len(expected):
        raise ValueError(f"Expected {len(expected)} port rows, received {len(actual)}")
    for row, reference in zip(actual, expected):
        if row != list(map(str, reference)):
            raise ValueError(f"Encoded port mismatch: expected {reference}, observed {row}")
    return len(runs), len(expected)


def main():
    result = subprocess.run(
        ["lake", "env", "lean", "--run", "checks/EncodedTrafficTrace.lean"],
        cwd=Path(__file__).resolve().parents[1], check=True, stdout=subprocess.PIPE,
        text=True, timeout=180,
    )
    runs, rows = compare(result.stdout)
    print(f"Encoded compiler traffic matched on {runs} runs and {rows} physical port rows.")


if __name__ == "__main__":
    main()
