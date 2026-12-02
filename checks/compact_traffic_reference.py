"""Compare both encodings on the same independently simulated physical sends."""
import csv
import io
from itertools import product
from pathlib import Path
import subprocess

from encoded_traffic_reference import envelope, field, port_events


def compact_frame(reports, w, v):
    bits = []
    for source, dest, route, payload in reports:
        bits.extend((field(source, w), field(dest, w), field(route, v)))
        bits.extend("1" + str(bit) for bit in payload)
        bits.append("0")
    return "".join(bits)


def packet_text(reports):
    return ";".join(
        f"{s}/{d}/{i}/" + "".join(map(str, payload)) for s, d, i, payload in reports
    ) or "-"


def rows(n, f, bad, mode):
    """Reconstruct ordered packet lists, then charge each encoding at every port."""
    w, v = (n - 1).bit_length(), (2 * f).bit_length()
    old_total = new_total = 0
    for rho, ports in port_events(n, f, bad, mode):
        frames = []
        for p, q, reports in ports:
            old = envelope(reports, w, v)
            new = compact_frame(reports, w, v)
            assert len(old) - len(new) == len(reports) + int(bool(reports))
            old_total += len(old)
            new_total += len(new)
            frames.append((p, q, old or "-", new or "-", packet_text(reports)))
        for p, q, old, new, packets in frames:
            yield (n, f, bad, mode, rho, p, q, old, new, packets, packets, old_total, new_total)


def compare(output):
    runs = list(product((2, 3), (0, 1), (-1, 0), range(4)))
    expected = [row for case in runs for row in rows(*case)]
    actual = list(csv.reader(io.StringIO(output)))
    if len(actual) != len(expected):
        raise ValueError(f"Expected {len(expected)} port rows, received {len(actual)}")
    for got, want in zip(actual, expected):
        if got != list(map(str, want)):
            raise ValueError(f"Framing mismatch: expected {want}, received {got}")
    return len(runs), len(expected)


if __name__ == "__main__":
    root = Path(__file__).resolve().parents[1]
    output = subprocess.check_output(
        ["lake", "env", "lean", "--run", "checks/EncodedTrafficTrace.lean", "compact"],
        text=True, cwd=root, timeout=180,
    )
    runs, count = compare(output)
    print(f"Both frames, decoded packets and prefix totals matched on {runs} runs and {count} physical port rows.")
