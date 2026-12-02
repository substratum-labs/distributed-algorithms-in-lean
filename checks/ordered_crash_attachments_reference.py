"""Compare ordered repairs with directed last sends in a synchronous crash round."""

import itertools
import json
from functools import lru_cache
from pathlib import Path
import subprocess


def subsets(items):
    for size in range(len(items) + 1):
        yield from itertools.combinations(items, size)


@lru_cache(None)
def outcomes(labels, budget):
    """Each crashing sender independently chooses its last recipients."""
    present = tuple(i for i, label in enumerate(labels) if label)
    result = set()
    for crashing in subsets(present):
        if len(crashing) > budget:
            continue
        live = tuple(i for i in present if i not in crashing)
        base = sum(1 << i for i in live)
        for deliveries in itertools.product(tuple(subsets(live)), repeat=len(crashing)):
            masks = [base if i in live else 0 for i in range(len(labels))]
            for sender, recipients in zip(crashing, deliveries, strict=True):
                for receiver in recipients:
                    masks[receiver] |= 1 << sender
            result.add(tuple(masks))
    return tuple(sorted(result))


def rows(labels, masks):
    return frozenset(
        (i, labels[i], tuple((j, value) for j, value in enumerate(labels) if mask & (1 << j)))
        for i, mask in enumerate(masks) if mask
    )


def key(labels, masks):
    present = sum(bool(label) for label in labels)
    live = [i for i, mask in enumerate(masks) if mask]
    return (present - len(live), sum(live), sum(present - masks[i].bit_count() for i in live))


@lru_cache(None)
def descriptions(labels, budget):
    return {code: (key(labels, code), rows(labels, code)) for code in outcomes(labels, budget)}


def repairs(labels, budget, a, b):
    choices = descriptions(labels, budget)
    ka, ra = choices[a]
    kb, rb = choices[b]
    candidates = set()
    if a != b and ka <= kb:
        common = ra & rb
        for c, (kc, rc) in choices.items():
            if (kc < kb and common <= rc and len(rc - rb) <= 1 and len(rb - rc) <= 1
                    and len(rc) <= max(len(ra), len(rb))):
                candidates.add(c)
        assert candidates, (labels, budget, a, b)
    return ka, kb, candidates


def scenarios():
    for width in (1, 2, 3):
        for presence in range(1 << width):
            labels = tuple(1 + i % 2 if presence & (1 << i) else 0 for i in range(width))
            for budget in range(presence.bit_count() + 1):
                choices = outcomes(labels, budget)
                for a, b in itertools.product(choices, repeat=2):
                    yield labels, budget, a, b
    # The two disjoint survivor sets have equal size and equal index sum.
    for a, b in (((15, 0, 0, 15), (0, 15, 15, 0)), ((0, 15, 15, 0), (15, 0, 0, 15))):
        yield (1, 1, 1, 1), 2, a, b


def receiver_hears_only_itself(labels, parent, receiver):
    first = dict((i, (v, inbox)) for i, v, inbox in rows(labels, parent))
    extended = tuple(first.get(i) for i in range(len(parent)))
    observation = (receiver, first[receiver], ((receiver, first[receiver]),))
    return any(observation in rows(extended, next_round) for next_round in outcomes(extended, 1))



EXAMPLES = (
    ((7, 7, 7), (7, 0, 7)),
    ((7, 7, 0), (3, 7, 0)),
    ((7, 7, 0), (7, 0, 7)),
)


def example_rows():
    def inboxes(masks):
        return " / ".join("".join(str(i) for i in range(3) if mask & (1 << i)) or "–"
                          for mask in masks)

    result = []
    for a, b in EXAMPLES:
        ka, kb, candidates = repairs((1, 1, 1), 1, a, b)
        result.append([inboxes(a), inboxes(b), ",".join(map(str, ka)),
                       ",".join(map(str, kb)), str(len(candidates))])
    return result


def main():
    cases = list(scenarios())
    inp = "".join(json.dumps(case) + "\n" for case in cases)
    root = Path(__file__).resolve().parents[1]
    result = subprocess.run(["lake", "env", "lean", "--run", "checks/OrderedCrashAttachmentsTrace.lean"],
                            cwd=root, input=inp, stdout=subprocess.PIPE, text=True, check=True)
    directions = ties = witnesses = 0
    for case, answer in zip(cases, result.stdout.splitlines(), strict=True):
        labels, _, a, b = case
        ka, kb, candidates = repairs(*case)
        left, right, options = json.loads(answer)
        assert tuple(left) == ka and tuple(right) == kb, case
        seen = {tuple(c) for c in options}
        assert len(seen) == len(options) and seen == candidates, (case, seen ^ candidates)
        if a != b and ka <= kb:
            directions += 1
            ties += ka == kb
            witnesses += len(candidates)

    labels, a, b = (1, 1, 1), (7, 7, 0), (7, 0, 7)
    candidates = repairs(labels, 1, a, b)[2]
    assert receiver_hears_only_itself(labels, a, 0) and receiver_hears_only_itself(labels, b, 0)
    assert all(receiver_hears_only_itself(labels, c, 0) for c in candidates)
    assert not receiver_hears_only_itself(labels, (7, 7, 7), 0)
    assert ties > 0 and candidates
    print(f"Ordered crash attachments matched {len(cases)} pair cases, {directions} ordered pairs, "
          f"{ties} tied directions and {witnesses} eligible repairs.")


if __name__ == "__main__":
    main()
