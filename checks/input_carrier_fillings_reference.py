"""Compare varying-input carriers using named observations of complete crash paths."""

from itertools import product

from iterated_crash_fillings_reference import homology, lean_images
from iterated_crash_overlap_reference import faces

# Empty coordinates represent absent processes in the auxiliary gluing argument.
OPTIONS = ((), (1,), (2,), (1, 2))
SCHEDULES = ((0,), (1,), (2,), (0, 0), (0, 1), (1, 0), (1, 1))
EXAMPLES = (
    (((1,), (1,), (1,)), (0,)),
    (((1, 2),) * 3, (0,)),
    (((1, 2),) * 3, (1,)),
)


def carrier(options, schedule, image):
    parents = product(*(allowed or (0,) for allowed in options))
    return set().union(*(image(parent, schedule) for parent in parents))


def example_rows(image=faces):
    rows = []
    for options, schedule in EXAMPLES:
        supported = carrier(options, schedule, image)
        rows.append([str(len(options[0])), str(schedule[0]),
                     str(sum(len(d) == 1 for d in supported)),
                     str(sum(len(d) == 2 for d in supported)), str(homology(supported)[1])])
    return rows


def sample_from_lean(cases):
    observations = dict(zip(cases, lean_images(cases), strict=True))
    return lambda parent, schedule: observations[parent, schedule]


def main():
    cases = list(product(product(range(3), repeat=3), SCHEDULES))
    observed = sample_from_lean(cases)
    for parent, schedule in cases:
        assert observed(parent, schedule) == faces(parent, schedule), (parent, schedule)

    carriers = {}
    count = fills = splits = inclusions = 0
    for options, schedule in product(product(OPTIONS, repeat=3), SCHEDULES):
        supported = carrier(options, schedule, observed)
        assert supported == carrier(options, schedule, faces)
        carriers[options, schedule] = supported
        count += len(supported)
        ranks = homology(supported)
        for size in range(len(ranks)):
            if size <= min(schedule) and size + sum(schedule) < sum(map(bool, options)):
                assert ranks[size] == 0
                fills += 1

    for (options, schedule), supported in carriers.items():
        for p, allowed in enumerate(options):
            if allowed != (1, 2):
                continue
            def with_choice(choice):
                return options[:p] + (choice,) + options[p + 1:]

            a, b = (carriers[with_choice((v,)), schedule] for v in allowed)
            assert a | b == supported
            inclusions += 2
            if schedule[0] > 0:
                smaller = (schedule[0] - 1, *schedule[1:])
                assert a & b == carriers[with_choice(()), smaller]
                splits += 1
            else:
                assert a & b == {frozenset()}

    rows = example_rows(observed)
    assert rows == example_rows() and [r[-1] for r in rows] == ['0', '7', '0']
    # With no failures two different assignments give separate complete observations.
    p, q = (1, 1, 1), (2, 2, 2)
    def vertex_from(parent, process):
        vertices = {v for cell in observed(parent, (0,)) for v in cell if v[0] == process}
        vertex, = vertices
        return vertex

    left = vertex_from(p, 0)
    right = vertex_from(q, 1)
    assert frozenset((left, right)) not in carriers[((1, 2),) * 3, (0,)]
    print(f'Input carrier fillings matched {len(carriers)} carriers and {count} labeled faces. '
          f'Checked {fills} augmented ranks in the proved range, {inclusions} inclusions '
          f'and {splits} first-budget overlap identities.')


if __name__ == '__main__':
    main()
