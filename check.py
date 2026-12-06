"""Bounded counterexample checks for the hand proof, using only the standard library."""

from collections import Counter
from itertools import combinations, product
from math import comb, isqrt
from random import Random
from sys import version
from time import perf_counter
import tracemalloc


def dot(u, x):
    return (u & x).bit_count() & 1


def walsh(values):
    transformed = list(values)
    width = 1
    while width < len(transformed):
        for start in range(0, len(transformed), 2 * width):
            for left in range(start, start + width):
                right = left + width
                a, b = transformed[left], transformed[right]
                transformed[left], transformed[right] = a + b, a - b
        width *= 2
    return transformed


def fourier(values):
    scale = pow(len(values), -1, 3)
    return [((value * scale + 1) % 3) - 1 for value in walsh(values)]


def check_fourier_and_pairs(values, normals):
    size = len(values)
    dimension = size.bit_length() - 1
    assert values[0] == 0 and all(values[1:])
    spectrum = fourier(values)
    assert [value % 3 for value in walsh(spectrum)] == values
    support = [u for u in range(size) if spectrum[u]]
    n = len(support)
    positive = sum(spectrum[u] == 1 for u in support)
    negative = n - positive
    residue = (-1) ** dimension
    assert n % 3 == (1 - residue) % 3 and (positive - negative) % 3 == 0

    pairs, opposite = [0] * size, [0] * size
    for u, v in combinations(support, 2):
        pairs[u ^ v] += 1
        opposite[u ^ v] += spectrum[u] != spectrum[v]
    assert sum(pairs) == comb(n, 2) and sum(opposite) == positive * negative
    assert all(pairs[1:])
    assert all((m - 2 * o - residue) % 3 == 0 for m, o in zip(pairs[1:], opposite[1:]))
    if dimension % 2:
        assert 2 * (size - 1) <= comb(n, 2) + positive * negative
    else:
        assert all(o <= 2 * (m - 1) for m, o in zip(pairs[1:], opposite[1:]))

    unsigned_walsh = walsh([int(a != 0) for a in spectrum])
    pair_walsh = walsh(pairs)
    assert all(w * w == n + 2 * counts for w, counts in zip(unsigned_walsh, pair_walsh))

    cancellations = 0
    for normal in normals:
        pivot = normal & -normal
        representatives = [u for u in range(size) if not u & pivot]
        arguments = [x ^ (pivot * dot(x, normal)) for x in representatives]
        restricted_values = [values[x] for x in arguments]
        assert restricted_values[0] == 0 and all(restricted_values[1:])
        restricted_spectrum = fourier(restricted_values)
        assert [a % 3 for a in restricted_spectrum] == [
            (spectrum[u] + spectrum[u ^ normal]) % 3 for u in representatives
        ]
        assert sum(a != 0 for a in restricted_spectrum) == n - pairs[normal] - opposite[normal]
        cancellations += opposite[normal]
    return n, cancellations


def multiply_f4(a, b):
    # Bit order 1, t, with t^2 = t + 1.
    constant_term = a if b & 1 else 0
    linear_term = a << 1 if b & 2 else 0
    value = constant_term ^ linear_term
    return value ^ 0b111 if value & 0b100 else value


def trace_f4(a):
    return a ^ multiply_f4(a, a)


def seven_dimensional_witness():
    coefficients = [0] * 128
    for u, v in product(range(4), repeat=2):
        coefficients[u | (v << 2) | (multiply_f4(u, v) << 4)] = -1
    for w in range(4):
        coefficients[64 | (w << 4)] = 1
    values = [value % 3 for value in walsh(coefficients)]
    assert fourier(values) == coefficients
    for a, b, c, e in product(range(4), range(4), range(4), range(2)):
        dual = [trace_f4(z) | (trace_f4(multiply_f4(z, 2)) << 1) for z in (a, b, c)]
        x = dual[0] | (dual[1] << 2) | (dual[2] << 4) | (e << 6)
        if c:
            (u,) = [u for u in range(4) if multiply_f4(c, u) == b]
            expected = -4 * (-1) ** trace_f4(multiply_f4(a, u))
        else:
            expected = -16 * (a == b == 0) + 4 * (-1) ** e
        assert values[x] == expected % 3
    return values, coefficients


def check_local_identities(rng):
    small_minima = []
    restrictions = cancellations = 0
    for d in range(1, 4):
        size = 1 << d
        smallest = size
        for signs in product((1, 2), repeat=size - 1):
            n, cancelled = check_fourier_and_pairs([0, *signs], range(1, size))
            smallest = min(smallest, n)
            restrictions += size - 1
            cancellations += cancelled
        small_minima.append(smallest)
    assert small_minima == [2, 3, 5]
    for d in range(4, 9):
        size = 1 << d
        for _ in range(8):
            normals = rng.sample(range(1, size), 3)
            _, cancelled = check_fourier_and_pairs(
                [0] + [rng.choice((1, 2)) for _ in range(size - 1)], normals
            )
            restrictions += len(normals)
            cancellations += cancelled
    seven_values, seven_spectrum = seven_dimensional_witness()
    eight_values = [(int(x & 15 != 0) + int(x >> 4 != 0)) % 3 for x in range(256)]
    eight_spectrum = fourier(eight_values)
    for values, expected in ((seven_values, 20), (eight_values, 30)):
        normals = range(1, len(values))
        n, cancelled = check_fourier_and_pairs(values, normals)
        assert n == expected
        restrictions += len(normals)
        cancellations += cancelled
    assert cancellations > 0
    assert [i for i, value in enumerate(walsh([1, -1, 0, 0])) if value % 3 == 0] == [0, 2]
    print(f"PASS Fourier/pairs: 138 complete local functions, 40 sampled, 2 witnesses, {restrictions} restrictions")
    print(f"PASS negative controls: {cancellations} opposite-pair cancellations observed; extra zero detected")
    return seven_spectrum, eight_spectrum


def check_integer_obstruction(rng):
    feasible = [n for n in range(25) if n % 3 == 0 and comb(n, 2) >= 255]
    assert feasible == [24]
    assert comb(24, 2) - 255 == 21
    assert min(p * (24 - p) for p in range(1, 24) if (2 * p - 24) % 3 == 0) == 63
    assert comb(17, 2) + 17 * 17 // 4 < 254
    assert comb(35, 2) + 35 * 35 // 4 < 1022
    assert [m for m in range(1, 5) if m % 3 == 1] == [1, 4]
    squares = {i * i for i in range(9)}
    assert [k for k in range(8) if 64 - 12 * k in squares] == [0, 4, 5]

    weights = [sum(dot(x, h) << (h - 1) for h in range(1, 16)) for x in range(16)]
    survivors = 0
    for directions in combinations(range(1, 16), 7):
        mask = sum(1 << (h - 1) for h in directions)
        k = [(mask & weight).bit_count() for weight in weights]
        assert sum(k) == 56 and sum(w * w for w in k) == 224
        if set(k).issubset({0, 4, 5}):
            assert Counter(k) == {0: 2, 4: 14}
            direction_set = set(directions)
            assert all((u ^ v) in direction_set for u, v in combinations(directions, 2))
            survivors += 1
    assert survivors == 15

    for signs in product((-1, 1), repeat=7):
        assert (24 + 4 * sum(signs)) % 8 == 4
    for _ in range(64):
        projection = rng.sample(range(256), 24)
        directions = range(8)
        total = sum((-1) ** dot(u, x) for u in projection for x in directions)
        assert total == 8 * sum(u & 7 == 0 for u in projection)
    print(f"PASS integer obstruction: {comb(15, 7)} local direction sets, {survivors} subspaces, 128 sign patterns, 64 orthogonality samples")


def check_deletions(spectrum):
    values = walsh(spectrum)
    directions = [i for i, a in enumerate(spectrum) if a]
    assert len(directions) == 30
    assert all(spectrum[i] == -1 for i in directions)
    for u, v, w in combinations(directions, 3):
        # Deleting three equal signs preserves the zero at the origin.
        assert any(
            (values[x] + 3 - 2 * (dot(u, x) + dot(v, x) + dot(w, x))) % 3 == 0
            for x in range(1, len(values))
        )
    print(f"PASS local 27-point attack: all {comb(30, 3)} triple deletions of the two-block witness create extra zeros")


def check_moment_boundary():
    magnitudes = [w for w in range(1, isqrt(217) + 1, 2) if w % 3]
    counts = [144, 17, 80, 14, 0]
    assert magnitudes == [1, 5, 7, 11, 13]
    assert sum(counts) == 255
    assert sum(c * w**2 for c, w in zip(counts, magnitudes)) == 256 * 27 - 27**2 == 6183
    for seven in range(17):
        profiles = [(1, 223 + seven), (4, 32 - 2 * seven), (7, seven)]
        assert sum(count for _, count in profiles) == 255
        assert sum(m * count for m, count in profiles) == comb(27, 2)
        energy = 256 * (27**2 + 4 * sum(m**2 * count for m, count in profiles)) - 27**4
        assert energy == 407823 + 18432 * seven
    assert sum(c * w**4 for c, w in zip(counts, magnitudes)) == 407823
    print("PASS 27-point boundary arithmetic: the uniform-sign moment constraints are feasible as counts")


def check_formal_witness(spectrum):
    free = [1, 2, 4, 8, 21, 38, 64]
    masks = [12, 47, 62, 57, 27, 3, 52, 30, 41, 85, 102, 115]
    rest = []
    for mask in masks:
        u = 0
        for i, frequency in enumerate(free):
            if mask & (1 << i):
                u ^= frequency
        rest.append(u)
    assert len(set(free + rest)) == 19
    assert all(spectrum[u] for u in free + rest)
    assert [spectrum[u] for u in free] == [-1] * 6 + [1]
    assert [spectrum[u] for u in rest] == [-1] * 9 + [1] * 3
    values = walsh(spectrum)
    selectors = set()
    for x, value in enumerate(values):
        packed = sum(dot(u, x) << i for i, u in enumerate(free))
        selectors.add(packed)
        odd = sum(spectrum[u] * dot(u, x) for u in free)
        odd += sum(spectrum[u] * dot(mask, packed) for u, mask in zip(rest, masks))
        assert odd % 3 == value % 3
    assert len(selectors) == 128
    print("PASS Lean witness cross-check: all 128 systematic selections agree with the multiplication graph")


def reduced(vector, basis):
    for row in basis:
        if dot(vector, 1 << (row.bit_length() - 1)):
            vector ^= row
    return vector


def binary_basis(vectors):
    basis = []
    for vector in vectors:
        vector = reduced(vector, basis)
        if vector:
            basis.append(vector)
            basis.sort(reverse=True)
    return basis


def selected_sum(selection, sequence):
    odd = binary = 0
    for i, (h, v) in enumerate(sequence):
        if selection & (1 << i):
            odd += h
            binary ^= v
    return odd % 3, binary


def check_constructed_sequence(spectrum, r):
    dimension = len(spectrum).bit_length() - 1
    assert spectrum[0]
    directions = [u for u in range(1, len(spectrum)) if spectrum[u]]
    evaluations = [sum(dot(u, x) << i for i, u in enumerate(directions)) for x in range(len(spectrum))]
    quotient_rows = binary_basis(evaluations[1 << j] for j in range(dimension))
    assert len(quotient_rows) == dimension and len(set(evaluations)) == len(evaluations)
    pivots = {row.bit_length() - 1 for row in quotient_rows}
    free = [i for i in range(len(directions)) if i not in pivots]
    sequence = []
    for i, u in enumerate(directions):
        residue = reduced(1 << i, quotient_rows)
        quotient_coordinate = sum(dot(residue, 1 << j) << k for k, j in enumerate(free))
        sequence.append(((-2 * spectrum[u]) % 3, quotient_coordinate))
    sequence.extend((0, 1 << j) for j in range(len(free), r))
    assert len(sequence) == r + dimension
    assert len(binary_basis(v for _, v in sequence)) == r
    # Rank and injectivity certify that these are all kernel selections.
    for x, selection in enumerate(evaluations):
        odd, binary = selected_sum(selection, sequence)
        assert binary == 0 and (odd == 0) == (x == 0)
    return len(evaluations)


def check_transfer(rng, seven_spectrum, eight_spectrum):
    kernels_checked = 0
    for r in range(12, 21):
        kernels_checked += check_constructed_sequence(seven_spectrum, r)
    # Translate the support so that the constant direction is present.
    offset = next(i for i, a in enumerate(eight_spectrum) if a)
    kernels_checked += check_constructed_sequence([eight_spectrum[u ^ offset] for u in range(256)], 21)
    for r in range(15, 18):
        assert r + 9 < 27
    for r in range(18, 21):
        assert 27 <= r + 9 < 30 and r + 10 < 38

    for _ in range(64):
        sequence = [(rng.randrange(3), rng.randrange(4)) for _ in range(7)]
        kernel = [z for z in range(128) if selected_sum(z, sequence)[1] == 0]
        basis = binary_basis(kernel)
        assert len(kernel) == 1 << len(basis)
        assert len(basis) >= 5
        for d in (1, 3, len(basis)):
            function = []
            for x in range(1 << d):
                selection = selected_sum(x, [(0, z) for z in basis[:d]])[1]
                odd, binary = selected_sum(selection, sequence)
                assert binary == 0
                function.append(odd)
            assert sum(a != 0 for a in fourier(function)) <= len(sequence) + 1
    duplicate = [(1, 1), (1, 1), (1, 1), (1, 1)]
    assert selected_sum(0b11, duplicate) == (2, 0)
    assert selected_sum(0b1100, duplicate) == (2, 0)
    print(f"PASS Davenport transfer: {kernels_checked} certified kernel words over 10 ranks/witnesses; 64 small sequence tests")


def main():
    if not __debug__:
        raise SystemExit("Run without -O so that all checks execute.")
    started = perf_counter()
    tracemalloc.start()
    rng = Random(20261206)
    print(f"Python {version.split()[0]}, seed 20261206; single process, no third-party packages")
    witnesses = check_local_identities(rng)
    check_integer_obstruction(rng)
    check_deletions(witnesses[1])
    check_moment_boundary()
    check_formal_witness(witnesses[0])
    check_transfer(rng, *witnesses)
    _, peak = tracemalloc.get_traced_memory()
    print(f"PASS all checks; wall {perf_counter() - started:.3f} s; traced Python heap peak {peak / 1024:.1f} KiB")
    print("The 27-point support is undecided. No global support or sequence search was performed.")


if __name__ == "__main__":
    main()
