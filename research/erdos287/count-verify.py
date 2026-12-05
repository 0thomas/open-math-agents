"""Verify the dyadic cardinality thresholds in Erdős 287 through 2**36.

Run with Python 3.8 or newer. The test uses only integer arithmetic. The
proof that the finite tests suffice is in prime-counts.md.
"""

from math import isqrt

LIMIT = 1 << 36
SEGMENT_SIZE = 1 << 22
SCALE = 1000


def small_primes(limit):
    flags = bytearray(b'\x01') * (limit + 1)
    flags[:2] = b'\x00\x00'
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            flags[p*p::p] = bytes((limit - p*p) // p + 1)
    return [p for p in range(5, limit + 1) if flags[p]]


def count_pairs_at(endpoints):
    """Count prime pairs (6k+1, 12k+1) up to each endpoint in the first entry."""
    queries = sorted(endpoints)
    counts = {}
    limit = queries[-1]
    last_index = (limit - 1) // 6
    prime_divisors = small_primes(isqrt(2*limit - 1))
    sieves = []
    for p in prime_divisors:
        for coefficient in (6, 12):
            residue = (-pow(coefficient, -1, p)) % p
            # Begin at p^2 in each form, retaining prime values p themselves.
            start = (p*p - 1 + coefficient - 1) // coefficient
            first = start + (residue - start) % p
            sieves.append((first, p))
    sieves.sort()
    query = 0
    total = 0
    for left in range(0, last_index + 1, SEGMENT_SIZE):
        stop = min(last_index + 1, left + SEGMENT_SIZE)
        flags = bytearray(b'\x01') * (stop - left)
        if left == 0:
            flags[0] = 0
        for first, p in sieves:
            if first >= stop:
                break
            hit = first if first >= left else left + (first - left) % p
            if hit < stop:
                flags[hit-left::p] = bytes((stop - 1 - hit) // p + 1)
        previous = 0
        while query < len(queries):
            q = queries[query]
            end = (q - 1) // 6 + 1 - left
            if end > len(flags):
                break
            total += flags.count(1, previous, end)
            counts[q] = total
            previous = end
            query += 1
        total += flags.count(1, previous)
    assert query == len(queries)
    return counts


def blocks(first, limit):
    a = first
    while a <= limit:
        b = a if a < 512 else min(limit, a + a // 100)
        yield a, b
        a = b + 1


def log_lower(a):
    """Return an integer at most 1000 times the natural logarithm of a."""
    e = a.bit_length() - 1
    power = 1 << e
    return SCALE*56*e // 81 + 2*SCALE*(a-power) // (a+power)


def main():
    bounds = [(3, 199), (6, 79)]
    queries = {78, 39, 198, 99, LIMIT, LIMIT//2}
    for _, first in bounds:
        for a, b in blocks(first, LIMIT):
            queries.update((a, b//2))
    counts = count_pairs_at(queries)
    assert counts[198] - counts[99] == 2
    assert counts[78] - counts[39] == 0
    for denominator, first in bounds:
        checked = 0
        for a, b in blocks(first, LIMIT):
            pairs = counts[a] - counts[b//2]
            if denominator*pairs*log_lower(a)**2 < b*SCALE**2:
                raise ArithmeticError((denominator, a, b, pairs))
            checked += 1
        print(f'1/{denominator} from {first} through {LIMIT}, {checked} blocks')
    print(f'Pairs at the upper endpoint: {counts[LIMIT] - counts[LIMIT//2]}')


if __name__ == '__main__':
    main()
