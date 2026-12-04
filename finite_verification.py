"""Reproduce five finite catalogue results using Python 3 and integer arithmetic."""
import json
from collections import Counter
from itertools import permutations
from math import gcd, isqrt


def first_zero(start):
    index, value = 1, start
    while value != 0:
        if index >= 500_000:
            raise ArithmeticError(f'Zero not reached within check limit for {start}')
        value -= index // value
        index += 1
    return index


def first_coverage(sequence, maximum, target_from, exclude_target):
    seen = set(sequence)
    missing = set(range(1, maximum + 1)) - seen
    while missing:
        if len(sequence) >= 500:
            raise ArithmeticError('Coverage not reached within check limit')
        target = target_from(sequence)
        for candidate in range(1, 2_000_001):
            if candidate in seen or (exclude_target and candidate == target):
                continue
            if gcd(candidate, target) > 1:
                break
        else:
            raise ArithmeticError('No candidate found within check limit')
        sequence.append(candidate)
        seen.add(candidate)
        missing.discard(candidate)
    return len(sequence), sequence[-1]


def verify_prime_gaps():
    # Left endpoints of consecutive prime pairs for successive even gap sizes.
    starts = [3, 7, 23, 89, 139, 199, 113, 1831, 523, 887, 1129, 1669, 2477, 2971, 4297, 5591, 1327, 9551, 30593, 19333, 16141, 15683, 81463, 28229, 31907, 19609, 35617, 82073, 44293, 43331, 34061, 89689, 162143, 134513, 173359, 31397, 404597, 212701, 188029, 542603]
    limit = max(p + 2 * i for i, p in enumerate(starts, 1))
    prime = bytearray([1]) * (limit + 1)
    prime[0:2] = bytes(2)
    for d in range(2, isqrt(limit) + 1):
        if prime[d]:
            prime[d * d::d] = bytes((limit - d * d) // d + 1)
    for half_gap, p in enumerate(starts, 1):
        q = p + 2 * half_gap
        assert prime[p] and prime[q] and not any(prime[p + 1:q])
    return {'number_of_gaps': len(starts), 'smallest_gap': 2, 'largest_gap': 80,
            'largest_gap_endpoints': [starts[-1], starts[-1] + 80]}


def odd_descent_counts():
    # Index each descent by the boundary between adjacent permutation entries.
    result = []
    for length in range(1, 7):
        occurrences = Counter()
        for order in permutations(range(length)):
            pattern = tuple(i for i in range(1, length) if order[i - 1] > order[i])
            occurrences[pattern] += 1
        result.append(sum(count % 2 for count in occurrences.values()))
    assert result == [1, 2, 2, 8, 8, 16]
    return result


def main():
    hits = {n: first_zero(n) for n in range(1, 301)}
    latest = max(hits, key=hits.get)
    product = first_coverage([1, 2], 30, lambda s: s[-1] * s[-2] + abs(s[-1] - s[-2]), False)
    excluded_sum = first_coverage([1], 100, lambda s: len(s) + s[-1], True)
    result = {
        'mo-419698': {'orders': [1, 2, 3, 4, 5, 6], 'odd_descent_set_counts': odd_descent_counts()},
        'oeis-a038664.R1.H1': verify_prime_gaps(),
        'oeis-a074636.R1.H1': {'starts': len(hits), 'latest_start': latest, 'latest_zero_index': hits[latest], 'transitions': sum(k - 1 for k in hits.values())},
        'oeis-a353075.R1.H1': {'covers_through': 30, 'prefix_length': product[0], 'last_missing_value': product[1]},
        'oeis-a357595.R1.H1': {'covers_through': 100, 'prefix_length': excluded_sum[0], 'last_missing_value': excluded_sum[1]},
    }
    assert len(hits) == 300 and (latest, hits[latest]) == (167, 223165)
    assert product[0] == 96 and excluded_sum[0] == 193
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
