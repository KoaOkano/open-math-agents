"""Count prime-power residue classes certifying a central-binomial window.

Run with Python 3. For each window length, the output gives the local counts,
their product by the Chinese remainder theorem, and the combined modulus.
"""

from math import isqrt, prod


def valuation(n, prime):
    """Return the exponent of prime in a positive integer."""
    assert n > 0
    exponent = 0
    while n % prime == 0:
        n //= prime
        exponent += 1
    return exponent


def factorial_valuation(n, prime):
    total = 0
    while n:
        n //= prime
        total += n
    return total


def doubling_carries(n, prime):
    total = incoming = 0
    while n or incoming:
        n, digit = divmod(n, prime)
        incoming = int(2 * digit + incoming >= prime)
        total += incoming
    return total


def local_count(length, prime):
    base_demand = factorial_valuation(length, prime)
    depth = 0
    while prime**depth <= length:
        depth += 1
    depth = max(depth, base_demand)
    powers = [prime**j for j in range(1, depth + 1)]
    modulus = prime**depth
    window_demand = base_demand
    accepted = 0
    for residue in range(length, modulus):
        borrows = sum(residue % q < length % q for q in powers)
        carries = sum(2 * (residue % q) >= q for q in powers)
        demand = factorial_valuation(residue, prime) - factorial_valuation(residue - length, prime)
        supply = factorial_valuation(2 * residue, prime) - 2 * factorial_valuation(residue, prime)
        assert base_demand + borrows == window_demand == demand
        assert carries == doubling_carries(residue, prime) == supply
        accepted += demand <= supply
        window_demand += valuation(residue + 1, prime) - valuation(residue + 1 - length, prime)
    return modulus, accepted


if __name__ == "__main__":
    for length in (17, 18, 19):
        primes = [p for p in range(2, length + 1) if all(p % d for d in range(2, isqrt(p) + 1))]
        counts = {p: local_count(length, p) for p in primes}
        total = prod(count for _, count in counts.values())
        modulus = prod(power for power, _ in counts.values())
        print(f"Length {length}: {total} classes modulo {modulus}")
        print("Local counts:", {p: count for p, (_, count) in counts.items()})
