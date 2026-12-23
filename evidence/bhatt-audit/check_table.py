import argparse
from math import isqrt
from pathlib import Path
import re


def prime_clusters(limit, gap):
    sieve = bytearray([1]) * (limit + 1)
    sieve[:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p * p :: p] = bytes((limit - p * p) // p + 1)
    primes = [n for n, is_prime in enumerate(sieve) if is_prime]
    start = 0
    for i, (p, q) in enumerate(zip(primes, primes[1:])):
        if q - p > gap:
            yield primes[start], p, i + 1 - start, q
            start = i + 1


def main():
    args = argparse.ArgumentParser()
    args.add_argument("target", type=Path)
    args.add_argument("oeis_table", type=Path)
    files = args.parse_args()

    rows = re.findall(r'"([A-Z^]+)"', files.target.read_text())
    encoded = [ord(c) - 64 for c in "".join(rows)]
    table = [
        (int(index), int(length))
        for line in files.oeis_table.read_text().splitlines()
        if line and not line.startswith("#")
        for index, length in [line.split()]
    ]
    assert len(encoded) == len(table) == 10_000
    assert [index for index, _ in table] == list(range(1, 10_001))
    assert encoded == [length for _, length in table]

    found = list(prime_clusters(279479, 10))
    assert len(found) == 10_000
    assert encoded == [length for _, _, length, _ in found]
    assert [found[k][:3] for k in (0, 1, 2, 5)] == [
        (2, 113, 30),
        (127, 199, 16),
        (211, 211, 1),
        (331, 467, 25),
    ]

    print(f"All {len(found):,} counts match the frozen target and OEIS table.")
    print(f"The covered clusters contain {sum(encoded):,} primes.")
    start, last, length, next_prime = found[-1]
    print(f"Last cluster: {start} to {last}, length {length}, next prime {next_prime}.")


if __name__ == "__main__":
    main()
