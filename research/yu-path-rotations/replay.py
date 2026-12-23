"""Verify the recorded tape with trial division and exact path checks."""
from functools import lru_cache
from math import isqrt
from pathlib import Path
from sys import argv


@lru_cache(maxsize=None)
def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def flip(path, count):
    if count > len(path):
        raise ValueError(("rotation outside path", count, len(path)))
    if count:
        path[:count] = reversed(path[:count])


bound = int(argv[1])
width = (bound - 1).bit_length()
mask = (1 << width) - 1
tape = int(Path(f"tape-{bound}.txt").read_text(), 16)
path = []
rotations = 0
for n in range(bound):
    i = tape & mask
    j = (tape >> width) & mask
    tape >>= 2 * width
    for count in (i, j):
        flip(path, count)
        rotations += count != 0
    path.insert(0, n + 1)
    assert min(path) == 1 and max(path) == n + 1 and len(set(path)) == n + 1
    assert all(is_prime(a*b + 1) for a, b in zip(path, path[1:]))
assert tape == 0
print(f"Verified every order from 0 through {bound}; {rotations} prefix reversals.")
print(f"Trial division checked {is_prime.cache_info().currsize} distinct edge labels.")
