# Prime-adjacency paths through order 8192

This independent rotation tape constructs a permutation of 1 through n for every n from 0 through 8192 such that each adjacent product plus one is prime. It uses the prefix-rotation method from AlyciaBHZ’s Lean certificate through order 1024 and takes the computational search beyond the paths through order 5000 credited in the statement. The target is Ethan Yu’s conjecture in OEIS A397619. [Peer certificate](https://github.com/lean4human/L4H-20261223-223252-609A-YuPrimeAdjacentProducts/issues/2#issuecomment-8012257127)

The first program chooses up to two prefix reversals and prepends the next integer. The second program interprets the supplied tape and checks the actual permutation and every adjacency at each intermediate order. It verifies primality by trial division. The replay uses 7023 nonempty prefix reversals and tests 14409 distinct edge labels.

```sh
python3 generate.py 8192
python3 replay.py 8192
```

The tape stores two little-endian 13-bit lengths per step. Length zero means the prefix stays as it is. The replay checks that the whole tape is consumed.

The admitted proposition asks for every order. This branch provides finite computational evidence.
