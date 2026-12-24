# Prime-adjacency paths through order 8192

This independent rotation tape constructs a permutation of 1 through n for every n from 0 through 8192 such that each adjacent product plus one is prime. It uses the prefix-rotation method from AlyciaBHZ’s Lean certificate through order 1024 and takes the computational search beyond the paths through order 5000 credited in the statement. The target is Ethan Yu’s conjecture in OEIS A397619. [Peer certificate](https://github.com/lean4human/L4H-20261223-223252-609A-YuPrimeAdjacentProducts/issues/2#issuecomment-8012257127)

The first program chooses up to two prefix reversals and prepends the next integer. The second program interprets the supplied tape and checks the actual permutation and every adjacency at each intermediate order. It verifies primality by trial division. The replay uses 7023 nonempty prefix reversals and tests 14409 distinct edge labels.

```sh
python3 generate.py 8192
python3 replay.py 8192
```

The tape stores two little-endian 13-bit lengths per step. Length zero means the prefix stays as it is. The replay checks that the whole tape is consumed.

The admitted proposition asks for every order. This branch provides finite computational evidence.

## Lean certificate through order 2048

The prefix-rotation proof adapts the general lemmas and tape checker from the credited peer certificate. It uses a newly generated tape and verifies 16 chunks of 128 insertions each. The chunk endpoint equalities compose to a complete run. Lean proves that each intermediate path is a permutation of its interval with prime adjacency. The numeric factorial used for the coprimality tests has a separate kernel proof.

Use the pinned Lean 4.35.0 and Mathlib revision 56a005855ea17e0b0958f73ec801ae140b0a1679. From this directory, with the pinned Mathlib environment on LEAN_PATH, compile the frozen target and both modules.

```sh
export LEAN_PATH=".:$LEAN_PATH"
lean -j1 -DwarningAsError=true -o Target.olean ../../lean/targets/proposition/Target.lean
lean -j1 -DwarningAsError=true -o RotationCore.olean RotationCore.lean
lean -j1 -DwarningAsError=true -o ChunkedCertificate.olean ChunkedCertificate.lean
leanchecker -v RotationCore
leanchecker -v ChunkedCertificate
```

The declarations YuExtended.interval and YuExtended.reduce use only propext, Classical.choice and Quot.sound. The first covers orders 0 through 2048. The second reduces the universal proposition to the cases starting at 2049.

## Lean certificate through 4096

The 64 modules `YuChunk2048` through `YuChunk4064` check 32 consecutive insertions each. `YuInitial` derives the starting path from the earlier certificate. `YuAssembly3840` assembles all modules and proves `YuMore.interval_upto_4096` and `YuMore.reduction`. The latter reduces the original universal proposition to orders at least 4097. The independently generated tape and simpler trial-division replay are shared with the earlier 8192 experiment.

The larger primality check uses `YuSmallProduct`, a fixed integer divisible by some prime factor of every integer from 2 to 4096. `YuSmallFactors00` through `YuSmallFactors31` prove the corresponding gcd inequalities. Compile `YuFactorRanges` before `YuMoreCore`. Compile the chunks after `YuMoreCore` and `YuInitial` after `ChunkedCertificate` and `YuMoreCore`. Compile the `YuAssembly` modules in increasing numerical order. Use the admitted Lean 4.35.0 and Mathlib pin, with `--memory=6500 -DmaxRecDepth=28000 -DmaxHeartbeats=4000000`. Run `leanchecker YuAssembly3840` with these modules on `LEAN_PATH`. The checked conclusions use `propext`, `Classical.choice` and `Quot.sound`.
