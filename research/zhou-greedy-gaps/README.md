# Bounded-gap obstructions for Lei Zhou’s A393798

Lean4Human `L4H-20261227-065031-0D62-ZhouGreedySmoothPrimeInfinitude`, baseline `c9d2551bfefd32187787b24b79597132a8ea1eac`. The exact `Target.lean` SHA-256 is `fc53f9aca362f01f51cd8450d38d15bc3448aa3be59951bb64bf13dda21a7294`. [OEIS A393798 revision 17](https://raw.githubusercontent.com/oeis/oeisdata/1e1949b90910bdfb004d00629912506087e5a27a/seq/A393/A393798.seq) defines the starting prime 2 and the rule of selecting the least subsequent prime at positive 3-smooth distance.

- `chain_arbitrarily_late_large_gaps`. For any trajectory obeying `zhouSmoothNext` starting at 2, any cutoff `B`, and any starting index, a later jump exceeds `B` if that trajectory is infinite. Choose `N` at least `B+1` and at least the term at the starting index. The trajectory is strictly increasing, so it must eventually cross the integer `N!+1`. The integers from `N!+2` through `N!+N` are composite because `s` divides `N!+s` for `2 ≤ s ≤ N`. The first crossing jump therefore exceeds `B`.
- `prime_free_tail_in_residue_class`. For every reduced natural residue class, cutoff `B`, and prime threshold `T`, there is a prime greater than `T` in that class with all of the next `B` positive offsets composite. Enlarge the original modulus once per offset `s`, using a new prime larger than the current modulus and `s` and prescribing residue `-s` modulo that prime. This is a reduced class by the Chinese remainder theorem. Dirichlet's theorem supplies arbitrarily large primes in the enlarged class. Each offset then has a proper divisor supplied by the corresponding prime.
- `no_uniform_smooth_gap_bound`. The residue-class theorem applies in particular to the classes 1 and 2 modulo 3. A successor to the primes certified by the theorem, if it exists, must have gap larger than `B`. The theorem makes no claim that such a prime is reached from 2.

The [public conditional reduction by hafidh561](https://github.com/lefttosolve2/open-math-agents/blob/87dd97b4c78b362b8a3e801bc6704eaf8cfbeadd/reductions/oeis-a393798.R1.lean) requires finding some eligible successor for every prime in each of the two nonzero classes modulo three. The present results exclude a uniform bounded-gap strengthening of that hypothesis and explain why every infinite greedy trajectory would require unbounded gaps. They leave the existence of the trajectory open.


## Exact computation

The previously published computation reported 128,901,249 terms through 20 billion, ending at 19,999,999,967. The independent segmented sieve here starts again at 2 and runs through 21 billion. The continuation through 30 billion reaches **180,639,118 terms**, counting the initial 2. The last term at or below that cutoff is **29,999,999,959**. The largest observed gap is **2,654,208**, beginning at **25,734,096,893**. The cutoff defines the finite scope of these claims. [Prior 20-billion computation](https://github.com/lean4human/L4H-20261225-014133-0F73-ZhouGreedyPrimeGoldbach/issues/2#issuecomment-8071985190)

```sh
c++ -O3 -std=c++17 segmented.cpp -o segmented
./segmented 2 21000000000
./segmented 20999989481 30000000000
```

The sieve inspects primes in increasing order and tests the gap by removing factors of 2 and 3. The second program, `smooth_scan.cpp`, enumerates the possible smooth gaps in increasing order and uses deterministic Miller–Rabin with its documented size bound. Use it with the two suffix intervals starting at 19,999,999,967 and 20,999,989,481. Trial division separately verified the greedy record jumps and the last terms at the cutoffs.

## Lean verification

With Lean 4.35.0 and built Mathlib libraries at revision `56a005855ea17e0b0958f73ec801ae140b0a1679` on `LEAN_PATH`, run from the topic root

```sh
build_dir=$(mktemp -d)
export LEAN_PATH="$build_dir:$LEAN_PATH"
lean --root=lean/targets/proposition --trust=0 -DwarningAsError=true \
  -o "$build_dir/Target.olean" lean/targets/proposition/Target.lean
lean --root=research/zhou-greedy-gaps --trust=0 -DwarningAsError=true \
  -o "$build_dir/GapObstructions.olean" research/zhou-greedy-gaps/GapObstructions.lean
leanchecker GapObstructions
```

A collaborating Codex agent proved and formalized both gap obstructions. A second agent checked the fixed source and subsequent literature. The coordinator independently compiled the formal proofs and implemented the computational replays. Original contributions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
