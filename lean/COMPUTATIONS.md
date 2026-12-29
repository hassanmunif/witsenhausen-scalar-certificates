# Integer path proofs for the scalar Witsenhausen problem

This is the second part of the Lean companion by Hassan Munif,
Vineeth S. Varma, and Samson Lasaulce. It requires the matching
`paper5-math.zip`. Extract both archives into the same parent directory,
merging the `paper5-lean` folders. The two archives share no files.

From inside `paper5-lean`, run `lake exe cache get` if the dependencies
are missing, then run

```sh
python verify.py --full
```

The mathematical build can be reused. An interrupted build can be resumed
by repeating the same command. Use `--width 2` or `--width 1` for less
parallelism, and `--dry-run` for an inventory check without a build.
The first line of `COMPUTATIONS.sha256` binds this supplement to the
mathematical archive's exact file manifest.

[ScalarExample](Frontier/Results/ScalarExample.lean) supplies the two
`Grid.Floors` proofs. Each covers two integer lower bounds, one for each
source prior. Both grids have 39 source points.

| Grid | Prior 0 | Prior 1 | Proof |
| --- | ---: | ---: | --- |
| Fine | 70,957,343,743 | 70,478,035,155 | `Paper5.fine_floors` |
| Coarse | 11,432,422,755 | 11,354,922,475 | `Paper5.coarse_floors` |

The four proofs are used at both source scales and on the entire control
interval. The resulting theorems are `Paper5.benchmark`,
`Paper5.interval_certificate` and `Paper5.six_policy`.
[ScalarAudit](Frontier/Results/ScalarAudit.lean) checks their axiom
dependencies. See [README.md](README.md) in the mathematical part for
the general theorem and the direct numerical upper bounds.

## How the path certificates work

The four certificates contain 2,563,569 history records and 8,508,437
move witnesses across 39 stages per prior and grid. The
[checker](Frontier/Results/BenchmarkCheckRadix.lean) uses fixed-width
records in pages of 64. It extracts fields with shifts and bit masks.
The proofs use `decide +kernel` on small batches. The kernel checks the
arithmetic and Lean proves that the batches cover the required ranges.

1. A `Layers` file stores each history's length, base-256 code, lower
   bound, stronger bound and set of remaining moves. A bound applies
   only when the code and length match the actual history.
2. A `Part` file checks control costs and observation prices. Each of the
   1,358,689 interval records can cite a previously checked, shorter
   prefix. The observation sum must cover the extra cost claimed beyond
   that prefix. This lets a move cite a single cumulative price.
3. Each successful move check sets a bit. The resulting mask must equal
   the full set of moves or the remaining set from a verified parent.
   The other moves inherit the parent's stronger bound. Repeating a
   witness cannot cover a missing move.
4. `Tally.lift_stage` combines these checks with the next stage's
   bounds. The `Linked` files apply it backwards from stage 38 to
   stage 0. The `Complete` files use `Tally.root_lower` at the empty
   history to prove the four targets above.
