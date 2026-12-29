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

The price of an interval depends on the distances between its levels, not
on their position. The certificates therefore store histories by their
distances from the newest level. One history record holds the lower bounds
for all positions of that level. The four certificates contain 426,470
history records, 1,004,751 price records and 1,672,999 move checks across
39 stages per prior and grid. Most move checks cover many histories and
positions at once. The proofs use `decide +kernel` on batches. The kernel
checks the arithmetic, and Lean proves that the batches cover every
history and every move.

1. [BenchmarkQuadrature](Frontier/Results/BenchmarkQuadrature.lean)
   defines the prices. At each observation the newest level of an interval
   adds a certain variance to the earlier levels, evaluated at lower
   bounds for all masses. `Quadrature.score` is the sum of these
   increases, rounded down. The price of an interval is its score minus
   the score without its oldest level. All intervals with the same newest
   level then add up to a single score.
   [BenchmarkGridProjection](Frontier/Results/BenchmarkGridProjection.lean)
   proves that the decoder pays these prices.
2. A `Mass` file stores the lower masses. `Charge.load_sound` compares
   them with the grid data.
3. A `Table` file stores the price records, history records and control
   prices of some stages.
   [BenchmarkCheckOffset](Frontier/Results/BenchmarkCheckOffset.lean)
   defines what a record claims.
4. A `Price` file checks that each price is at most the score of its
   distances. Records are visited depth first, so a list of levels reuses
   the sums of its prefix. See `Charge.prices_sound` in
   [BenchmarkCheckCharge](Frontier/Results/BenchmarkCheckCharge.lean).
5. A `Moves` file checks the lower bounds. A batch is a binary tree of
   history records. Each move check compares the values of a subtree, at
   all positions of the newest level, with the control price, a price
   record and a record of the next stage. Bit masks ensure that every
   record meets every possible move. See `Tree.rows_sound` in
   [BenchmarkCheckTree](Frontier/Results/BenchmarkCheckTree.lean).
6. The `Linked` files combine the batches from stage 38 to stage 0, and
   the `Complete` files state the four targets above.

The manuscript describes an earlier price, which rounds each interval
separately and also uses upper bounds for the masses. The targets, the
grids and the numerical theorems are the same. The finite test in
`Paper5.finite_certificate` uses the new prices.
