# Finite Certificates for the Scalar Witsenhausen Problem

Hassan Munif, Vineeth S. Varma, and Samson Lasaulce

This is the mathematical part of the Lean 4 companion. It is a standalone
project. The optional computations archive adds the four large integer path
proofs to this same project. Both ZIPs have a single root named `paper5-lean`
and share no files.

Use the two archives from the same revision. The current checker reads
packed histories and prices. The original manuscript archives use an
earlier encoding of the same four path inequalities.

## Verify the mathematics

Install Git, elan and Python 3.10 or later. Extract `paper5-math.zip` to
a short path. In a terminal, run

```sh
cd paper5-lean
lake exe cache get
python verify.py
```

Use `python3` if needed. The first run downloads the pinned Lean toolchain,
external sources and Mathlib cache. With ample memory you can also use
`lake --wfail build Paper5Math` directly after fetching dependencies.
The default target is always `Paper5Math`, even when both ZIPs are present.

The mathematical target verifies the general bounds, including the reduction
to finite checks, the soundness of the path checker, the truncation results,
the source comparisons and the explicit policy on the whole real line.
It proves the upper bounds at both source scales directly. For the numerical
lower bounds and ratios it proves implications with the following two
arguments.

```lean
(hfine : QuarticTrial.grid.Floors) (hcoarse : AuxTrial.grid.Floors)
```

Each argument means that for both priors every legal path on the given
mesh has cost at least the specified integer target. See `Grid.Floors` in
[BenchmarkScoreAssembly](Frontier/Results/BenchmarkScoreAssembly.lean).
These are ordinary theorem hypotheses. The mathematical target does not
assume them as axioms. To verify the numerical lower bounds unconditionally
continue with the computations.

## Add the computations

Extract `paper5-computations.zip` into the **same parent directory** as the
first ZIP. Merge the two `paper5-lean` folders. The files `COMPUTATIONS.sha256`
and `Paper5Computations.lean` must sit beside `verify.py`. Keep the existing
`.lake` directory so that Lake can reuse the mathematical build. From inside
`paper5-lean` run

```sh
python verify.py --full
```

This can take several hours. It is also possible to start with both ZIPs,
run `lake exe cache get` and go directly to `python verify.py --full`.
The equivalent unrestricted Lake target is `lake --wfail build Paper5Computations`.
The complete target proves the four inequalities, then applies the mathematical
results to obtain Theorem 2 and Corollary 1 without path hypotheses.
See [COMPUTATIONS.md](COMPUTATIONS.md) in the second archive for the
integer targets and the structure of the certificates.

## Where to start reading

All declarations below are in the `Paper5` namespace.

| Result | Mathematical target | Full target |
| --- | --- | --- |
| Theorem 1 via the more general Lemma 1 | `lower_of_rows` | Same |
| Theorem 3, including all Borel competitors | `finite_certificate` | Same |
| Policy formula and exact numerical upper bounds | `Feasible.policy_formula`, `Example.upper_at_five`, `Example.upper_at_six` | Same |
| Theorem 2 including the ten additional cells | `benchmark_of_floors` | `benchmark` |
| Corollary 1 for the control interval | `interval_of_floors` | `interval_certificate` |
| Corollary 1 at source deviation six | `six_policy_of_floors` | `six_policy` |
| Central 39 cells only | `Example.at_five_of_floors` | `Example.at_five` |

[ScalarReduction](Frontier/Results/ScalarReduction.lean) and
[ScalarInterval](Frontier/Results/ScalarInterval.lean) contain the applications.
[ScalarMath](Frontier/Results/ScalarMath.lean) checks their axiom dependencies.
The conditional benchmark result includes all Borel competitors, the policy
cost at most 0.166922974910828751, the lower bound 0.165435159591612
and the factor 1.008993344117. The lower bound, but not the upper bound,
uses the two path hypotheses.

The positive halves of the odd policies are in [policy/table.txt](policy/table.txt).
Run `python policy/unpack.py --check` to compare that text with the Lean data.
The proof reads the Lean data directly.

## Reproducibility

The package pins Lean and Mathlib to 4.36.0. The optional Python helper
uses the standard library, verifies checksums, checks the nine dependency
revisions and invokes Lake with warnings treated as errors. It plays no
role in the proof. Only standard Lean axioms are permitted by the guarded
checks. The large integer comparisons use kernel reduction. The
checkers for [prices](Frontier/Results/BenchmarkCheckCharge.lean) and
[moves](Frontier/Results/BenchmarkCheckTree.lean) prove that the
comparisons imply bounds on every legal continuation of a matching
history. All certificate data enter Lean as ordinary definitions and
theorem arguments.

Add `--dry-run` to either Python command to check the files and inspect
the local import graph without Lean. The default width is four. The width limits
concurrent local module builds, not the memory used by each process.
If memory is tight, add `--width 2` or `--width 1`. Repeat the command
in the same directory to resume an interrupted build.

Use a fresh extraction for an independent first verification. The ZIPs
contain source files only. No local compiled modules are distributed.
Keep the extracted source bytes unchanged when checking the manifests.
The Lean sources are distributed under the Apache 2.0 license.
