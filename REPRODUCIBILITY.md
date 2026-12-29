# Reproducing the results

The repository contains the paper and the complete Lean source needed to verify its certificates. The ZIP files offer a smaller initial download. Use either a Git checkout or the ZIPs.

## 1. Choose a starting point

**From a checkout.** The [lean](lean/) directory is ready for either target. No extraction step is needed. A source-only inventory check is available from the repository root.

```sh
python check_release.py
```

This checks the file hashes, compares the archives with the checked-in sources, and exercises both verification plans. It does not run Lean.

**From the ZIPs.** Extract [paper5-math.zip](certificates/paper5-math.zip) to a short path. For the full verification, extract [paper5-computations.zip](certificates/paper5-computations.zip) into the same parent directory. Merge the two `paper5-lean` folders. The files are disjoint. The first line of `COMPUTATIONS.sha256` binds the second archive to the mathematical manifest. Keep any existing `.lake` directory to reuse earlier work.

The [SHA-256 inventory](SHA256SUMS) covers the archives and the manuscript. The archives in this revision use a faster checker and new certificates for the same four integer targets. The integer prices of observation intervals are computed differently from Section IV of the manuscript, as explained in the [computations guide](lean/COMPUTATIONS.md). The numerical theorems are unchanged. The finite test in `finite_certificate` uses the new prices. The links printed in the manuscript refer to the original release. Use both archives from one revision.

| ZIP | SHA-256 |
| --- | --- |
| [Mathematical proofs](certificates/paper5-math.zip) | `b85d1c4ca8437ce9f5ab119f2b09c6d40fce1ca93bc6d60f193ed223b5ee06fa` |
| [Computations](certificates/paper5-computations.zip) | `5459a06cdd75a405b705bcea2097fee93bd46c3a10eba1366de349f3df3e9397` |

## 2. Verify with Lean 4

Install Git, elan and Python 3.10 or later. Use `python3` in place of `python` where needed. Work in `lean` for a checkout or `paper5-lean` for the ZIPs. The [toolchain](lean/lean-toolchain) and [manifest](lean/lake-manifest.json) pin Lean and Mathlib to 4.36.0 and record the external dependency revisions. The first run needs network access to fetch these dependencies and the Mathlib cache.

```sh
lake exe cache get
python verify.py
```

This first target builds 85 local modules. It checks the general comparison, finite certification, truncation estimates, the checker for the path inequalities, and the explicit policy cost at both source scales. The numerical lower bounds and approximation ratios at this point depend on two ordinary hypotheses. Each hypothesis gives a bound for two priors on one grid.

To prove those four inequalities and verify the numerical results unconditionally, run

```sh
python verify.py --full
```

You can go directly to the full command after fetching dependencies. The second target adds 235 modules, for 320 in total. The [mathematical audit](lean/Frontier/Results/ScalarMath.lean) contains 47 guarded axiom checks. The [full audit](lean/Frontier/Results/ScalarAudit.lean) adds nine. Each checks for exactly `propext`, `Classical.choice` and `Quot.sound`.

A first full build can take several hours. The Python helper checks inputs and schedules Lake builds. Its default width is four. Add `--width 2` or `--width 1` to reduce simultaneous builds, and repeat the same command to resume. For an inventory and build plan only, append `--dry-run`. Direct Lake targets are also available on machines with enough memory.

```sh
lake --wfail build Paper5Math
lake --wfail build Paper5Computations
```

## 3. Locate the statements

All names in the table are in the `Paper5` namespace. Section VII.B of the paper gives the specialization from Lemma 1 to Theorem 1.

| Paper | Mathematical target | Full target |
| --- | --- | --- |
| Theorem 1 via the stronger row comparison | `lower_of_rows` | Same |
| Theorem 3 for positive parameters | `finite_certificate` | Same |
| Policy upper bounds at both source scales | `Example.upper_at_five`, `Example.upper_at_six` | Same |
| Theorem 2 at the classical benchmark | `benchmark_of_floors` | `benchmark` |
| Corollary 1 for the range of control weights | `interval_of_floors` | `interval_certificate` |
| Corollary 1 with source standard deviation six | `six_policy_of_floors` | `six_policy` |

The [reduction](lean/Frontier/Results/ScalarReduction.lean) and [interval argument](lean/Frontier/Results/ScalarInterval.lean) exhibit the hypotheses explicitly. The [computational proofs](lean/Frontier/Results/ScalarExample.lean) supply them. See [the grid and prior thresholds](lean/COMPUTATIONS.md) for all four integer targets.

The readable [policy table](lean/policy/table.txt) contains 240 positive source bins and 48 positive observation pieces. From the Lean project directory, `python policy/unpack.py --check` compares this table to the packed Lean definitions.

## 4. Build the manuscript

The PDF is [paper/manuscript.pdf](paper/manuscript.pdf). The [standalone source ZIP](paper/paper5-source.zip) contains the LaTeX inputs and a generated bibliography. Use pdfLaTeX and BibTeX with IEEEtran, newtx, TikZ and the usual AMS packages.

```sh
cd paper/latex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
bibtex main
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```

The result is `main.pdf`. All figures are drawn from the included LaTeX sources. The manuscript builds without Lean or the ZIP files.
