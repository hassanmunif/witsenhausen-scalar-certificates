# Finite Certificates for the Scalar Witsenhausen Problem

**Hassan Munif, Gökhan Mergen, Vineeth S. Varma, Samson Lasaulce, and Quanyan Zhu**

Manuscript of 16 December 2026

[Read the paper](paper/manuscript.pdf) · [LaTeX source](paper/latex/main.tex) · [Reproduce the results](REPRODUCIBILITY.md) · [Lean 4 proofs](lean/) · [Cite the paper](#citation)

How close is an explicit pair of controller policies to the best possible cost? At the classical scalar benchmark, we prove that the policy in the paper is **within 0.9% of optimal** among all Borel policies.

$$
0.165435159591612
\ \leq\ J^*(1/5,5)
\ \leq\ J_{1/5,5}(f_5,g)
\ \leq\ 0.166922974910828751.
$$

The lower bound compares the Gaussian problem with problems whose sources take finitely many values. Accounting for displacement and estimation separately lets us combine lower bounds obtained at different control weights. The upper bound evaluates an explicit policy over the entire real line, including both Gaussian tails.

At $\sigma=5$, the same policy costs less than $1.01 J^*(k,5)$ for every $0.1987\leq k\leq0.2002$. The finite certification theorem applies to all positive $k$ and $\sigma$ with standard Gaussian observation noise. The accuracy depends on the certificate data.

## Two ways to check the proofs

| What to verify | Download | Lean target |
| --- | --- | --- |
| General theorems, checker correctness, policy cost and the reduction to four path inequalities | [Mathematical proofs](certificates/paper5-math.zip) (600 kB) | [Paper5Math](lean/Paper5Math.lean) |
| The four integer inequalities and the resulting unconditional numerical guarantees | Add [computations](certificates/paper5-computations.zip) (74.1 MB) | [Paper5Computations](lean/Paper5Computations.lean) |

Both ZIPs expand into the same `paper5-lean` directory. For a small first download, start with the mathematical proofs. **A Git checkout already contains both parts** in [lean/](lean/).

With Git, elan and Python 3.10 or later installed, run the following from the repository root.

```sh
cd lean
lake exe cache get
python verify.py
```

For the full numerical verification, run `python verify.py --full` in the same directory. This reuses the mathematical build. A full initial build can take several hours. See the [reproduction guide](REPRODUCIBILITY.md) for resource limits, integrity checks and the correspondence between paper and code.

## Where to start reading

- [The comparison with finite sources](paper/latex/sections/02_rows.tex) explains the role of the two cost coefficients.
- [The finite certificate](lean/Frontier/Results/ScalarCertificate.lean) states the general Lean theorem.
- [The numerical application](lean/Frontier/Results/ScalarExample.lean) combines the mathematical result with the path proofs.
- [The policy table](lean/policy/table.txt) gives the encoder and decoder on the positive half-line. The [companion guide](lean/README.md) explains the checks.

## Citation

If you use the results, Lean proofs or numerical certificates, please cite the [manuscript](paper/manuscript.pdf). The [CITATION.cff](CITATION.cff) file provides the same metadata for citation tools.

```bibtex
@unpublished{munif2026finite,
  author = {Munif, Hassan and Mergen, G{\"o}khan and Varma, Vineeth S. and Lasaulce, Samson and Zhu, Quanyan},
  title  = {Finite Certificates for the Scalar {Witsenhausen} Problem},
  year   = {2026},
  month  = dec,
  note   = {Unpublished manuscript},
  url    = {https://github.com/hassanmunif/witsenhausen-scalar-certificates/blob/main/paper/manuscript.pdf}
}
```

## Research and verification

Under human direction, AI research agents developed the arguments, conducted the numerical searches, formalized the proofs in Lean 4 and drafted the manuscript. Lean checks the mathematical arguments and the integer comparisons used in the certificates. The numerical search need not be repeated to verify the results.

The [Apache 2.0 license](LICENSE) covers the Lean sources. The mathematical archive includes the checkers for prices and moves and the computations archive supplies its [certificates](lean/COMPUTATIONS.md). Use archives from the same revision.
