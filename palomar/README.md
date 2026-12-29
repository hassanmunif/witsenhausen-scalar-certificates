# Palomar project

This folder states the lower bound of Theorem 2 for the [Palomar registry](https://palomar-registry.org) and links it to the proofs in [`../lean`](../lean). The [computations guide](../lean/COMPUTATIONS.md) explains how the path certificates establish the four integer inequalities.

- [Challenge.lean](Challenge.lean) is the statement to read. It uses only Mathlib: for `k = 1/5` and `σ = 5`, every pair of Borel measurable controllers costs at least 0.165435159591612.
- [Solution.lean](Solution.lean) repeats the definitions and derives the bound from `Tail.of_integer` and the checked path certificates in `../lean`.
- [comparator.json](comparator.json) and [formalization.yaml](formalization.yaml) are the configuration and metadata that Palomar reads.

## Preflight

The [preflight workflow](../.github/workflows/palomar-preflight.yml) calls Palomar's own verifier at a pinned commit. It is a prediction and submits nothing.

- **Quick check** (metadata, licence and source rules): runs on pull requests that change this folder, the workflow or `lean/`.
- **Full check** (build, statement comparison and kernel replay, at most 5.5 hours): add the `palomar-full` label to a pull request, or start the workflow by hand from the Actions tab once it is on `main`.

The report is attached to the run as `mechanical-report-…`; `resource_summary` in it lists the time and peak memory of each phase. The preflight uses a standard GitHub runner, which is smaller than the one Palomar uses for submissions, so running out of time or memory here does not settle the outcome there.

## Estimating certificate replay time locally

After the [full Lean build](../REPRODUCIBILITY.md), run the following from `lean/` with GNU time and the replay tools installed. Each invocation of `leanchecker` checks the declarations in one module against its imports. Sum the elapsed seconds across modules, even when running several at once.

```sh
set -e
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
for file in Frontier/Results/BenchmarkCheck*.lean; do
  name=$(basename "$file" .lean)
  /usr/bin/time -f "$name %e" leanchecker "Frontier.Results.$name"
done
```

For `con-ron`, export the complete proof and check it with two workers. After building `Solution` in this folder with `lake build Solution`, run

```sh
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
leanexport Solution -- Quot Quot.mk Quot.lift Quot.ind \
  WitsenhausenSpec.lower_bound propext Quot.sound Classical.choice > solution.export
/usr/bin/time -f '%e' con-ron --jobs=2 --verified solution.export
```

Measured on an Intel Core i7-13850HX under WSL with 22 GB of memory:

| Check | Scope | Time |
| --- | --- | ---: |
| `leanchecker` | 236 `BenchmarkCheck*` modules, summed | 1,516 s |
| `con-ron --jobs=2 --verified` | Complete proof, 88,174 declarations | 1,527 s |

The `con-ron` run had the machine to itself. Up to four `leanchecker` runs overlapped, and their times include repeated startup work. The `leanchecker` sum excludes the rest of the mathematical proof. Neither figure includes the build or the export, and the registry's hardware may differ.

## Submitting

At [submit.palomar-registry.org](https://submit.palomar-registry.org), give this repository, the full commit SHA, the project path `palomar` and the Comparator configuration `palomar/comparator.json`.
