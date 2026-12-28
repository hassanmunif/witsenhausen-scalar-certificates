# Palomar project

This folder states the lower bound of Theorem 2 for the [Palomar registry](https://palomar-registry.org) and links it to the proofs in [`../lean`](../lean), which are unchanged.

- [Challenge.lean](Challenge.lean) is the statement to read. It uses only Mathlib: for `k = 1/5` and `σ = 5`, every pair of Borel measurable controllers costs at least 0.165435159591612.
- [Solution.lean](Solution.lean) repeats the definitions and derives the bound from `Tail.of_integer` and the checked path certificates in `../lean`.
- [comparator.json](comparator.json) and [formalization.yaml](formalization.yaml) are the configuration and metadata that Palomar reads.

## Preflight

The [preflight workflow](../.github/workflows/palomar-preflight.yml) calls Palomar's own verifier at a pinned commit. It is a prediction and submits nothing.

- **Quick check** (metadata, licence and source rules): runs on pull requests that change this folder, the workflow or `lean/`.
- **Full check** (build, statement comparison and kernel replay, at most 5.5 hours): add the `palomar-full` label to a pull request, or start the workflow by hand from the Actions tab once it is on `main`.

The report is attached to the run as `mechanical-report-…`; `resource_summary` in it lists the time and peak memory of each phase. The preflight uses a standard GitHub runner, which is smaller than the one Palomar uses for submissions, so running out of time or memory here does not settle the outcome there.

## Submitting

At [submit.palomar-registry.org](https://submit.palomar-registry.org), give this repository, the full commit SHA, the project path `palomar` and the Comparator configuration `palomar/comparator.json`.
