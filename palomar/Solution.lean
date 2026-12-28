module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Measure.Prod
import Frontier.Results.BenchmarkTailAssembly
import Frontier.Results.BenchmarkCheckRadixComplete
import Frontier.Results.BenchmarkCheckAuxRadixComplete

@[expose] public section

/-!
# Proof of the statement in `Challenge.lean`

The definitions repeat those of `Challenge.lean`, which Comparator compares with these. They unfold
to `Witsenhausen.witsenhausenECost`. The bound comes from `Tail.of_integer` and the two checked path
certificates, as in `Paper5.benchmark`, but without that theorem's upper bound.
-/

namespace WitsenhausenSpec

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- The cost `J(f, g)`; in `p`, `p.1` is the initial state `X₀` and `p.2` the noise `V`. -/
noncomputable def cost (k σ : ℝ) (f g : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (k ^ 2 * (f p.1 - p.1) ^ 2 + (f p.1 - g (f p.1 + p.2)) ^ 2)
    ∂(gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).prod (gaussianReal 0 1)

/-- The optimal cost `J⋆(k, σ)` over all Borel measurable pairs. -/
noncomputable def optimalCost (k σ : ℝ) : ℝ≥0∞ :=
  ⨅ (f : ℝ → ℝ) (_ : Measurable f) (g : ℝ → ℝ) (_ : Measurable g), cost k σ f g

open Frontier.Benchmark Frontier.Benchmark.Generic in
private theorem optimalCost_ge :
    0.165435159591612 ≤ Witsenhausen.optimalCost (1 / 5) 5 :=
  le_trans (by norm_num) (Tail.of_integer
    (fun j hj _ r ↦ BenchmarkCheckRadix_lower j hj r)
    (fun j hj _ r ↦ BenchmarkCheckAuxRadix_lower j hj r))

/-- `J⋆(1/5, 5) ≥ 0.165435159591612`. -/
theorem lower_bound : ENNReal.ofReal 0.165435159591612 ≤ optimalCost (1 / 5) 5 :=
  le_iInf₂ fun f hf ↦ le_iInf₂ fun g hg ↦
    (ENNReal.ofReal_le_ofReal optimalCost_ge).trans <| by
      rw [Witsenhausen.ofReal_optimalCost]
      exact Witsenhausen.optimalECost_le _ _ hf hg

end WitsenhausenSpec
