module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Measure.Prod
import Frontier.Results.ScalarExample

@[expose] public section

/-!
# Proof of the statement in `Challenge.lean`

The definitions repeat those of `Challenge.lean`, which Comparator compares with these. They unfold
to `Witsenhausen.witsenhausenECost`, so `Paper5.benchmark` applies directly to every pair `f, g`.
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

/-- `J⋆(1/5, 5) ≥ 0.165435159591612`. -/
theorem lower_bound : ENNReal.ofReal 0.165435159591612 ≤ optimalCost (1 / 5) 5 :=
  le_iInf₂ fun f hf ↦ le_iInf₂ fun g hg ↦ Paper5.benchmark.2.2.2.1 f g hf hg

end WitsenhausenSpec
