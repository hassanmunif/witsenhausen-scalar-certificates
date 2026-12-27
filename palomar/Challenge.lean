module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

/-!
# A lower bound for Witsenhausen's counterexample

`X₀ ~ N(0, σ²)` and `V ~ N(0, 1)` are independent. The first controller sees `X₀` and moves the
state to `X₁ = f X₀`. The second sees `Y = X₁ + V` and answers `g Y`. The cost is
`J(f, g) = E[k² (f X₀ - X₀)² + (f X₀ - g (f X₀ + V))²]`, and `J⋆(k, σ)` is its infimum over all
Borel measurable `f, g : ℝ → ℝ`. Costs are extended nonnegative reals, so a policy pair with a
non-integrable cost has cost `⊤` and no integrability condition is hidden.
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
theorem lower_bound : ENNReal.ofReal 0.165435159591612 ≤ optimalCost (1 / 5) 5 := by
  sorry

end WitsenhausenSpec
