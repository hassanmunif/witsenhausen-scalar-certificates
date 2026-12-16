/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Order.LeftRightLim
public import control_lean.Witsenhausen.Counterexample
public import control_lean.Witsenhausen.Existence

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Basic
import Mathlib.Topology.Order.Monotone
import control_lean.Witsenhausen.Bounds

/-!
# Witsenhausen's Counterexample: Variational Structure, Strict Monotonicity & A Priori Bounds

This file develops the variational and structural theory of global optimizers `(f*, g*)` for
Witsenhausen's (1968) two-stage stochastic control problem when `k ≠ 0` and `σ ≠ 0`:

1. **Person-by-Person & Euler–Lagrange Optimality Conditions:**
   - **Stage 2 uniqueness (`ae_eq_gaussianBayesEstimator_of_stage2_optimal`,
     `ae_eq_gaussianBayesEstimator_of_optimal_pair`):** for any optimal pair `(f*, g*)`, `g*`
     agrees Lebesgue-a.e. with `gaussianBayesEstimator Q*` where `Q* = (stateMeasure σ).map f*`.
   - **Stage 1 pointwise optimality (`ae_isMinOn_stage1PointwiseCost_of_stage1_optimal`,
     `ae_isMinOn_stage1PointwiseCost_of_optimal`,
     `ae_isMinOn_stage1PointwiseCost_of_optimal_pair`):**
     for `stateMeasure σ`-a.e. (equivalently Lebesgue-a.e.) `x : ℝ`, `f*(x)` globally minimizes the
     pointwise Stage 1 cost `u ↦ k² (u - x)² + ψ_{g*}(u)`, where
     `ψ_{g*}(u) = gaussianCondRisk g* u = E[(u - g*(u + V))²]` is real-analytic on `ℝ` (even for
     an arbitrary Lebesgue-a.e. optimal representative `g*` in an optimal pair `(f*, g*)`).
   - **First- and second-order Euler–Lagrange conditions (`ae_eulerLagrange_of_optimal`,
     `ae_eulerLagrange_of_optimal_pair`, `ae_witsenhausen_eulerLagrange_of_optimal`,
     `ae_deriv_eulerLagrangeMap_nonneg_of_optimal`,
     `ae_deriv_eulerLagrangeMap_nonneg_of_optimal_pair`):** defining the real-analytic
     Euler–Lagrange inverse map `Φ(u) = eulerLagrangeMap k g* u = u + ψ_{g*}'(u) / (2 k²)`, every
     global minimizer satisfies `Φ(f*(x)) = x` and `Φ'(f*(x)) ≥ 0` for a.e. `x`, equivalently
     Witsenhausen's Eq. (17):
     `k² (f*(x) - x) + E[(f*(x) - g*(f*(x) + V)) (1 - (g*)'(f*(x) + V))] = 0`.
2. **Strict Monotonicity, A.e. Monotonicity, Jump Conditions, Left Inverse & Atomlessness:**
   - **Every monotone global minimizer is strictly increasing (`strictMono_of_monotone_optimal`,
     `strictMono_of_monotone_optimal_real`):** no flat intervals can occur.
   - **Automatic a.e. strict monotonicity & essential uniqueness
     (`exists_strictMonoOn_ae_of_optimal`, `ae_eq_monotoneRearrangement_of_optimal`,
     `ae_eq_of_map_eq_of_optimal`):** EVERY measurable
     global minimizer `f` (without assuming `Monotone f`) is strictly increasing on a full-measure
     set and agrees Lebesgue-a.e. (and `stateMeasure σ`-a.e.) with `monotoneRearrangement σ f`.
   - **Everywhere jump/limit optimality & real-analytic left inverse
     (`eulerLagrangeMap_leftLim_eq_of_monotone_optimal`,
     `eulerLagrangeMap_rightLim_eq_of_monotone_optimal`,
     `isMinOn_stage1PointwiseCost_leftLim_of_monotone_optimal`,
     `stage1PointwiseCost_leftLim_eq_rightLim_of_monotone_optimal`,
     `deriv_eulerLagrangeMap_leftLim_nonneg_of_monotone_optimal`,
     `leftInverse_eulerLagrangeMap_of_leftContinuous_optimal`,
     `leftInverse_eulerLagrangeMap_monotoneTransport`):** for any monotone global minimizer `f*`,
     both one-sided limits `Function.leftLim f* x` and `Function.rightLim f* x` globally minimize
     `stage1PointwiseCost k g* x` with equal pointwise cost (Maxwell jump condition), satisfy
     `Φ(u) = x` and `Φ'(u) ≥ 0` at EVERY `x : ℝ`, and for every left-continuous (such as
     `monotoneTransport (stateMeasure σ) Q*`) or right-continuous representative,
     `Function.LeftInverse Φ f*`, pointwise global minimization, and `0 ≤ Φ'(f*(x))` hold
     everywhere on `ℝ`.
   - **Atomlessness (`nullSingletonClass_of_optimal_distribution`,
     `nullSingletonClass_map_of_optimal`):** every optimal distribution `Q*` and every pushforward
     `(stateMeasure σ).map f*` (even without assuming `Monotone f*`) is atomless
     (`NullSingletonClass`), rigorously ruling out all atomic / pure step / countable-range
     policies (`not_optimal_of_exists_atom`, `not_optimal_of_countable_range`,
     `not_optimal_twoLevelPolicy`).
3. **A Priori Moment, Two-Sided Linear Growth, and Tail Bounds:**
   - **Zero mean & global `L²` bounds (`integral_eq_zero_of_optimal`,
     `integral_id_eq_zero_of_optimal_distribution`, `integral_sq_sub_le_of_optimal`,
     `integral_sq_le_four_mul_sq_of_optimal`,
     `integral_sq_le_four_mul_sq_of_optimal_distribution`):**
     `E[f*(X₀)] = 0`, `E[(f*(X₀) - X₀)²] ≤ min (σ²) (σ² / (k² (σ² + 1)))`, and
     `E[f*(X₀)²] ≤ 4 σ²` (for all `σ : ℝ`, with `Q* = dirac 0` at `σ = 0`).
   - **Explicit two-sided pointwise linear growth (`abs_sub_le_of_monotone_optimal`,
     `abs_le_of_monotone_optimal`, `le_abs_of_monotone_optimal`,
     `abs_le_two_mul_of_monotone_optimal`):** with `θ = √(98 / (k² + 98)) ∈ (0, 1)` and
     `D = √(144 + 4 (9 |σ| + 2)²) / |k|`, every monotone global minimizer satisfies everywhere
     `|f*(x) - x| ≤ θ |x| + D`, hence `(1 - θ) |x| - D ≤ |f*(x)| ≤ (1 + θ) |x| + D`, as well as
     `|f*(x)| ≤ 2 |x| + 3 |σ| + √2 / |k|`, `Tendsto f* atTop atTop`, and `Tendsto f* atBot atBot`.
   - **All `L^p` moments, sub-Gaussian upper tail, and positive lower tails
     (`memLp_of_optimal`, `memLp_id_of_optimal_distribution`, `measure_abs_ge_le_of_optimal`,
     `measure_Ici_pos_of_optimal`, `measure_Iic_pos_of_optimal`, `not_optimal_of_ae_bdd`,
     `not_optimal_of_compact_support`, `not_optimal_of_compact_support_real`):**
     `f* ∈ L^p(N(0, σ²))` for every `p : ℝ≥0`, `Q*` has sub-Gaussian upper tails
     `≤ 2 exp (-(t - R₀)² / (8 σ²))` and strictly positive tails on every half-line, ruling out
     all a.e. bounded / compactly supported policies and distributions.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal Real

namespace Witsenhausen

/-! ### Section 1: Pointwise Stage 1 Cost and Euler–Lagrange Map -/

/-- Pointwise Stage 1 cost (Lagrangian) `L(k, g, x, u) = k² (u - x)² + ψ_g(u)` given Stage 2
estimator `g`, initial state `x`, and Stage 1 state `u`. -/
noncomputable def stage1PointwiseCost (k : ℝ) (g : ℝ → ℝ) (x u : ℝ) : ℝ :=
  k ^ 2 * (u - x) ^ 2 + gaussianCondRisk g u

/-- Euler–Lagrange inverse map `Φ_{k, g}(u) = u + ψ_g'(u) / (2 k²)`, satisfying
`∂/∂u L(k, g, x, u) = 2 k² (Φ_{k, g}(u) - x)` for `k ≠ 0`. -/
noncomputable def eulerLagrangeMap (k : ℝ) (g : ℝ → ℝ) (u : ℝ) : ℝ :=
  u + deriv (gaussianCondRisk g) u / (2 * k ^ 2)

lemma stage1PointwiseCost_nonneg (k : ℝ) (g : ℝ → ℝ) (x u : ℝ) :
    0 ≤ stage1PointwiseCost k g x u :=
  add_nonneg (mul_nonneg (sq_nonneg k) (sq_nonneg _)) (gaussianCondRisk_nonneg g u)

/-- `stage1PointwiseCost k g` depends on `g` only up to Lebesgue-a.e. equality. -/
theorem stage1PointwiseCost_congr_ae (k : ℝ) {g₁ g₂ : ℝ → ℝ} (h : g₁ =ᵐ[volume] g₂) (x u : ℝ) :
    stage1PointwiseCost k g₁ x u = stage1PointwiseCost k g₂ x u := by
  unfold stage1PointwiseCost
  rw [gaussianCondRisk_congr_ae h u]

/-- `eulerLagrangeMap k g` depends on `g` only up to Lebesgue-a.e. equality. -/
theorem eulerLagrangeMap_congr_ae (k : ℝ) {g₁ g₂ : ℝ → ℝ} (h : g₁ =ᵐ[volume] g₂) (u : ℝ) :
    eulerLagrangeMap k g₁ u = eulerLagrangeMap k g₂ u := by
  have hfun : gaussianCondRisk g₁ = gaussianCondRisk g₂ :=
    funext fun t ↦ gaussianCondRisk_congr_ae h t
  unfold eulerLagrangeMap
  rw [hfun]

/-- Extended Stage 2 cost expressed as the `stateMeasure σ`-integral of `gaussianECondRisk`. -/
theorem stage2ECost_eq_lintegral_gaussianECondRisk (σ : ℝ) {f g : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    stage2ECost σ f g = ∫⁻ x, gaussianECondRisk g (f x) ∂(stateMeasure σ) := by
  unfold stage2ECost jointMeasure gaussianECondRisk
  have hm : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal ((f p.1 - g (observation f p)) ^ 2) := by
    fun_prop
  rw [lintegral_prod _ hm.aemeasurable]
  rfl

/-- Extended total cost expressed as the `stateMeasure σ`-integral of `stage1PointwiseCost`
whenever `g` has Lebesgue-a.e. linear growth. -/
theorem witsenhausenECost_eq_lintegral_stage1PointwiseCost (k σ : ℝ) {f g : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    {A B : ℝ} (hA : 0 ≤ A) (hbound : ∀ᵐ y ∂volume, |g y| ≤ A * |y| + B) :
    witsenhausenECost k σ f g =
      ∫⁻ x, ENNReal.ofReal (stage1PointwiseCost k g x (f x)) ∂(stateMeasure σ) := by
  rw [witsenhausenECost_eq_add k σ hf g, stage2ECost_eq_lintegral_gaussianECondRisk σ hf hg]
  simp_rw [gaussianECondRisk_eq_ofReal_of_ae_linear_bound hg hA hbound]
  unfold stage1ECost stage1PointwiseCost
  have h1m : Measurable fun x : ℝ ↦ ENNReal.ofReal (k ^ 2 * (f x - x) ^ 2) := by fun_prop
  rw [← lintegral_add_left h1m]
  refine lintegral_congr fun x ↦ ?_
  exact (ENNReal.ofReal_add (by positivity) (gaussianCondRisk_nonneg g (f x))).symm

/-- Real-valued total cost expressed as `∫ L(k, g, x, f(x)) dμ_σ(x)` whenever `g` has Lebesgue-a.e.
linear growth. -/
theorem witsenhausenCost_eq_integral_stage1PointwiseCost (k σ : ℝ) {f g : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    {A B : ℝ} (hA : 0 ≤ A) (hbound : ∀ᵐ y ∂volume, |g y| ≤ A * |y| + B) :
    witsenhausenCost k σ f g =
      ∫ x, stage1PointwiseCost k g x (f x) ∂(stateMeasure σ) := by
  have hcont_psi : Continuous (gaussianCondRisk g) :=
    ((analyticOnNhd_gaussianCondRisk_of_ae_linear_bound hg hA hbound).contDiff (n := ⊤)).continuous
  have hm : Measurable fun x : ℝ ↦ stage1PointwiseCost k g x (f x) :=
    ((measurable_const.mul ((hf.sub measurable_id).pow_const 2)).add
      (hcont_psi.measurable.comp hf))
  rw [witsenhausenCost, witsenhausenECost_eq_lintegral_stage1PointwiseCost k σ hf hg hA hbound,
    ← integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun x ↦ stage1PointwiseCost_nonneg k g x (f x)) hm.aestronglyMeasurable]

/-- For every probability measure `Q` on `ℝ`, `eulerLagrangeMap k (gaussianBayesEstimator Q)` is
real-analytic everywhere on `ℝ`. -/
theorem analyticOnNhd_eulerLagrangeMap (k : ℝ) (Q : Measure ℝ) [IsProbabilityMeasure Q] :
    AnalyticOnNhd ℝ (eulerLagrangeMap k (gaussianBayesEstimator Q)) Set.univ := by
  have hderiv : AnalyticOnNhd ℝ (deriv (gaussianCondRisk (gaussianBayesEstimator Q))) Set.univ :=
    (analyticOnNhd_gaussianCondRisk_bayesEstimator Q).deriv
  have heq : eulerLagrangeMap k (gaussianBayesEstimator Q) =
      fun u ↦ u + deriv (gaussianCondRisk (gaussianBayesEstimator Q)) u * (2 * k ^ 2)⁻¹ := by
    ext u
    simp [eulerLagrangeMap, div_eq_mul_inv]
  rw [heq]
  intro u hu
  exact analyticAt_id.add ((hderiv u hu).mul analyticAt_const)

/-- For every probability measure `Q` on `ℝ`, `eulerLagrangeMap k (gaussianBayesEstimator Q)` is
smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_eulerLagrangeMap (k : ℝ) (Q : Measure ℝ) [IsProbabilityMeasure Q] :
    ContDiff ℝ ⊤ (eulerLagrangeMap k (gaussianBayesEstimator Q)) :=
  (analyticOnNhd_eulerLagrangeMap k Q).contDiff

lemma differentiable_eulerLagrangeMap (k : ℝ) (Q : Measure ℝ) [IsProbabilityMeasure Q] :
    Differentiable ℝ (eulerLagrangeMap k (gaussianBayesEstimator Q)) :=
  (contDiff_eulerLagrangeMap k Q).differentiable (by simp)

lemma continuous_eulerLagrangeMap (k : ℝ) (Q : Measure ℝ) [IsProbabilityMeasure Q] :
    Continuous (eulerLagrangeMap k (gaussianBayesEstimator Q)) :=
  (differentiable_eulerLagrangeMap k Q).continuous

/-- Explicit Witsenhausen integral formula for `eulerLagrangeMap k (gaussianBayesEstimator Q)`. -/
theorem eulerLagrangeMap_bayesEstimator_eq (k : ℝ) (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (u : ℝ) :
    eulerLagrangeMap k (gaussianBayesEstimator Q) u =
      u + (∫ v, (u - gaussianBayesEstimator Q (u + v)) *
        (1 - deriv (gaussianBayesEstimator Q) (u + v)) ∂(gaussianReal 0 1)) / k ^ 2 := by
  unfold eulerLagrangeMap
  rw [(hasDerivAt_gaussianCondRisk_bayesEstimator Q u).deriv]
  ring

lemma hasDerivAt_stage1PointwiseCost (k : ℝ) (Q : Measure ℝ) [IsProbabilityMeasure Q] (x u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ stage1PointwiseCost k (gaussianBayesEstimator Q) x t)
      (2 * k ^ 2 * (u - x) + deriv (gaussianCondRisk (gaussianBayesEstimator Q)) u) u := by
  have h1 : HasDerivAt (fun t : ℝ ↦ k ^ 2 * (t - x) ^ 2) (2 * k ^ 2 * (u - x)) u := by
    have hp : HasDerivAt (fun t : ℝ ↦ (t - x) ^ 2) (2 * (u - x)) u := by
      simpa [Pi.pow_def] using ((hasDerivAt_id u).sub_const x).pow 2
    convert hp.const_mul (k ^ 2) using 1
    ring
  have h2 : HasDerivAt (gaussianCondRisk (gaussianBayesEstimator Q))
      (deriv (gaussianCondRisk (gaussianBayesEstimator Q)) u) u :=
    ((contDiff_gaussianCondRisk_bayesEstimator Q).differentiable (by simp) u).hasDerivAt
  exact h1.add h2

/-- For `k ≠ 0`, `∂/∂u stage1PointwiseCost k g* x u = 2 k² (eulerLagrangeMap k g* u - x)`. -/
lemma deriv_stage1PointwiseCost_eq {k : ℝ} (hk : k ≠ 0) (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (x u : ℝ) :
    deriv (stage1PointwiseCost k (gaussianBayesEstimator Q) x) u =
      2 * k ^ 2 * (eulerLagrangeMap k (gaussianBayesEstimator Q) u - x) := by
  rw [(hasDerivAt_stage1PointwiseCost k Q x u).deriv]
  have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk
  unfold eulerLagrangeMap
  field_simp
  ring

/-! ### Section 2: Person-by-Person and Euler–Lagrange Necessary Conditions -/

/-- Strict positivity of `optimalCost k σ` for all `k ≠ 0` and `σ ≠ 0` (including negative `σ`). -/
lemma optimalCost_pos_of_ne_zero {k σ : ℝ} (hk : k ≠ 0) (hσ : σ ≠ 0) :
    0 < optimalCost k σ := by
  rcases lt_or_gt_of_ne hσ with hneg | hpos
  · rw [← optimalCost_neg_right]
    exact optimalCost_pos hk (neg_pos.mpr hneg)
  · exact optimalCost_pos hk hpos

/-- For `k ≠ 0` and `σ ≠ 0`, real-valued optimality `reducedCost k σ f = optimalCost k σ`
automatically implies extended optimality `reducedECost k σ f = optimalECost k σ` (with no a priori
`L²` hypothesis, since `optimalCost k σ > 0` excludes `reducedECost = ⊤`). -/
theorem reducedECost_eq_optimalECost_of_reducedCost_eq {k σ : ℝ} (hk : k ≠ 0) (hσ : σ ≠ 0)
    {f : ℝ → ℝ} (hopt : reducedCost k σ f = optimalCost k σ) :
    reducedECost k σ f = optimalECost k σ := by
  have hne : reducedECost k σ f ≠ ⊤ := by
    intro htop
    have h0 : reducedCost k σ f = 0 := by simp [reducedCost, htop]
    linarith [optimalCost_pos_of_ne_zero hk hσ]
  rw [← ENNReal.ofReal_toReal hne, ← ofReal_optimalCost k σ]
  exact congr_arg ENNReal.ofReal hopt

/-- For `k ≠ 0` and `σ ≠ 0`, real-valued optimality `witsenhausenCost k σ f g = optimalCost k σ`
automatically implies extended optimality `witsenhausenECost k σ f g = optimalECost k σ`. -/
theorem witsenhausenECost_eq_optimalECost_of_witsenhausenCost_eq {k σ : ℝ} (hk : k ≠ 0)
    (hσ : σ ≠ 0) {f g : ℝ → ℝ} (hopt : witsenhausenCost k σ f g = optimalCost k σ) :
    witsenhausenECost k σ f g = optimalECost k σ := by
  have hne : witsenhausenECost k σ f g ≠ ⊤ := by
    intro htop
    have h0 : witsenhausenCost k σ f g = 0 := by simp [witsenhausenCost, htop]
    linarith [optimalCost_pos_of_ne_zero hk hσ]
  rw [← ofReal_witsenhausenCost hne, ← ofReal_optimalCost k σ]
  exact congr_arg ENNReal.ofReal hopt

/-- For `k ≠ 0` and `σ ≠ 0`, real-valued Wu–Verdú optimality `wuVerduObj k σ Q = optimalCost k σ`
automatically implies extended optimality `wuVerduEObj k σ Q = optimalECost k σ`. -/
theorem wuVerduEObj_eq_optimalECost_of_wuVerduObj_eq {k σ : ℝ} (hk : k ≠ 0) (hσ : σ ≠ 0)
    {Q : Measure ℝ} (hopt : wuVerduObj k σ Q = optimalCost k σ) :
    wuVerduEObj k σ Q = optimalECost k σ := by
  have hne : wuVerduEObj k σ Q ≠ ⊤ := by
    intro htop
    have h0 : wuVerduObj k σ Q = 0 := by simp [wuVerduObj, htop]
    linarith [optimalCost_pos_of_ne_zero hk hσ]
  rw [← ENNReal.ofReal_toReal hne, ← ofReal_optimalCost k σ]
  exact congr_arg ENNReal.ofReal hopt

/-- If `(f, g)` is a globally optimal measurable policy pair, then `f` minimizes `reducedECost`. -/
lemma reducedECost_eq_optimalECost_of_optimal_pair (k σ : ℝ) {f g : ℝ → ℝ}
    (hfm : Measurable f) (hgm : Measurable g)
    (hopt : witsenhausenECost k σ f g = optimalECost k σ) :
    reducedECost k σ f = optimalECost k σ :=
  le_antisymm ((reducedECost_le k σ f hgm).trans_eq hopt) (optimalECost_le_reducedECost k σ hfm)

/-- If `f` is a globally optimal measurable Stage 1 policy, then its induced distribution
`(stateMeasure σ).map f` is globally optimal in the Wu–Verdú objective (for all `k, σ : ℝ`). -/
theorem wuVerduEObj_map_eq_optimalECost_of_optimal (k σ : ℝ) {f : ℝ → ℝ} (hf : Measurable f)
    (hopt : reducedECost k σ f = optimalECost k σ) :
    wuVerduEObj k σ ((stateMeasure σ).map f) = optimalECost k σ := by
  set Q := (stateMeasure σ).map f
  have hQprob : IsProbabilityMeasure Q := ⟨by simp [Q, Measure.map_apply hf MeasurableSet.univ]⟩
  by_cases hσ : σ = 0
  · subst hσ
    rw [optimalECost_zero_right] at hopt ⊢
    have hQdir : Q = Measure.dirac (f 0) := by
      rw [show Q = (stateMeasure 0).map f from rfl, stateMeasure_zero, Measure.map_dirac' hf]
    by_cases hk : k = 0
    · subst hk
      rw [wuVerduEObj, hQdir]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, ENNReal.ofReal_zero,
        zero_mul, zero_add]
      refine le_antisymm ?_ zero_le
      refine (gaussianEMMSEWithVar_le (Measure.dirac (f 0)) 1 measurable_const
        (g := fun _ ↦ f 0)).trans_eq ?_
      rw [lintegral_prod _ (by fun_prop)]
      simp
    · rw [reducedECost_eq_add_gaussianEMMSE k 0 hf, add_eq_zero] at hopt
      have hf0 : f 0 = 0 := by
        have h1 : stage1ECost k 0 f = 0 := hopt.1
        rw [stage1ECost, stateMeasure_zero, lintegral_dirac' _ (by fun_prop)] at h1
        have hle : k ^ 2 * (f 0 - 0) ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.mp h1
        have hsq : (f 0) ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right (by simpa using hle)
          (sq_pos_of_ne_zero hk)
        exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
      rw [wuVerduEObj, stateMeasure_zero, hQdir, hf0, eWassersteinSq_self, mul_zero, zero_add]
      refine le_antisymm ?_ zero_le
      refine (gaussianEMMSEWithVar_le (Measure.dirac 0) 1 measurable_zero).trans_eq ?_
      rw [lintegral_prod _ (by fun_prop)]
      simp
  · apply le_antisymm
    · calc
        wuVerduEObj k σ Q
          = reducedECost k σ (monotoneRearrangement σ f) :=
            (reducedECost_monotoneTransport k hσ Q).symm
        _ ≤ reducedECost k σ f := reducedECost_monotoneRearrangement_le k hσ hf
        _ = optimalECost k σ := hopt
    · rw [optimalECost_eq_iInf_wuVerduEObj]
      exact iInf₂_le Q hQprob

/-- Real-valued version of `wuVerduEObj_map_eq_optimalECost_of_optimal`. -/
theorem wuVerduObj_map_eq_optimalCost_of_optimal (k σ : ℝ) {f : ℝ → ℝ} (hf : Measurable f)
    (hopt : reducedECost k σ f = optimalECost k σ) :
    wuVerduObj k σ ((stateMeasure σ).map f) = optimalCost k σ := by
  rw [wuVerduObj, optimalCost, wuVerduEObj_map_eq_optimalECost_of_optimal k σ hf hopt]

/-- **Stage 2 Person-by-Person Uniqueness:** if `f ∈ L²(N(0, σ²))` and measurable `g` attains
`witsenhausenECost k σ f g = reducedECost k σ f`, then `g` agrees Lebesgue-a.e. with
`gaussianBayesEstimator ((stateMeasure σ).map f)`. -/
theorem ae_eq_gaussianBayesEstimator_of_stage2_optimal (k σ : ℝ) {f g : ℝ → ℝ}
    (hfm : Measurable f) (hf : MemLp f 2 (stateMeasure σ)) (hgm : Measurable g)
    (hopt : witsenhausenECost k σ f g = reducedECost k σ f) :
    g =ᵐ[volume] gaussianBayesEstimator ((stateMeasure σ).map f) := by
  set Q := (stateMeasure σ).map f
  have hQprob : IsProbabilityMeasure Q := ⟨by simp [Q, Measure.map_apply hfm MeasurableSet.univ]⟩
  have hQL2 : MemLp id 2 Q := (memLp_map_measure_iff (by fun_prop) hfm.aemeasurable).mpr hf
  have hstage1_ne_top : stage1ECost k σ f ≠ ⊤ := (stage1ECost_lt_top k σ hf).ne
  have hstage2_eq : stage2ECost σ f g = gaussianEMMSE Q := by
    rw [witsenhausenECost_eq_add k σ hfm g, reducedECost_eq_add_gaussianEMMSE k σ hfm] at hopt
    exact (ENNReal.add_right_inj hstage1_ne_top).mp hopt
  have hprod : Q.prod (gaussianReal 0 1) = (jointMeasure σ).map (Prod.map f id) := by
    rw [show Q.prod (gaussianReal 0 1) = ((stateMeasure σ).map f).prod noiseMeasure from rfl,
      jointMeasure, ← Measure.map_prod_map (stateMeasure σ) noiseMeasure hfm measurable_id,
      Measure.map_id]
  refine ae_eq_gaussianBayesEstimator_of_eq_gaussianEMMSE Q hQL2 hgm ?_
  rw [hprod, lintegral_map (by fun_prop) (by fun_prop)]
  exact hstage2_eq

/-- **Stage 2 Uniqueness for Globally Optimal Policy Pairs:** for `k ≠ 0` and any globally optimal
measurable pair `(f, g)` (`witsenhausenECost k σ f g = optimalECost k σ`), `g` agrees Lebesgue-a.e.
with `gaussianBayesEstimator ((stateMeasure σ).map f)`. -/
theorem ae_eq_gaussianBayesEstimator_of_optimal_pair {k : ℝ} (hk : k ≠ 0) (σ : ℝ) {f g : ℝ → ℝ}
    (hfm : Measurable f) (hgm : Measurable g)
    (hopt : witsenhausenECost k σ f g = optimalECost k σ) :
    g =ᵐ[volume] gaussianBayesEstimator ((stateMeasure σ).map f) := by
  have hfin : witsenhausenECost k σ f g ≠ ⊤ := hopt.trans_lt (optimalECost_lt_top k σ) |>.ne
  have hf_L2 : MemLp f 2 (stateMeasure σ) :=
    (memLp_of_witsenhausenECost_ne_top hk hfm hgm hfin).1
  have hred_eq : witsenhausenECost k σ f g = reducedECost k σ f :=
    le_antisymm (hopt.le.trans (optimalECost_le_reducedECost k σ hfm))
      (reducedECost_le k σ f hgm)
  exact ae_eq_gaussianBayesEstimator_of_stage2_optimal k σ hfm hf_L2 hgm hred_eq

/-- Helper: `stateMeasure σ` and `volume` are mutually absolutely continuous for `σ ≠ 0`. -/
lemma volume_absolutelyContinuous_stateMeasure {σ : ℝ} (hσ : σ ≠ 0) :
    volume ≪ stateMeasure σ := by
  have hv : (NNReal.mk (σ ^ 2) (sq_nonneg σ)) ≠ 0 := by
    intro h
    have : σ ^ 2 = 0 := congr_arg NNReal.toReal h
    exact hσ (sq_eq_zero_iff.mp this)
  exact gaussianReal_absolutelyContinuous' 0 hv

lemma stateMeasure_absolutelyContinuous_volume {σ : ℝ} (hσ : σ ≠ 0) :
    stateMeasure σ ≪ volume := by
  have hv : (NNReal.mk (σ ^ 2) (sq_nonneg σ)) ≠ 0 := by
    intro h
    have : σ ^ 2 = 0 := congr_arg NNReal.toReal h
    exact hσ (sq_eq_zero_iff.mp this)
  exact gaussianReal_absolutelyContinuous 0 hv

/-- **Stage 1 Person-by-Person Optimality (Pointwise Minimization):** if `f` minimizes
`f' ↦ witsenhausenECost k σ f' g` among all measurable policies with finite total cost, and `g`
has Lebesgue-a.e. linear growth, then for `stateMeasure σ`-a.e. `x : ℝ`, `f x` globally minimizes
`u ↦ stage1PointwiseCost k g x u`. -/
theorem ae_isMinOn_stage1PointwiseCost_of_stage1_optimal (k σ : ℝ) {f g : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    {A B : ℝ} (hA : 0 ≤ A) (hbound : ∀ᵐ y ∂volume, |g y| ≤ A * |y| + B)
    (hfin : witsenhausenECost k σ f g ≠ ⊤)
    (hmin : ∀ f' : ℝ → ℝ, Measurable f' →
      witsenhausenECost k σ f g ≤ witsenhausenECost k σ f' g) :
    ∀ᵐ x ∂(stateMeasure σ), ∀ u : ℝ,
      stage1PointwiseCost k g x (f x) ≤ stage1PointwiseCost k g x u := by
  have hcont_psi : Continuous (gaussianCondRisk g) :=
    ((analyticOnNhd_gaussianCondRisk_of_ae_linear_bound hg hA hbound).contDiff (n := ⊤)).continuous
  have hmeas_L : ∀ h : ℝ → ℝ, Measurable h →
      Measurable fun x : ℝ ↦ stage1PointwiseCost k g x (h x) := fun h hh ↦
    (measurable_const.mul ((hh.sub measurable_id).pow_const 2)).add (hcont_psi.measurable.comp hh)
  -- For every fixed `q : ℚ`, `L(x, f x) ≤ L(x, q)` holds a.e.
  have hrat : ∀ q : ℚ, ∀ᵐ x ∂(stateMeasure σ),
      stage1PointwiseCost k g x (f x) ≤ stage1PointwiseCost k g x (q : ℝ) := by
    intro q
    set E : Set ℝ := {x : ℝ | stage1PointwiseCost k g x (q : ℝ) < stage1PointwiseCost k g x (f x)}
    have hE_meas : MeasurableSet E :=
      measurableSet_lt (hmeas_L (fun _ ↦ (q : ℝ)) measurable_const) (hmeas_L f hf)
    rw [ae_iff]
    have hcompl : {x : ℝ | ¬ stage1PointwiseCost k g x (f x) ≤ stage1PointwiseCost k g x (q : ℝ)} =
        E := by
      ext x; simp [E]
    rw [hcompl]
    by_contra hE_pos
    let f' : ℝ → ℝ := fun x ↦ by classical exact if x ∈ E then (q : ℝ) else f x
    have hf'_meas : Measurable f' := Measurable.ite hE_meas measurable_const hf
    have hle_pt : ∀ x : ℝ, stage1PointwiseCost k g x (f' x) ≤ stage1PointwiseCost k g x (f x) := by
      intro x
      dsimp only [f']
      split_ifs with hx
      · exact hx.le
      · exact le_rfl
    have hlt_pt : ∀ x ∈ E, stage1PointwiseCost k g x (f' x) < stage1PointwiseCost k g x (f x) := by
      intro x hx
      have hfx : f' x = (q : ℝ) := by simp [f', hx]
      rw [hfx]
      exact hx
    -- Strict inequality of lintegrals via splitting on `E` and `Eᶜ`
    have hcost_f : witsenhausenECost k σ f g =
        ∫⁻ x, ENNReal.ofReal (stage1PointwiseCost k g x (f x)) ∂(stateMeasure σ) :=
      witsenhausenECost_eq_lintegral_stage1PointwiseCost k σ hf hg hA hbound
    have hcost_f' : witsenhausenECost k σ f' g =
        ∫⁻ x, ENNReal.ofReal (stage1PointwiseCost k g x (f' x)) ∂(stateMeasure σ) :=
      witsenhausenECost_eq_lintegral_stage1PointwiseCost k σ hf'_meas hg hA hbound
    have hfin_int : Integrable (fun x : ℝ ↦ stage1PointwiseCost k g x (f x)) (stateMeasure σ) := by
      refine ⟨(hmeas_L f hf).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      have heq : (fun x : ℝ ↦ ‖stage1PointwiseCost k g x (f x)‖ₑ) =
          fun x ↦ ENNReal.ofReal (stage1PointwiseCost k g x (f x)) := by
        ext x; rw [Real.eNorm_eq_ofReal (stage1PointwiseCost_nonneg k g x (f x))]
      rw [heq, ← hcost_f]
      exact lt_top_iff_ne_top.mpr hfin
    have hfin_int' : Integrable (fun x : ℝ ↦ stage1PointwiseCost k g x (f' x))
        (stateMeasure σ) := by
      refine hfin_int.mono' (hmeas_L f' hf'_meas).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (stage1PointwiseCost_nonneg k g x (f' x))]
      exact hle_pt x
    have hdiff_pos : 0 < ∫ x, (stage1PointwiseCost k g x (f x) - stage1PointwiseCost k g x (f' x))
        ∂(stateMeasure σ) := by
      rw [integral_pos_iff_support_of_nonneg (fun x ↦ sub_nonneg.mpr (hle_pt x))
        (hfin_int.sub hfin_int')]
      have hsub : E ⊆ Function.support
          (fun x ↦ stage1PointwiseCost k g x (f x) - stage1PointwiseCost k g x (f' x)) := by
        intro x hx
        simp only [Function.mem_support, ne_eq, sub_eq_zero]
        exact (hlt_pt x hx).ne'
      exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hE_pos) (measure_mono hsub)
    rw [integral_sub hfin_int hfin_int'] at hdiff_pos
    have hlt_real : witsenhausenCost k σ f' g < witsenhausenCost k σ f g := by
      rw [witsenhausenCost_eq_integral_stage1PointwiseCost k σ hf'_meas hg hA hbound,
        witsenhausenCost_eq_integral_stage1PointwiseCost k σ hf hg hA hbound]
      linarith
    have hfin'_ne_top : witsenhausenECost k σ f' g ≠ ⊤ := by
      rw [hcost_f', ← ofReal_integral_eq_lintegral_ofReal hfin_int'
        (ae_of_all _ fun x ↦ stage1PointwiseCost_nonneg k g x (f' x))]
      exact ENNReal.ofReal_ne_top
    have hle_real : witsenhausenCost k σ f g ≤ witsenhausenCost k σ f' g :=
      ENNReal.toReal_mono hfin'_ne_top (hmin f' hf'_meas)
    linarith
  -- Intersect over countable `ℚ` and extend to all `u : ℝ` by continuity
  have hall_rat : ∀ᵐ x ∂(stateMeasure σ), ∀ q : ℚ,
      stage1PointwiseCost k g x (f x) ≤ stage1PointwiseCost k g x (q : ℝ) :=
    ae_all_iff.mpr hrat
  filter_upwards [hall_rat] with x hx u
  have hcont_u : Continuous (fun t : ℝ ↦ stage1PointwiseCost k g x t) :=
    (continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).add hcont_psi
  have hclosed : IsClosed {t : ℝ | stage1PointwiseCost k g x (f x) ≤ stage1PointwiseCost k g x t} :=
    isClosed_le continuous_const hcont_u
  have hdense_sub : Set.range (Rat.cast : ℚ → ℝ) ⊆
      {t : ℝ | stage1PointwiseCost k g x (f x) ≤ stage1PointwiseCost k g x t} := by
    rintro _ ⟨q, rfl⟩
    exact hx q
  exact hclosed.closure_subset_iff.mpr hdense_sub (Rat.denseRange_cast u)

/-- **Pointwise Stage 1 Optimality for Global Minimizers:** for `k ≠ 0` and any measurable global
minimizer `f` (`reducedECost k σ f = optimalECost k σ`), with `g* = gaussianBayesEstimator Q*`,
for `stateMeasure σ`-a.e. `x : ℝ`, `f x` globally minimizes `u ↦ stage1PointwiseCost k g* x u`. -/
theorem ae_isMinOn_stage1PointwiseCost_of_optimal {k : ℝ} (hk : k ≠ 0) (σ : ℝ) {f : ℝ → ℝ}
    (hf : Measurable f) (hopt : reducedECost k σ f = optimalECost k σ) :
    ∀ᵐ x ∂(stateMeasure σ), ∀ u : ℝ,
      stage1PointwiseCost k (gaussianBayesEstimator ((stateMeasure σ).map f)) x (f x) ≤
        stage1PointwiseCost k (gaussianBayesEstimator ((stateMeasure σ).map f)) x u := by
  have hfin_red : reducedECost k σ f ≠ ⊤ := hopt.trans_lt (optimalECost_lt_top k σ) |>.ne
  have h1fin : stage1ECost k σ f ≠ ⊤ := by
    rw [reducedECost_eq_add_gaussianEMMSE k σ hf] at hfin_red
    exact (ENNReal.add_ne_top.mp hfin_red).1
  have hf_L2 : MemLp f 2 (stateMeasure σ) := memLp_of_stage1ECost_ne_top hk hf h1fin
  set Q := (stateMeasure σ).map f
  have hQprob : IsProbabilityMeasure Q := ⟨by simp [Q, Measure.map_apply hf MeasurableSet.univ]⟩
  set g := gaussianBayesEstimator Q
  obtain ⟨A, B, hA, _, hbound⟩ := exists_linear_bound_gaussianBayesEstimator Q
  have hw_eq : witsenhausenECost k σ f g = optimalECost k σ := by
    rw [← reducedECost_eq_bayesEstimator k σ hf hf_L2, hopt]
  refine ae_isMinOn_stage1PointwiseCost_of_stage1_optimal k σ hf
    (measurable_gaussianBayesEstimator Q) hA (ae_of_all _ hbound)
    (hw_eq ▸ (optimalECost_lt_top k σ).ne) ?_
  intro f' hf'
  rw [hw_eq]
  exact optimalECost_le k σ hf' (measurable_gaussianBayesEstimator Q)

/-- **Euler–Lagrange First-Order Necessary Condition (a.e. form):** for `k ≠ 0` and any measurable
global minimizer `f`, `eulerLagrangeMap k g* (f x) = x` for `stateMeasure σ`-a.e. `x : ℝ`. -/
theorem ae_eulerLagrange_of_optimal {k : ℝ} (hk : k ≠ 0) (σ : ℝ) {f : ℝ → ℝ}
    (hf : Measurable f) (hopt : reducedECost k σ f = optimalECost k σ) :
    ∀ᵐ x ∂(stateMeasure σ),
      eulerLagrangeMap k (gaussianBayesEstimator ((stateMeasure σ).map f)) (f x) = x := by
  set Q := (stateMeasure σ).map f
  have hQprob : IsProbabilityMeasure Q := ⟨by simp [Q, Measure.map_apply hf MeasurableSet.univ]⟩
  filter_upwards [ae_isMinOn_stage1PointwiseCost_of_optimal hk σ hf hopt] with x hx
  have hmin : IsLocalMin (fun t : ℝ ↦ stage1PointwiseCost k (gaussianBayesEstimator Q) x t) (f x) :=
    Eventually.of_forall hx
  have hzero : 2 * k ^ 2 * (f x - x) +
      deriv (gaussianCondRisk (gaussianBayesEstimator Q)) (f x) = 0 :=
    hmin.hasDerivAt_eq_zero (hasDerivAt_stage1PointwiseCost k Q x (f x))
  have hk2 : (2 * k ^ 2 : ℝ) ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hk)
  unfold eulerLagrangeMap
  field_simp
  linarith

/-- **Witsenhausen's Euler–Lagrange Equation (1968, Eq. 17):** for `k ≠ 0` and any measurable
global minimizer `f`, for `stateMeasure σ`-a.e. `x : ℝ`,
`k² (f(x) - x) + E[(f(x) - g*(f(x) + V)) (1 - (g*)'(f(x) + V))] = 0`. -/
theorem ae_witsenhausen_eulerLagrange_of_optimal {k : ℝ} (hk : k ≠ 0) (σ : ℝ) {f : ℝ → ℝ}
    (hf : Measurable f) (hopt : reducedECost k σ f = optimalECost k σ) :
    ∀ᵐ x ∂(stateMeasure σ),
      let g := gaussianBayesEstimator ((stateMeasure σ).map f)
      k ^ 2 * (f x - x) +
        ∫ v, (f x - g (f x + v)) * (1 - deriv g (f x + v)) ∂(gaussianReal 0 1) = 0 := by
  set Q := (stateMeasure σ).map f
  have hQprob : IsProbabilityMeasure Q := ⟨by simp [Q, Measure.map_apply hf MeasurableSet.univ]⟩
  filter_upwards [ae_eulerLagrange_of_optimal hk σ hf hopt] with x hx
  rw [eulerLagrangeMap_bayesEstimator_eq k Q (f x)] at hx
  have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk
  dsimp only
  have h1 : (∫ v, (f x - gaussianBayesEstimator Q (f x + v)) *
      (1 - deriv (gaussianBayesEstimator Q) (f x + v)) ∂(gaussianReal 0 1)) / k ^ 2 = x - f x := by
    linarith
  have h2 := (div_eq_iff hk2).mp h1
  linarith

/-- Elementary second-order necessary condition at a global minimizer of a twice-differentiable
function on `ℝ`: if `∀ t, h u ≤ h t`, then `0 ≤ deriv (deriv h) u`. -/
private lemma deriv_deriv_nonneg_of_isMin {h : ℝ → ℝ} (hd1 : Differentiable ℝ h)
    (hd2 : Differentiable ℝ (deriv h)) {u : ℝ} (hmin : ∀ t : ℝ, h u ≤ h t) :
    0 ≤ deriv (deriv h) u := by
  have hloc : IsLocalMin h u := Eventually.of_forall hmin
  have hzero : deriv h u = 0 := hloc.deriv_eq_zero
  by_contra hneg
  push Not at hneg
  have hslope : Tendsto (fun t : ℝ ↦ (deriv h (u + t) - deriv h u) / t) (𝓝[>] 0)
      (𝓝 (deriv (deriv h) u)) := by
    have := (hd2 u).hasDerivAt.tendsto_slope_zero_right
    simpa [smul_eq_mul, inv_mul_eq_div] using this
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, (deriv h (u + t) - deriv h u) / t < 0 :=
    hslope.eventually (Iio_mem_nhds hneg)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  have hneg_on : ∀ c ∈ Set.Ioo u (u + δ / 2), deriv h c < 0 := by
    intro c hc
    set t := c - u
    have ht_pos : 0 < t := sub_pos.mpr hc.1
    have ht_lt : t < δ := by linarith [hc.2]
    have hmem : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact ht_lt
    have hlt := hδ hmem ht_pos
    rw [hzero, sub_zero, show u + t = c by ring, div_lt_iff₀ ht_pos, zero_mul] at hlt
    exact hlt
  have hmvt := exists_deriv_eq_slope h (show u < u + δ / 2 by linarith)
    (hd1.continuous.continuousOn) (hd1.differentiableOn)
  obtain ⟨c, hc_mem, hc_eq⟩ := hmvt
  have hslope_nn : 0 ≤ deriv h c := by
    rw [hc_eq]
    exact div_nonneg (sub_nonneg.mpr (hmin (u + δ / 2))) (by linarith)
  linarith [hneg_on c hc_mem]

/-- **Second-Order Euler–Lagrange Necessary Condition:** for `k ≠ 0` and any measurable global
minimizer `f`, `0 ≤ deriv (eulerLagrangeMap k g*) (f x)` for `stateMeasure σ`-a.e. `x : ℝ`. -/
theorem ae_deriv_eulerLagrangeMap_nonneg_of_optimal {k : ℝ} (hk : k ≠ 0) (σ : ℝ) {f : ℝ → ℝ}
    (hf : Measurable f) (hopt : reducedECost k σ f = optimalECost k σ) :
    ∀ᵐ x ∂(stateMeasure σ),
      0 ≤ deriv (eulerLagrangeMap k (gaussianBayesEstimator ((stateMeasure σ).map f))) (f x) := by
  set Q := (stateMeasure σ).map f
  have hQprob : IsProbabilityMeasure Q := ⟨by simp [Q, Measure.map_apply hf MeasurableSet.univ]⟩
  set g := gaussianBayesEstimator Q
  filter_upwards [ae_isMinOn_stage1PointwiseCost_of_optimal hk σ hf hopt] with x hx
  have hd_eq : deriv (fun t : ℝ ↦ stage1PointwiseCost k g x t) =
      fun t ↦ 2 * k ^ 2 * (eulerLagrangeMap k g t - x) :=
    funext fun t ↦ deriv_stage1PointwiseCost_eq hk Q x t
  have hd1 : Differentiable ℝ (fun t : ℝ ↦ stage1PointwiseCost k g x t) :=
    fun t ↦ (hasDerivAt_stage1PointwiseCost k Q x t).differentiableAt
  have hd2 : Differentiable ℝ (deriv (fun t : ℝ ↦ stage1PointwiseCost k g x t)) := by
    rw [hd_eq]
    exact ((differentiable_eulerLagrangeMap k Q).sub_const x).const_mul (2 * k ^ 2)
  have hdd := deriv_deriv_nonneg_of_isMin hd1 hd2 hx
  rw [hd_eq] at hdd
  have hderiv_mul : HasDerivAt (fun t : ℝ ↦ 2 * k ^ 2 * (eulerLagrangeMap k g t - x))
      (2 * k ^ 2 * deriv (eulerLagrangeMap k g) (f x)) (f x) := by
    have hΦ := ((differentiable_eulerLagrangeMap k Q (f x)).hasDerivAt).sub_const x
    exact hΦ.const_mul (2 * k ^ 2)
  rw [hderiv_mul.deriv] at hdd
  have hk2_pos : 0 < 2 * k ^ 2 := by positivity
  nlinarith

/-- **Real-Analyticity of Stage 2 Conditional Risk for Any Optimal Pair:** for `k ≠ 0` and any
globally optimal measurable pair `(f, g)` (with no pointwise growth assumption on `g`),
`gaussianCondRisk g` agrees everywhere with `gaussianCondRisk (gaussianBayesEstimator Q*)` and is
real-analytic on `ℝ`. -/
theorem analyticOnNhd_gaussianCondRisk_of_optimal_pair {k : ℝ} (hk : k ≠ 0) (σ : ℝ)
    {f g : ℝ → ℝ} (hfm : Measurable f) (hgm : Measurable g)
    (hopt : witsenhausenECost k σ f g = optimalECost k σ) :
    AnalyticOnNhd ℝ (gaussianCondRisk g) Set.univ := by
  have hQprob : IsProbabilityMeasure ((stateMeasure σ).map f) :=
    ⟨by simp [Measure.map_apply hfm MeasurableSet.univ]⟩
  have hae := ae_eq_gaussianBayesEstimator_of_optimal_pair hk σ hfm hgm hopt
  have hfun : gaussianCondRisk g =
      gaussianCondRisk (gaussianBayesEstimator ((stateMeasure σ).map f)) :=
    funext fun u ↦ gaussianCondRisk_congr_ae hae u
  rw [hfun]
  exact analyticOnNhd_gaussianCondRisk_bayesEstimator ((stateMeasure σ).map f)

/-- **Real-Analyticity of the Euler–Lagrange Map for Any Optimal Pair:** for `k ≠ 0` and any
globally optimal measurable pair `(f, g)`, `eulerLagrangeMap k g` is real-analytic on `ℝ`. -/
theorem analyticOnNhd_eulerLagrangeMap_of_optimal_pair {k : ℝ} (hk : k ≠ 0) (σ : ℝ)
    {f g : ℝ → ℝ} (hfm : Measurable f) (hgm : Measurable g)
    (hopt : witsenhausenECost k σ f g = optimalECost k σ) :
    AnalyticOnNhd ℝ (eulerLagrangeMap k g) Set.univ := by
  have hQprob : IsProbabilityMeasure ((stateMeasure σ).map f) :=
    ⟨by simp [Measure.map_apply hfm MeasurableSet.univ]⟩
  have hae := ae_eq_gaussianBayesEstimator_of_optimal_pair hk σ hfm hgm hopt
  have hfun : eulerLagrangeMap k g =
      eulerLagrangeMap k (gaussianBayesEstimator ((stateMeasure σ).map f)) :=
    funext fun u ↦ eulerLagrangeMap_congr_ae k hae u
  rw [hfun]
  exact analyticOnNhd_eulerLagrangeMap k ((stateMeasure σ).map f)

/-- **Pointwise Stage 1 Optimality for Globally Optimal Policy Pairs `(f, g)`:** for `k ≠ 0` and
any globally optimal measurable pair `(f, g)`, for `stateMeasure σ`-a.e. `x : ℝ`, `f x` globally
minimizes `u ↦ stage1PointwiseCost k g x u`. -/
theorem ae_isMinOn_stage1PointwiseCost_of_optimal_pair {k : ℝ} (hk : k ≠ 0) (σ : ℝ)
    {f g : ℝ → ℝ} (hfm : Measurable f) (hgm : Measurable g)
    (hopt : witsenhausenECost k σ f g = optimalECost k σ) :
    ∀ᵐ x ∂(stateMeasure σ), ∀ u : ℝ,
      stage1PointwiseCost k g x (f x) ≤ stage1PointwiseCost k g x u := by
  have hae := ae_eq_gaussianBayesEstimator_of_optimal_pair hk σ hfm hgm hopt
  have hred := reducedECost_eq_optimalECost_of_optimal_pair k σ hfm hgm hopt
  filter_upwards [ae_isMinOn_stage1PointwiseCost_of_optimal hk σ hfm hred] with x hx u
  simpa only [stage1PointwiseCost_congr_ae k hae] using hx u

/-- **First-Order Euler–Lagrange Equation for Globally Optimal Policy Pairs `(f, g)`:** for `k ≠ 0`
and any globally optimal measurable pair `(f, g)`, `eulerLagrangeMap k g (f x) = x` for
`stateMeasure σ`-a.e. `x : ℝ`. -/
theorem ae_eulerLagrange_of_optimal_pair {k : ℝ} (hk : k ≠ 0) (σ : ℝ) {f g : ℝ → ℝ}
    (hfm : Measurable f) (hgm : Measurable g)
    (hopt : witsenhausenECost k σ f g = optimalECost k σ) :
    ∀ᵐ x ∂(stateMeasure σ), eulerLagrangeMap k g (f x) = x := by
  have hae := ae_eq_gaussianBayesEstimator_of_optimal_pair hk σ hfm hgm hopt
  have hred := reducedECost_eq_optimalECost_of_optimal_pair k σ hfm hgm hopt
  filter_upwards [ae_eulerLagrange_of_optimal hk σ hfm hred] with x hx
  rwa [eulerLagrangeMap_congr_ae k hae]

/-- **Second-Order Euler–Lagrange Condition for Globally Optimal Policy Pairs `(f, g)`:** for
`k ≠ 0` and any globally optimal measurable pair `(f, g)`, `0 ≤ deriv (eulerLagrangeMap k g) (f x)`
for `stateMeasure σ`-a.e. `x : ℝ`. -/
theorem ae_deriv_eulerLagrangeMap_nonneg_of_optimal_pair {k : ℝ} (hk : k ≠ 0) (σ : ℝ)
    {f g : ℝ → ℝ} (hfm : Measurable f) (hgm : Measurable g)
    (hopt : witsenhausenECost k σ f g = optimalECost k σ) :
    ∀ᵐ x ∂(stateMeasure σ), 0 ≤ deriv (eulerLagrangeMap k g) (f x) := by
  have hae := ae_eq_gaussianBayesEstimator_of_optimal_pair hk σ hfm hgm hopt
  have hred := reducedECost_eq_optimalECost_of_optimal_pair k σ hfm hgm hopt
  have hfun : eulerLagrangeMap k g =
      eulerLagrangeMap k (gaussianBayesEstimator ((stateMeasure σ).map f)) :=
    funext fun u ↦ eulerLagrangeMap_congr_ae k hae u
  rw [hfun]
  exact ae_deriv_eulerLagrangeMap_nonneg_of_optimal hk σ hfm hred

/-! ### Section 3: Strict Monotonicity, A.e. Monotonicity, Left Inverse & Atomlessness -/

/-- Helper: any Lebesgue-a.e. property holds at some point of every nonempty open interval. -/
private lemma exists_mem_Ioo_of_ae_volume {P : ℝ → Prop} (hae : ∀ᵐ x ∂volume, P x) {a b : ℝ}
    (hab : a < b) : ∃ x ∈ Set.Ioo a b, P x := by
  have hvol : volume (Set.Ioo a b) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
  have hnot : ¬ volume (Set.Ioo a b ∩ {x | P x}) = 0 := by
    intro h0
    have hsub : Set.Ioo a b ⊆ (Set.Ioo a b ∩ {x | P x}) ∪ {x | ¬ P x} := by
      intro x hx
      by_cases h : P x
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr h
    have hle : volume (Set.Ioo a b) ≤ 0 := by
      calc
        volume (Set.Ioo a b)
          ≤ volume (Set.Ioo a b ∩ {x | P x}) + volume {x | ¬ P x} :=
            (measure_mono hsub).trans (measure_union_le _ _)
        _ = 0 + 0 := by rw [h0, ae_iff.mp hae]
        _ = 0 := add_zero 0
    exact hvol (le_antisymm hle zero_le)
  obtain ⟨x, hx1, hx2⟩ := nonempty_of_measure_ne_zero hnot
  exact ⟨x, hx1, hx2⟩

/-- **Strict Monotonicity of Every Monotone Global Minimizer:** for `k ≠ 0` and `σ ≠ 0`, EVERY
globally `Monotone` minimizer `f` of `reducedECost k σ` is strictly increasing (`StrictMono f`)
everywhere on `ℝ`. -/
theorem strictMono_of_monotone_optimal {k σ : ℝ} (hk : k ≠ 0) (hσ : σ ≠ 0) {f : ℝ → ℝ}
    (hf_mono : Monotone f) (hopt : reducedECost k σ f = optimalECost k σ) :
    StrictMono f := by
  set Q := (stateMeasure σ).map f
  set Φ := eulerLagrangeMap k (gaussianBayesEstimator Q)
  have hae_vol : ∀ᵐ x ∂volume, Φ (f x) = x :=
    (volume_absolutelyContinuous_stateMeasure hσ)
      (ae_eulerLagrange_of_optimal hk σ hf_mono.measurable hopt)
  intro x₁ x₂ hlt
  refine lt_of_le_of_ne (hf_mono hlt.le) fun heq ↦ ?_
  set m := (x₁ + x₂) / 2
  have h1 : x₁ < m := by dsimp only [m]; linarith
  have h2 : m < x₂ := by dsimp only [m]; linarith
  obtain ⟨a, ha_mem, ha_eq⟩ := exists_mem_Ioo_of_ae_volume hae_vol h1
  obtain ⟨b, hb_mem, hb_eq⟩ := exists_mem_Ioo_of_ae_volume hae_vol h2
  have hfa : f a = f x₁ :=
    le_antisymm (heq ▸ hf_mono (ha_mem.2.trans h2).le) (hf_mono ha_mem.1.le)
  have hfb : f b = f x₁ :=
    le_antisymm (heq ▸ hf_mono hb_mem.2.le) (hf_mono (h1.trans hb_mem.1).le)
  have hab : a = b := by rw [← ha_eq, ← hb_eq, hfa, hfb]
  linarith [ha_mem.2, hb_mem.1]

/-- Real-valued version of `strictMono_of_monotone_optimal` (requires no a priori `L²` hypothesis,
since `optimalCost k σ > 0` for `k ≠ 0, σ ≠ 0`). -/
theorem strictMono_of_monotone_optimal_real {k σ : ℝ} (hk : k ≠ 0) (hσ : σ ≠ 0) {f : ℝ → ℝ}
    (hf_mono : Monotone f) (hopt : reducedCost k σ f = optimalCost k σ) :
    StrictMono f :=
  strictMono_of_monotone_optimal hk hσ hf_mono
    (reducedECost_eq_optimalECost_of_reducedCost_eq hk hσ hopt)

/-- Helper: any full-Lebesgue-measure set `S ⊆ ℝ` admits sequences approaching any `x : ℝ`
strictly from the left and strictly from the right. -/
private lemma exists_seq_lt_tendsto_of_ae {P : ℝ → Prop} (hae : ∀ᵐ x ∂volume, P x) (x : ℝ) :
    ∃ u : ℕ → ℝ, (∀ n, u n < x) ∧ (∀ n, P (u n)) ∧ Tendsto u atTop (𝓝 x) := by
  have hex : ∀ n : ℕ, ∃ y ∈ Set.Ioo (x - 1 / ((n : ℝ) + 1)) x, P y := fun n ↦
    exists_mem_Ioo_of_ae_volume hae (sub_lt_self x (by positivity))
  choose u hu_mem hu_P using hex
  refine ⟨u, fun n ↦ (hu_mem n).2, hu_P, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun n : ℕ ↦ x - 1 / ((n : ℝ) + 1)) (h := fun _ ↦ x) ?_ tendsto_const_nhds
    (fun n ↦ (hu_mem n).1.le) (fun n ↦ (hu_mem n).2.le)
  simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

private lemma exists_seq_gt_tendsto_of_ae {P : ℝ → Prop} (hae : ∀ᵐ x ∂volume, P x) (x : ℝ) :
    ∃ u : ℕ → ℝ, (∀ n, x < u n) ∧ (∀ n, P (u n)) ∧ Tendsto u atTop (𝓝 x) := by
  have hex : ∀ n : ℕ, ∃ y ∈ Set.Ioo x (x + 1 / ((n : ℝ) + 1)), P y := fun n ↦
    exists_mem_Ioo_of_ae_volume hae (lt_add_of_pos_right x (by positivity))
  choose u hu_mem hu_P using hex
  refine ⟨u, fun n ↦ (hu_mem n).1, hu_P, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun _ ↦ x) (h := fun n : ℕ ↦ x + 1 / ((n : ℝ) + 1)) tendsto_const_nhds ?_
    (fun n ↦ (hu_mem n).1.le) (fun n ↦ (hu_mem n).2.le)
  simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

/-- For every `Monotone` global minimizer `f`, the real-analytic Euler–Lagrange map `Φ` satisfies
`Φ (Function.leftLim f x) = x` at EVERY `x : ℝ`. -/
theorem eulerLagrangeMap_leftLim_eq_of_monotone_optimal {k σ : ℝ} (hk : k ≠ 0) (hσ : σ ≠ 0)
    {f : ℝ → ℝ} (hf_mono : Monotone f) (hopt : reducedECost k σ f = optimalECost k σ) (x : ℝ) :
    eulerLagrangeMap k (gaussianBayesEstimator ((stateMeasure σ).map f))
      (Function.leftLim f x) = x := by
  set Q := (stateMeasure σ).map f
  have hQprob : IsProbabilityMeasure Q :=
    ⟨by simp [Q, Measure.map_apply hf_mono.measurable MeasurableSet.univ]⟩
  set Φ := eulerLagrangeMap k (gaussianBayesEstimator Q)
  have hae_vol : ∀ᵐ t ∂volume, Φ (f t) = t :=
    (volume_absolutelyContinuous_stateMeasure hσ)
      (ae_eulerLagrange_of_optimal hk σ hf_mono.measurable hopt)
  obtain ⟨u, hu_lt, hu_eq, hu_tend⟩ := exists_seq_lt_tendsto_of_ae hae_vol x
  have hu_within : Tendsto u atTop (𝓝[<] x) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_tend (Eventually.of_forall hu_lt)
  have hf_tend : Tendsto (f ∘ u) atTop (𝓝 (Function.leftLim f x)) :=
    (hf_mono.tendsto_leftLim x).comp hu_within
  have hΦ_tend : Tendsto (fun n ↦ Φ (f (u n))) atTop (𝓝 (Φ (Function.leftLim f x))) :=
    ((continuous_eulerLagrangeMap k Q).tendsto _).comp hf_tend
  have hΦ_eq : (fun n ↦ Φ (f (u n))) = u := funext hu_eq
  rw [hΦ_eq] at hΦ_tend
  exact tendsto_nhds_unique hΦ_tend hu_tend

/-- For every `Monotone` global minimizer `f`, the real-analytic Euler–Lagrange map `Φ` satisfies
`Φ (Function.rightLim f x) = x` at EVERY `x : ℝ`. -/
theorem eulerLagrangeMap_rightLim_eq_of_monotone_optimal {k σ : ℝ} (hk : k ≠ 0) (hσ : σ ≠ 0)
    {f : ℝ → ℝ} (hf_mono : Monotone f) (hopt : reducedECost k σ f = optimalECost k σ) (x : ℝ) :
    eulerLagrangeMap k (gaussianBayesEstimator ((stateMeasure σ).map f))
      (Function.rightLim f x) = x := by
  set Q := (stateMeasure σ).map f
  have hQprob : IsProbabilityMeasure Q :=
    ⟨by simp [Q, Measure.map_apply hf_mono.measurable MeasurableSet.univ]⟩
  set Φ := eulerLagrangeMap k (gaussianBayesEstimator Q)
  have hae_vol : ∀ᵐ t ∂volume, Φ (f t) = t :=
    (volume_absolutelyContinuous_stateMeasure hσ)
      (ae_eulerLagrange_of_optimal hk σ hf_mono.measurable hopt)
  obtain ⟨u, hu_gt, hu_eq, hu_tend⟩ := exists_seq_gt_tendsto_of_ae hae_vol x
  have hu_within : Tendsto u atTop (𝓝[>] x) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_tend (Eventually.of_forall hu_gt)
  have hf_tend : Tendsto (f ∘ u) atTop (𝓝 (Function.rightLim f x)) :=
    (hf_mono.tendsto_rightLim x).comp hu_within
  have hΦ_tend : Tendsto (fun n ↦ Φ (f (u n))) atTop (𝓝 (Φ (Function.rightLim f x))) :=
    ((continuous_eulerLagrangeMap k Q).tendsto _).comp hf_tend
  have hΦ_eq : (fun n ↦ Φ (f (u n))) = u := funext hu_eq
  rw [hΦ_eq] at hΦ_tend
  exact tendsto_nhds_unique hΦ_tend hu_tend

/-- For every `Monotone` global minimizer `f`, `Φ (f x) = x` holds at every continuity point `x`
of `f` (hence off the countable set of discontinuities of `f`). -/
theorem eulerLagrangeMap_eq_of_continuousAt_of_monotone_optimal {k σ : ℝ} (hk : k ≠ 0)
    (hσ : σ ≠ 0) {f : ℝ → ℝ} (hf_mono : Monotone f) (hopt : reducedECost k σ f = optimalECost k σ)
    {x : ℝ} (hx : ContinuousAt f x) :
    eulerLagrangeMap k (gaussianBayesEstimator ((stateMeasure σ).map f)) (f x) = x := by
  have hlim : Function.leftLim f x = f x :=
    tendsto_nhds_unique (hf_mono.tendsto_leftLim x) (hx.tendsto.mono_left nhdsWithin_le_nhds)
  simpa [hlim] using eulerLagrangeMap_leftLim_eq_of_monotone_optimal hk hσ hf_mono hopt x

/-- For any left-continuous `Monotone` global minimizer `f`, the real-analytic Euler–Lagrange map
`Φ = eulerLagrangeMap k g*` is an exact global left inverse of `f` (`Function.LeftInverse Φ f`). -/
theorem leftInverse_eulerLagrangeMap_of_leftContinuous_optimal {k σ : ℝ} (hk : k ≠ 0)
    (hσ : σ ≠ 0) {f : ℝ → ℝ} (hf_mono : Monotone f)
    (hleft : ∀ x : ℝ, ContinuousWithinAt f (Set.Iic x) x)
    (hopt : reducedECost k σ f = optimalECost k σ) :
    Function.LeftInverse
      (eulerLagrangeMap k (gaussianBayesEstimator ((stateMeasure σ).map f))) f := by
  intro x
  have hlim : Function.leftLim f x = f x :=
    tendsto_nhds_unique (hf_mono.tendsto_leftLim x)
      ((hleft x).tendsto.mono_left (nhdsWithin_mono x Iio_subset_Iic_self))
  simpa [hlim] using eulerLagrangeMap_leftLim_eq_of_monotone_optimal hk hσ hf_mono hopt x

/-- For any right-continuous `Monotone` global minimizer `f`, the real-analytic Euler–Lagrange map
`Φ = eulerLagrangeMap k g*` is an exact global left inverse of `f` (`Function.LeftInverse Φ f`). -/
theorem leftInverse_eulerLagrangeMap_of_rightContinuous_optimal {k σ : ℝ} (hk : k ≠ 0)
    (hσ : σ ≠ 0) {f : ℝ → ℝ} (hf_mono : Monotone f)
    (hright : ∀ x : ℝ, ContinuousWithinAt f (Set.Ici x) x)
    (hopt : reducedECost k σ f = optimalECost k σ) :
    Function.LeftInverse
      (eulerLagrangeMap k (gaussianBayesEstimator ((stateMeasure σ).map f))) f := by
  intro x
  have hlim : Function.rightLim f x = f x :=
    tendsto_nhds_unique (hf_mono.tendsto_rightLim x)
      ((hright x).tendsto.mono_left (nhdsWithin_mono x Ioi_subset_Ici_self))
  simpa [hlim] using eulerLagrangeMap_rightLim_eq_of_monotone_optimal hk hσ hf_mono hopt x

/-- For `σ ≠ 0` and any probability measure `Q`, `monotoneTransport (stateMeasure σ) Q` is
left-continuous everywhere on `ℝ`. -/
theorem continuousWithinAt_Iic_monotoneTransport_stateMeasure {σ : ℝ} (hσ : σ ≠ 0)
    (Q : Measure ℝ) (x : ℝ) :
    ContinuousWithinAt (monotoneTransport (stateMeasure σ) Q) (Set.Iic x) x := by
  have : NullSingletonClass (stateMeasure σ) := nullSingletonClass_stateMeasure hσ
  exact continuousWithinAt_Iic_monotoneTransport (stateMeasure σ) Q (cdf_stateMeasure_mem_Ioo hσ) x

/-- For `k ≠ 0, σ ≠ 0` and any globally optimal Wu–Verdú distribution `Q*`, the canonical optimal
monotone transport policy `f* = monotoneTransport (stateMeasure σ) Q*` is strictly increasing,
left-continuous, and has the real-analytic Euler–Lagrange map `Φ` as an exact global left inverse
(`Function.LeftInverse Φ f*`). -/
theorem leftInverse_eulerLagrangeMap_monotoneTransport {k σ : ℝ} (hk : k ≠ 0) (hσ : σ ≠ 0)
    {Q : Measure ℝ} [IsProbabilityMeasure Q] (hopt : wuVerduEObj k σ Q = optimalECost k σ) :
    Function.LeftInverse (eulerLagrangeMap k (gaussianBayesEstimator Q))
      (monotoneTransport (stateMeasure σ) Q) := by
  have : NullSingletonClass (stateMeasure σ) := nullSingletonClass_stateMeasure hσ
  have hf_mono : Monotone (monotoneTransport (stateMeasure σ) Q) :=
    monotone_monotoneTransport (stateMeasure σ) Q (cdf_stateMeasure_mem_Ioo hσ)
  have hf_opt : reducedECost k σ (monotoneTransport (stateMeasure σ) Q) = optimalECost k σ := by
    rw [reducedECost_monotoneTransport k hσ Q, hopt]
  have hmap : (stateMeasure σ).map (monotoneTransport (stateMeasure σ) Q) = Q :=
    map_monotoneTransport (stateMeasure σ) Q
  simpa only [hmap] using leftInverse_eulerLagrangeMap_of_leftContinuous_optimal hk hσ hf_mono
    (continuousWithinAt_Iic_monotoneTransport_stateMeasure hσ Q) hf_opt

/-- **Everywhere Pointwise Optimality at Left Limits:** for every `Monotone` global minimizer `f`
and EVERY `x : ℝ`, `Function.leftLim f x` globally minimizes `u ↦ stage1PointwiseCost k g* x u`. -/
theorem isMinOn_stage1PointwiseCost_leftLim_of_monotone_optimal {k σ : ℝ} (hk : k ≠ 0)
    (hσ : σ ≠ 0) {f : ℝ → ℝ} (hf_mono : Monotone f) (hopt : reducedECost k σ f = optimalECost k σ)
    (x u : ℝ) :
    stage1PointwiseCost k (gaussianBayesEstimator ((stateMeasure σ).map f)) x
        (Function.leftLim f x) ≤
      stage1PointwiseCost k (gaussianBayesEstimator ((stateMeasure σ).map f)) x u := by
  set Q := (stateMeasure σ).map f
  have hQprob : IsProbabilityMeasure Q :=
    ⟨by simp [Q, Measure.map_apply hf_mono.measurable MeasurableSet.univ]⟩
  set g := gaussianBayesEstimator Q
  have hcont_psi : Continuous (gaussianCondRisk g) :=
    (contDiff_gaussianCondRisk_bayesEstimator Q).continuous
  have hae_vol : ∀ᵐ t ∂volume, ∀ v : ℝ,
      stage1PointwiseCost k g t (f t) ≤ stage1PointwiseCost k g t v :=
    (volume_absolutelyContinuous_stateMeasure hσ)
      (ae_isMinOn_stage1PointwiseCost_of_optimal hk σ hf_mono.measurable hopt)
  obtain ⟨s, hs_lt, hs_min, hs_tend⟩ := exists_seq_lt_tendsto_of_ae hae_vol x
  have hs_within : Tendsto s atTop (𝓝[<] x) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within s hs_tend (Eventually.of_forall hs_lt)
  have hf_tend : Tendsto (f ∘ s) atTop (𝓝 (Function.leftLim f x)) :=
    (hf_mono.tendsto_leftLim x).comp hs_within
  have hlhs_tend : Tendsto (fun n ↦ stage1PointwiseCost k g (s n) (f (s n))) atTop
      (𝓝 (stage1PointwiseCost k g x (Function.leftLim f x))) := by
    unfold stage1PointwiseCost
    exact (tendsto_const_nhds.mul ((hf_tend.sub hs_tend).pow 2)).add
      ((hcont_psi.tendsto _).comp hf_tend)
  have hrhs_tend : Tendsto (fun n ↦ stage1PointwiseCost k g (s n) u) atTop
      (𝓝 (stage1PointwiseCost k g x u)) := by
    unfold stage1PointwiseCost
    exact (tendsto_const_nhds.mul ((tendsto_const_nhds.sub hs_tend).pow 2)).add tendsto_const_nhds
  exact le_of_tendsto_of_tendsto hlhs_tend hrhs_tend (Eventually.of_forall fun n ↦ hs_min n u)

/-- **Everywhere Pointwise Optimality at Right Limits:** for every `Monotone` global minimizer `f`
and EVERY `x : ℝ`, `Function.rightLim f x` globally minimizes `u ↦ stage1PointwiseCost k g* x u`. -/
theorem isMinOn_stage1PointwiseCost_rightLim_of_monotone_optimal {k σ : ℝ} (hk : k ≠ 0)
    (hσ : σ ≠ 0) {f : ℝ → ℝ} (hf_mono : Monotone f) (hopt : reducedECost k σ f = optimalECost k σ)
    (x u : ℝ) :
    stage1PointwiseCost k (gaussianBayesEstimator ((stateMeasure σ).map f)) x
        (Function.rightLim f x) ≤
      stage1PointwiseCost k (gaussianBayesEstimator ((stateMeasure σ).map f)) x u := by
  set Q := (stateMeasure σ).map f
  have hQprob : IsProbabilityMeasure Q :=
    ⟨by simp [Q, Measure.map_apply hf_mono.measurable MeasurableSet.univ]⟩
  set g := gaussianBayesEstimator Q
  have hcont_psi : Continuous (gaussianCondRisk g) :=
    (contDiff_gaussianCondRisk_bayesEstimator Q).continuous
  have hae_vol : ∀ᵐ t ∂volume, ∀ v : ℝ,
      stage1PointwiseCost k g t (f t) ≤ stage1PointwiseCost k g t v :=
    (volume_absolutelyContinuous_stateMeasure hσ)
      (ae_isMinOn_stage1PointwiseCost_of_optimal hk σ hf_mono.measurable hopt)
  obtain ⟨s, hs_gt, hs_min, hs_tend⟩ := exists_seq_gt_tendsto_of_ae hae_vol x
  have hs_within : Tendsto s atTop (𝓝[>] x) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within s hs_tend (Eventually.of_forall hs_gt)
  have hf_tend : Tendsto (f ∘ s) atTop (𝓝 (Function.rightLim f x)) :=
    (hf_mono.tendsto_rightLim x).comp hs_within
  have hlhs_tend : Tendsto (fun n ↦ stage1PointwiseCost k g (s n) (f (s n))) atTop
      (𝓝 (stage1PointwiseCost k g x (Function.rightLim f x))) := by
    unfold stage1PointwiseCost
    exact (tendsto_const_nhds.mul ((hf_tend.sub hs_tend).pow 2)).add
      ((hcont_psi.tendsto _).comp hf_tend)
  have hrhs_tend : Tendsto (fun n ↦ stage1PointwiseCost k g (s n) u) atTop
      (𝓝 (stage1PointwiseCost k g x u)) := by
    unfold stage1PointwiseCost
    exact (tendsto_const_nhds.mul ((tendsto_const_nhds.sub hs_tend).pow 2)).add tendsto_const_nhds
  exact le_of_tendsto_of_tendsto hlhs_tend hrhs_tend (Eventually.of_forall fun n ↦ hs_min n u)

/-- **Maxwell Equal-Cost Jump Condition:** for every `Monotone` global minimizer `f` and EVERY
`x : ℝ` (in particular at every jump discontinuity of `f`), the left and right limits achieve the
exact same pointwise Stage 1 cost `L(k, g*, x, f(x⁻)) = L(k, g*, x, f(x⁺))`. -/
theorem stage1PointwiseCost_leftLim_eq_rightLim_of_monotone_optimal {k σ : ℝ} (hk : k ≠ 0)
    (hσ : σ ≠ 0) {f : ℝ → ℝ} (hf_mono : Monotone f) (hopt : reducedECost k σ f = optimalECost k σ)
    (x : ℝ) :
    stage1PointwiseCost k (gaussianBayesEstimator ((stateMeasure σ).map f)) x
        (Function.leftLim f x) =
      stage1PointwiseCost k (gaussianBayesEstimator ((stateMeasure σ).map f)) x
        (Function.rightLim f x) :=
  le_antisymm
    (isMinOn_stage1PointwiseCost_leftLim_of_monotone_optimal hk hσ hf_mono hopt x _)
    (isMinOn_stage1PointwiseCost_rightLim_of_monotone_optimal hk hσ hf_mono hopt x _)

/-- **Everywhere Second-Order Condition at Left Limits:** `0 ≤ Φ' (leftLim f x)` for ALL `x : ℝ`. -/
theorem deriv_eulerLagrangeMap_leftLim_nonneg_of_monotone_optimal {k σ : ℝ} (hk : k ≠ 0)
    (hσ : σ ≠ 0) {f : ℝ → ℝ} (hf_mono : Monotone f) (hopt : reducedECost k σ f = optimalECost k σ)
    (x : ℝ) :
    0 ≤ deriv (eulerLagrangeMap k (gaussianBayesEstimator ((stateMeasure σ).map f)))
      (Function.leftLim f x) := by
  set Q := (stateMeasure σ).map f
  have hQprob : IsProbabilityMeasure Q :=
    ⟨by simp [Q, Measure.map_apply hf_mono.measurable MeasurableSet.univ]⟩
  set Φ := eulerLagrangeMap k (gaussianBayesEstimator Q)
  have hcont_dΦ : Continuous (deriv Φ) := ((analyticOnNhd_eulerLagrangeMap k Q).deriv.contDiff
    (n := ⊤)).continuous
  have hae_vol : ∀ᵐ t ∂volume, 0 ≤ deriv Φ (f t) :=
    (volume_absolutelyContinuous_stateMeasure hσ)
      (ae_deriv_eulerLagrangeMap_nonneg_of_optimal hk σ hf_mono.measurable hopt)
  obtain ⟨s, hs_lt, hs_nn, hs_tend⟩ := exists_seq_lt_tendsto_of_ae hae_vol x
  have hs_within : Tendsto s atTop (𝓝[<] x) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within s hs_tend (Eventually.of_forall hs_lt)
  have hf_tend : Tendsto (f ∘ s) atTop (𝓝 (Function.leftLim f x)) :=
    (hf_mono.tendsto_leftLim x).comp hs_within
  exact ge_of_tendsto ((hcont_dΦ.tendsto _).comp hf_tend) (Eventually.of_forall hs_nn)

/-- **Everywhere Second-Order Condition at Right Limits:** `0 ≤ Φ' (rightLim f x)` for ALL
`x : ℝ`. -/
theorem deriv_eulerLagrangeMap_rightLim_nonneg_of_monotone_optimal {k σ : ℝ} (hk : k ≠ 0)
    (hσ : σ ≠ 0) {f : ℝ → ℝ} (hf_mono : Monotone f) (hopt : reducedECost k σ f = optimalECost k σ)
    (x : ℝ) :
    0 ≤ deriv (eulerLagrangeMap k (gaussianBayesEstimator ((stateMeasure σ).map f)))
      (Function.rightLim f x) := by
  set Q := (stateMeasure σ).map f
  have hQprob : IsProbabilityMeasure Q :=
    ⟨by simp [Q, Measure.map_apply hf_mono.measurable MeasurableSet.univ]⟩
  set Φ := eulerLagrangeMap k (gaussianBayesEstimator Q)
  have hcont_dΦ : Continuous (deriv Φ) := ((analyticOnNhd_eulerLagrangeMap k Q).deriv.contDiff
    (n := ⊤)).continuous
  have hae_vol : ∀ᵐ t ∂volume, 0 ≤ deriv Φ (f t) :=
    (volume_absolutelyContinuous_stateMeasure hσ)
      (ae_deriv_eulerLagrangeMap_nonneg_of_optimal hk σ hf_mono.measurable hopt)
  obtain ⟨s, hs_gt, hs_nn, hs_tend⟩ := exists_seq_gt_tendsto_of_ae hae_vol x
  have hs_within : Tendsto s atTop (𝓝[>] x) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within s hs_tend (Eventually.of_forall hs_gt)
  have hf_tend : Tendsto (f ∘ s) atTop (𝓝 (Function.rightLim f x)) :=
    (hf_mono.tendsto_rightLim x).comp hs_within
  exact ge_of_tendsto ((hcont_dΦ.tendsto _).comp hf_tend) (Eventually.of_forall hs_nn)

/-- For any left-continuous `Monotone` global minimizer `f`, `f x` globally minimizes
`u ↦ stage1PointwiseCost k g* x u` at EVERY `x : ℝ`. -/
theorem isMinOn_stage1PointwiseCost_of_leftContinuous_optimal {k σ : ℝ} (hk : k ≠ 0) (hσ : σ ≠ 0)
    {f : ℝ → ℝ} (hf_mono : Monotone f)
    (hleft : ∀ x : ℝ, ContinuousWithinAt f (Set.Iic x) x)
    (hopt : reducedECost k σ f = optimalECost k σ) (x u : ℝ) :
    stage1PointwiseCost k (gaussianBayesEstimator ((stateMeasure σ).map f)) x (f x) ≤
      stage1PointwiseCost k (gaussianBayesEstimator ((stateMeasure σ).map f)) x u := by
  have hlim : Function.leftLim f x = f x :=
    tendsto_nhds_unique (hf_mono.tendsto_leftLim x)
      ((hleft x).tendsto.mono_left (nhdsWithin_mono x Iio_subset_Iic_self))
  simpa [hlim] using isMinOn_stage1PointwiseCost_leftLim_of_monotone_optimal hk hσ hf_mono hopt x u

/-- For any left-continuous `Monotone` global minimizer `f`, `0 ≤ Φ' (f x)` at EVERY `x : ℝ`. -/
theorem deriv_eulerLagrangeMap_nonneg_of_leftContinuous_optimal {k σ : ℝ} (hk : k ≠ 0) (hσ : σ ≠ 0)
    {f : ℝ → ℝ} (hf_mono : Monotone f)
    (hleft : ∀ x : ℝ, ContinuousWithinAt f (Set.Iic x) x)
    (hopt : reducedECost k σ f = optimalECost k σ) (x : ℝ) :
    0 ≤ deriv (eulerLagrangeMap k (gaussianBayesEstimator ((stateMeasure σ).map f))) (f x) := by
  have hlim : Function.leftLim f x = f x :=
    tendsto_nhds_unique (hf_mono.tendsto_leftLim x)
      ((hleft x).tendsto.mono_left (nhdsWithin_mono x Iio_subset_Iic_self))
  simpa [hlim] using deriv_eulerLagrangeMap_leftLim_nonneg_of_monotone_optimal hk hσ hf_mono hopt x

/-- For any right-continuous `Monotone` global minimizer `f`, `f x` globally minimizes
`u ↦ stage1PointwiseCost k g* x u` at EVERY `x : ℝ`. -/
theorem isMinOn_stage1PointwiseCost_of_rightContinuous_optimal {k σ : ℝ} (hk : k ≠ 0) (hσ : σ ≠ 0)
    {f : ℝ → ℝ} (hf_mono : Monotone f)
    (hright : ∀ x : ℝ, ContinuousWithinAt f (Set.Ici x) x)
    (hopt : reducedECost k σ f = optimalECost k σ) (x u : ℝ) :
    stage1PointwiseCost k (gaussianBayesEstimator ((stateMeasure σ).map f)) x (f x) ≤
      stage1PointwiseCost k (gaussianBayesEstimator ((stateMeasure σ).map f)) x u := by
  have hlim : Function.rightLim f x = f x :=
    tendsto_nhds_unique (hf_mono.tendsto_rightLim x)
      ((hright x).tendsto.mono_left (nhdsWithin_mono x Ioi_subset_Ici_self))
  simpa [hlim] using isMinOn_stage1PointwiseCost_rightLim_of_monotone_optimal hk hσ hf_mono hopt x u

/-- For any right-continuous `Monotone` global minimizer `f`, `0 ≤ Φ' (f x)` at EVERY `x : ℝ`. -/
theorem deriv_eulerLagrangeMap_nonneg_of_rightContinuous_optimal {k σ : ℝ} (hk : k ≠ 0)
    (hσ : σ ≠ 0) {f : ℝ → ℝ} (hf_mono : Monotone f)
    (hright : ∀ x : ℝ, ContinuousWithinAt f (Set.Ici x) x)
    (hopt : reducedECost k σ f = optimalECost k σ) (x : ℝ) :
    0 ≤ deriv (eulerLagrangeMap k (gaussianBayesEstimator ((stateMeasure σ).map f))) (f x) := by
  have hlim : Function.rightLim f x = f x :=
    tendsto_nhds_unique (hf_mono.tendsto_rightLim x)
      ((hright x).tendsto.mono_left (nhdsWithin_mono x Ioi_subset_Ici_self))
  simpa [hlim] using deriv_eulerLagrangeMap_rightLim_nonneg_of_monotone_optimal hk hσ hf_mono hopt x

/-- For `σ ≠ 0`, the CDF of `stateMeasure σ = N(0, σ²)` is strictly increasing on `ℝ`. -/
lemma strictMono_cdf_stateMeasure {σ : ℝ} (hσ : σ ≠ 0) : StrictMono (cdf (stateMeasure σ)) := by
  intro x₁ x₂ hlt
  have hvol : volume (Set.Ioc x₁ x₂) ≠ 0 := by
    rw [Real.volume_Ioc]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt)).ne'
  have hpos : 0 < stateMeasure σ (Set.Ioc x₁ x₂) :=
    pos_iff_ne_zero.mpr fun h0 ↦ hvol ((volume_absolutelyContinuous_stateMeasure hσ) h0)
  have hsum : stateMeasure σ (Set.Iic x₁) + stateMeasure σ (Set.Ioc x₁ x₂) =
      stateMeasure σ (Set.Iic x₂) := by
    rw [← measure_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc,
      Set.Iic_union_Ioc_eq_Iic hlt.le]
  have hlt_meas : stateMeasure σ (Set.Iic x₁) < stateMeasure σ (Set.Iic x₂) := by
    rw [← hsum]
    exact ENNReal.lt_add_right (measure_ne_top _ _) hpos.ne'
  rw [← ofReal_cdf, ← ofReal_cdf] at hlt_meas
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (cdf_nonneg _ _)).mp hlt_meas

/-- **Automatic A.e. Strict Monotonicity of Every Global Minimizer:** for `k ≠ 0` and `σ ≠ 0`,
EVERY measurable global minimizer `f` (WITHOUT assuming `Monotone f`) is strictly increasing on a
full-Lebesgue-measure Borel set `S` (`volume Sᶜ = 0`, `StrictMonoOn f S`), by the quadratic
single-crossing inequality of `stage1PointwiseCost`. -/
theorem exists_strictMonoOn_ae_of_optimal {k σ : ℝ} (hk : k ≠ 0) (hσ : σ ≠ 0) {f : ℝ → ℝ}
    (hf : Measurable f) (hopt : reducedECost k σ f = optimalECost k σ) :
    ∃ S : Set ℝ, MeasurableSet S ∧ volume Sᶜ = 0 ∧ StrictMonoOn f S := by
  set Q := (stateMeasure σ).map f
  set g := gaussianBayesEstimator Q
  set Φ := eulerLagrangeMap k g
  have hmin_vol : ∀ᵐ x ∂volume, ∀ u : ℝ,
      stage1PointwiseCost k g x (f x) ≤ stage1PointwiseCost k g x u :=
    (volume_absolutelyContinuous_stateMeasure hσ)
      (ae_isMinOn_stage1PointwiseCost_of_optimal hk σ hf hopt)
  have hel_vol : ∀ᵐ x ∂volume, Φ (f x) = x :=
    (volume_absolutelyContinuous_stateMeasure hσ) (ae_eulerLagrange_of_optimal hk σ hf hopt)
  have hboth : ∀ᵐ x ∂volume,
      (∀ u : ℝ, stage1PointwiseCost k g x (f x) ≤ stage1PointwiseCost k g x u) ∧ Φ (f x) = x :=
    hmin_vol.and hel_vol
  set N := toMeasurable volume
    {x : ℝ | ¬ ((∀ u : ℝ, stage1PointwiseCost k g x (f x) ≤ stage1PointwiseCost k g x u) ∧
      Φ (f x) = x)}
  refine ⟨Nᶜ, (measurableSet_toMeasurable volume _).compl, ?_, ?_⟩
  · rw [compl_compl, measure_toMeasurable]
    exact ae_iff.mp hboth
  · intro x₁ hx₁ x₂ hx₂ hlt
    have hP₁ : (∀ u : ℝ, stage1PointwiseCost k g x₁ (f x₁) ≤ stage1PointwiseCost k g x₁ u) ∧
        Φ (f x₁) = x₁ := by
      by_contra hnot
      exact hx₁ (subset_toMeasurable volume _ hnot)
    have hP₂ : (∀ u : ℝ, stage1PointwiseCost k g x₂ (f x₂) ≤ stage1PointwiseCost k g x₂ u) ∧
        Φ (f x₂) = x₂ := by
      by_contra hnot
      exact hx₂ (subset_toMeasurable volume _ hnot)
    have h1 := hP₁.1 (f x₂)
    have h2 := hP₂.1 (f x₁)
    unfold stage1PointwiseCost at h1 h2
    have hcross : 2 * k ^ 2 * (x₂ - x₁) * (f x₁ - f x₂) ≤ 0 := by nlinarith
    have hpos : 0 < 2 * k ^ 2 * (x₂ - x₁) :=
      mul_pos (mul_pos two_pos (sq_pos_of_ne_zero hk)) (sub_pos.mpr hlt)
    have hle : f x₁ ≤ f x₂ := by nlinarith
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have : x₁ = x₂ := by rw [← hP₁.2, ← hP₂.2, heq]
    exact hlt.ne this

/-- **Every Global Minimizer Agrees A.e. with Its Monotone Rearrangement:** for `k ≠ 0` and
`σ ≠ 0`, EVERY measurable global minimizer `f` agrees Lebesgue-a.e. with the canonical strictly
increasing left-continuous policy `monotoneRearrangement σ f`. -/
theorem ae_eq_monotoneRearrangement_of_optimal {k σ : ℝ} (hk : k ≠ 0) (hσ : σ ≠ 0) {f : ℝ → ℝ}
    (hf : Measurable f) (hopt : reducedECost k σ f = optimalECost k σ) :
    f =ᵐ[volume] monotoneRearrangement σ f := by
  set Q := (stateMeasure σ).map f
  have hQprob : IsProbabilityMeasure Q := ⟨by simp [Q, Measure.map_apply hf MeasurableSet.univ]⟩
  set f' := monotoneRearrangement σ f
  have hf'_mono : Monotone f' := monotone_monotoneRearrangement hσ f
  obtain ⟨S, hS_meas, hS_vol, hS_mono⟩ := exists_strictMonoOn_ae_of_optimal hk hσ hf hopt
  have hS_state : stateMeasure σ Sᶜ = 0 := stateMeasure_absolutelyContinuous_volume hσ hS_vol
  have hcdf_eq : ∀ x ∈ S, cdf Q (f x) = cdf (stateMeasure σ) x := by
    intro x hx
    have hset_eq : f ⁻¹' Set.Iic (f x) ∩ S = Set.Iic x ∩ S := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic]
      constructor
      · rintro ⟨hfy, hy⟩
        refine ⟨?_, hy⟩
        by_contra hnot
        exact not_lt_of_ge hfy (hS_mono hx hy (lt_of_not_ge hnot))
      · rintro ⟨hyx, hy⟩
        exact ⟨hS_mono.monotoneOn hy hx hyx, hy⟩
    have hmeas_eq : stateMeasure σ (f ⁻¹' Set.Iic (f x)) = stateMeasure σ (Set.Iic x) := by
      have h1 : stateMeasure σ (f ⁻¹' Set.Iic (f x) \ S) = 0 :=
        measure_mono_null (fun _ h ↦ h.2) hS_state
      have h2 : stateMeasure σ (Set.Iic x \ S) = 0 :=
        measure_mono_null (fun _ h ↦ h.2) hS_state
      calc
        stateMeasure σ (f ⁻¹' Set.Iic (f x))
          = stateMeasure σ (f ⁻¹' Set.Iic (f x) ∩ S) +
              stateMeasure σ (f ⁻¹' Set.Iic (f x) \ S) :=
            (measure_inter_add_sdiff _ hS_meas).symm
        _ = stateMeasure σ (Set.Iic x ∩ S) + stateMeasure σ (Set.Iic x \ S) := by
            rw [hset_eq, h1, h2]
        _ = stateMeasure σ (Set.Iic x) := measure_inter_add_sdiff _ hS_meas
    have hQ_eq : Q (Set.Iic (f x)) = stateMeasure σ (Set.Iic x) := by
      rw [show Q = (stateMeasure σ).map f from rfl, Measure.map_apply hf measurableSet_Iic,
        hmeas_eq]
    rw [← ofReal_cdf, ← ofReal_cdf] at hQ_eq
    exact (ENNReal.ofReal_eq_ofReal_iff (cdf_nonneg Q (f x))
      (cdf_nonneg (stateMeasure σ) x)).mp hQ_eq
  have hS_ae : ∀ᵐ t ∂volume, t ∈ S := by
    rw [ae_iff]
    exact hS_vol
  have heq_cont : ∀ x ∈ S, ContinuousAt f' x → f x = f' x := by
    intro x hx hcont
    have hle1 : f' x ≤ f x := by
      change quantile Q (cdf (stateMeasure σ) x) ≤ f x
      rw [quantile_le_iff_le_cdf Q (cdf_stateMeasure_mem_Ioo hσ x) (f x), hcdf_eq x hx]
    obtain ⟨u, hu_gt, hu_S, hu_tend⟩ := exists_seq_gt_tendsto_of_ae hS_ae x
    have hlt_seq : ∀ n : ℕ, f x ≤ f' (u n) := fun n ↦ by
      have hcdf_lt : cdf Q (f x) < cdf (stateMeasure σ) (u n) := by
        rw [hcdf_eq x hx]
        exact strictMono_cdf_stateMeasure hσ (hu_gt n)
      exact ((lt_quantile_iff_cdf_lt Q (cdf_stateMeasure_mem_Ioo hσ (u n)) (f x)).mpr hcdf_lt).le
    have hle2 : f x ≤ f' x :=
      ge_of_tendsto (hcont.tendsto.comp hu_tend) (Eventually.of_forall hlt_seq)
    exact le_antisymm hle2 hle1
  have hD_zero : volume {x : ℝ | ¬ ContinuousAt f' x} = 0 :=
    hf'_mono.countable_not_continuousAt.measure_zero volume
  rw [Filter.EventuallyEq, ae_iff]
  have hsub : {x : ℝ | f x ≠ f' x} ⊆ Sᶜ ∪ {x : ℝ | ¬ ContinuousAt f' x} := by
    intro x hne
    by_cases hxS : x ∈ S
    · right
      intro hcont
      exact hne (heq_cont x hxS hcont)
    · exact Or.inl hxS
  have hle : volume {x : ℝ | f x ≠ f' x} ≤ 0 := by
    calc
      volume {x : ℝ | f x ≠ f' x}
        ≤ volume Sᶜ + volume {x : ℝ | ¬ ContinuousAt f' x} :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ = 0 + 0 := by rw [hS_vol, hD_zero]
      _ = 0 := add_zero 0
  exact le_antisymm hle zero_le

/-- `stateMeasure σ`-a.e. version of `ae_eq_monotoneRearrangement_of_optimal`. -/
theorem ae_eq_stateMeasure_monotoneRearrangement_of_optimal {k σ : ℝ} (hk : k ≠ 0) (hσ : σ ≠ 0)
    {f : ℝ → ℝ} (hf : Measurable f) (hopt : reducedECost k σ f = optimalECost k σ) :
    f =ᵐ[stateMeasure σ] monotoneRearrangement σ f :=
  (stateMeasure_absolutelyContinuous_volume hσ)
    (ae_eq_monotoneRearrangement_of_optimal hk hσ hf hopt)

/-- **Essential Uniqueness Given Optimal Stage 1 Law:** for `k ≠ 0` and `σ ≠ 0`, any two
measurable global minimizers `f₁, f₂` with the same induced Stage 1 distribution
`(stateMeasure σ).map f₁ = (stateMeasure σ).map f₂` agree Lebesgue-a.e.
(and `stateMeasure σ`-a.e.). -/
theorem ae_eq_of_map_eq_of_optimal {k σ : ℝ} (hk : k ≠ 0) (hσ : σ ≠ 0) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hopt₁ : reducedECost k σ f₁ = optimalECost k σ)
    (hopt₂ : reducedECost k σ f₂ = optimalECost k σ)
    (hmap : (stateMeasure σ).map f₁ = (stateMeasure σ).map f₂) :
    f₁ =ᵐ[volume] f₂ := by
  have h1 := ae_eq_monotoneRearrangement_of_optimal hk hσ hf₁ hopt₁
  have h2 := ae_eq_monotoneRearrangement_of_optimal hk hσ hf₂ hopt₂
  have hrearr : monotoneRearrangement σ f₁ = monotoneRearrangement σ f₂ := by
    unfold monotoneRearrangement
    rw [hmap]
  exact h1.trans (hrearr ▸ h2.symm)

/-- **No Essentially Non-Monotone Policy Is Globally Optimal:** for `k ≠ 0` and `σ ≠ 0`, any
measurable policy `f` that does not agree Lebesgue-a.e. with `monotoneRearrangement σ f` is
strictly suboptimal. -/
theorem not_optimal_of_not_ae_eq_monotoneRearrangement {k σ : ℝ} (hk : k ≠ 0) (hσ : σ ≠ 0)
    {f : ℝ → ℝ} (hf : Measurable f) (hne : ¬ f =ᵐ[volume] monotoneRearrangement σ f) :
    optimalECost k σ < reducedECost k σ f :=
  lt_of_le_of_ne (optimalECost_le_reducedECost k σ hf) fun heq ↦
    hne (ae_eq_monotoneRearrangement_of_optimal hk hσ hf heq.symm)

/-- Real-valued version of `not_optimal_of_not_ae_eq_monotoneRearrangement` for
`f ∈ L²(N(0, σ²))`. -/
theorem not_optimal_of_not_ae_eq_monotoneRearrangement_real {k σ : ℝ} (hk : k ≠ 0) (hσ : σ ≠ 0)
    {f : ℝ → ℝ} (hf : Measurable f) (hfL2 : MemLp f 2 (stateMeasure σ))
    (hne : ¬ f =ᵐ[volume] monotoneRearrangement σ f) :
    optimalCost k σ < reducedCost k σ f := by
  have hlt := not_optimal_of_not_ae_eq_monotoneRearrangement hk hσ hf hne
  rw [← ofReal_optimalCost k σ,
    ← ENNReal.ofReal_toReal (reducedECost_lt_top k σ hf hfL2).ne] at hlt
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (optimalCost_nonneg k σ)).mp hlt

/-- **Atomlessness of Every Optimal Distribution:** for `k ≠ 0` and `σ ≠ 0`, every optimal
Wu–Verdú distribution `Q*` is atomless (`NullSingletonClass Q*`), i.e., `Q* {y} = 0` for all
`y : ℝ`. -/
theorem nullSingletonClass_of_optimal_distribution {k σ : ℝ} (hk : k ≠ 0) (hσ : σ ≠ 0)
    {Q : Measure ℝ} [IsProbabilityMeasure Q] (hopt : wuVerduEObj k σ Q = optimalECost k σ) :
    NullSingletonClass Q := by
  have : NullSingletonClass (stateMeasure σ) := nullSingletonClass_stateMeasure hσ
  set f := monotoneTransport (stateMeasure σ) Q
  have hf_mono : Monotone f :=
    monotone_monotoneTransport (stateMeasure σ) Q (cdf_stateMeasure_mem_Ioo hσ)
  have hf_opt : reducedECost k σ f = optimalECost k σ := by
    rw [reducedECost_monotoneTransport k hσ Q, hopt]
  have hf_strict : StrictMono f := strictMono_of_monotone_optimal hk hσ hf_mono hf_opt
  have hmap : (stateMeasure σ).map f = Q := map_monotoneTransport (stateMeasure σ) Q
  refine ⟨fun y ↦ ?_⟩
  rw [← hmap, Measure.map_apply hf_mono.measurable (measurableSet_singleton y)]
  by_cases hne : (f ⁻¹' {y}).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hsub : f ⁻¹' {y} ⊆ {x₀} := by
      intro x hx
      exact hf_strict.injective (hx.trans hx₀.symm)
    exact measure_mono_null hsub (measure_singleton x₀)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]

/-- For `k ≠ 0, σ ≠ 0`, every optimal distribution `Q*` has a continuous CDF. -/
theorem continuous_cdf_of_optimal_distribution {k σ : ℝ} (hk : k ≠ 0) (hσ : σ ≠ 0)
    {Q : Measure ℝ} [IsProbabilityMeasure Q] (hopt : wuVerduEObj k σ Q = optimalECost k σ) :
    Continuous (cdf Q) := by
  have : NullSingletonClass Q := nullSingletonClass_of_optimal_distribution hk hσ hopt
  exact continuous_cdf Q

/-- **Atomlessness of Every Optimal Policy Pushforward:** for `k ≠ 0` and `σ ≠ 0`, for EVERY
measurable global minimizer `f` (without assuming `Monotone f`!), its induced Stage 1 distribution
`(stateMeasure σ).map f` is atomless (`NullSingletonClass`). -/
theorem nullSingletonClass_map_of_optimal {k σ : ℝ} (hk : k ≠ 0) (hσ : σ ≠ 0) {f : ℝ → ℝ}
    (hf : Measurable f) (hopt : reducedECost k σ f = optimalECost k σ) :
    NullSingletonClass ((stateMeasure σ).map f) := by
  have : IsProbabilityMeasure ((stateMeasure σ).map f) :=
    ⟨by simp [Measure.map_apply hf MeasurableSet.univ]⟩
  exact nullSingletonClass_of_optimal_distribution hk hσ
    (wuVerduEObj_map_eq_optimalECost_of_optimal k σ hf hopt)

/-- For `k ≠ 0, σ ≠ 0` and any measurable global minimizer `f`, its Bayes estimator
`g* = gaussianBayesEstimator ((stateMeasure σ).map f)` is strictly increasing with strictly
positive derivative everywhere on `ℝ`. -/
theorem strictMono_gaussianBayesEstimator_of_optimal {k σ : ℝ} (hk : k ≠ 0) (hσ : σ ≠ 0)
    {f : ℝ → ℝ} (hf : Measurable f) (hopt : reducedECost k σ f = optimalECost k σ) :
    StrictMono (gaussianBayesEstimator ((stateMeasure σ).map f)) := by
  have : IsProbabilityMeasure ((stateMeasure σ).map f) :=
    ⟨by simp [Measure.map_apply hf MeasurableSet.univ]⟩
  have : NullSingletonClass ((stateMeasure σ).map f) :=
    nullSingletonClass_map_of_optimal hk hσ hf hopt
  exact strictMono_gaussianBayesEstimator_of_nullSingletonClass ((stateMeasure σ).map f)

/-- **No Atomic Distribution Is Optimal:** for `k ≠ 0` and `σ ≠ 0`, any probability measure `Q`
with at least one atom `Q {c} ≠ 0` is strictly suboptimal in the Wu–Verdú objective. -/
theorem not_optimal_of_exists_atom {k σ : ℝ} (hk : k ≠ 0) (hσ : σ ≠ 0)
    {Q : Measure ℝ} [hQ : IsProbabilityMeasure Q] {c : ℝ} (hc : Q {c} ≠ 0) :
    optimalECost k σ < wuVerduEObj k σ Q := by
  have hle : optimalECost k σ ≤ wuVerduEObj k σ Q := by
    rw [optimalECost_eq_iInf_wuVerduEObj]
    exact iInf₂_le Q hQ
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have : NullSingletonClass Q := nullSingletonClass_of_optimal_distribution hk hσ heq.symm
  exact hc (measure_singleton c)

/-- Real-valued version of `not_optimal_of_exists_atom` for `Q ∈ L²`. -/
theorem not_optimal_of_exists_atom_real {k σ : ℝ} (hk : k ≠ 0) (hσ : σ ≠ 0)
    {Q : Measure ℝ} [IsProbabilityMeasure Q] (hQL2 : MemLp id 2 Q)
    {c : ℝ} (hc : Q {c} ≠ 0) :
    optimalCost k σ < wuVerduObj k σ Q := by
  have hlt := not_optimal_of_exists_atom hk hσ (Q := Q) hc
  have hfin : wuVerduEObj k σ Q ≠ ⊤ := (wuVerduEObj_lt_top k σ hQL2).ne
  rw [← ofReal_optimalCost k σ, ← ENNReal.ofReal_toReal hfin] at hlt
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (optimalCost_nonneg k σ)).mp hlt

/-- **No Pure Step / Countable-Range Policy Is Globally Optimal:** for `k ≠ 0` and `σ ≠ 0`, any
measurable Stage 1 policy `f` with countable image `(Set.range f).Countable` (including every
finite-level quantizer / step function) is strictly suboptimal (`optimalECost < reducedECost`). -/
theorem not_optimal_of_countable_range {k σ : ℝ} (hk : k ≠ 0) (hσ : σ ≠ 0) {f : ℝ → ℝ}
    (hf : Measurable f) (hcount : (Set.range f).Countable) :
    optimalECost k σ < reducedECost k σ f := by
  refine lt_of_le_of_ne (optimalECost_le_reducedECost k σ hf) fun heq ↦ ?_
  have : IsProbabilityMeasure ((stateMeasure σ).map f) :=
    ⟨by simp [Measure.map_apply hf MeasurableSet.univ]⟩
  have : NullSingletonClass ((stateMeasure σ).map f) :=
    nullSingletonClass_map_of_optimal hk hσ hf heq.symm
  have hzero : ((stateMeasure σ).map f) (Set.range f) = 0 := hcount.measure_zero _
  have hone : ((stateMeasure σ).map f) (Set.range f) = 1 := by
    rw [Measure.map_apply hf hcount.measurableSet, Set.preimage_range, measure_univ]
  exact zero_ne_one (hzero.symm.trans hone)

/-- Real-valued version of `not_optimal_of_countable_range` for `f ∈ L²(N(0, σ²))`. -/
theorem not_optimal_of_countable_range_real {k σ : ℝ} (hk : k ≠ 0) (hσ : σ ≠ 0) {f : ℝ → ℝ}
    (hf : Measurable f) (hfL2 : MemLp f 2 (stateMeasure σ)) (hcount : (Set.range f).Countable) :
    optimalCost k σ < reducedCost k σ f := by
  have hlt := not_optimal_of_countable_range hk hσ hf hcount
  rw [← ofReal_optimalCost k σ,
    ← ENNReal.ofReal_toReal (reducedECost_lt_top k σ hf hfL2).ne] at hlt
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (optimalCost_nonneg k σ)).mp hlt

/-- **Concrete Obstruction:** Witsenhausen's two-level signaling policy `twoLevelPolicy c` is
strictly suboptimal for ALL `k ≠ 0`, `σ ≠ 0`, and `c : ℝ`. -/
theorem not_optimal_twoLevelPolicy {k σ : ℝ} (hk : k ≠ 0) (hσ : σ ≠ 0) (c : ℝ) :
    optimalCost k σ < reducedCost k σ (twoLevelPolicy c) := by
  refine not_optimal_of_countable_range_real hk hσ (measurable_twoLevelPolicy c)
    (memLp_twoLevelPolicy σ c 2) ?_
  have hsub : Set.range (twoLevelPolicy c) ⊆ {c, -c} := by
    rintro _ ⟨x, rfl⟩
    unfold twoLevelPolicy
    split_ifs <;> simp
  exact (Set.toFinite ({c, -c} : Set ℝ)).countable.mono hsub

/-! ### Section 4: Zero-Mean, Global Moment Bounds, Linear Growth & Tail Bounds -/

/-- **Zero-Mean Property of Global Optimizers:** for `k ≠ 0` and any measurable global minimizer
`f`, `E[f(X₀)] = 0` (shifting by `-E[f(X₀)]` preserves `gaussianMMSE` while strictly reducing
Stage 1 cost unless the mean vanishes). -/
theorem integral_eq_zero_of_optimal {k : ℝ} (hk : k ≠ 0) (σ : ℝ) {f : ℝ → ℝ}
    (hf : Measurable f) (hopt : reducedECost k σ f = optimalECost k σ) :
    ∫ x, f x ∂(stateMeasure σ) = 0 := by
  have hfin_red : reducedECost k σ f ≠ ⊤ := hopt.trans_lt (optimalECost_lt_top k σ) |>.ne
  have h1fin : stage1ECost k σ f ≠ ⊤ := by
    rw [reducedECost_eq_add_gaussianEMMSE k σ hf] at hfin_red
    exact (ENNReal.add_ne_top.mp hfin_red).1
  have hf_L2 : MemLp f 2 (stateMeasure σ) := memLp_of_stage1ECost_ne_top hk hf h1fin
  set c := ∫ x, f x ∂(stateMeasure σ)
  set f' : ℝ → ℝ := fun x ↦ f x - c
  have hf'_meas : Measurable f' := hf.sub measurable_const
  have hf'_L2 : MemLp f' 2 (stateMeasure σ) := hf_L2.sub (memLp_const c)
  have hmap_shift : (stateMeasure σ).map f' = ((stateMeasure σ).map f).map (· + (-c)) := by
    rw [Measure.map_map (by fun_prop) hf]
    congr 1
  have hmmse_eq :
      gaussianMMSE ((stateMeasure σ).map f') = gaussianMMSE ((stateMeasure σ).map f) := by
    rw [hmap_shift, gaussianMMSE_map_add_const]
  have hstage1_sub : stage1Cost k σ f' = stage1Cost k σ f - k ^ 2 * c ^ 2 := by
    rw [stage1Cost_eq_integral k σ hf'_meas, stage1Cost_eq_integral k σ hf]
    have hX : MemLp id 2 (stateMeasure σ) := memLp_id_stateMeasure σ 2
    have hdiff : MemLp (fun x ↦ f x - x) 2 (stateMeasure σ) := hf_L2.sub hX
    have h1 : Integrable (fun x ↦ (f x - x) ^ 2) (stateMeasure σ) := hdiff.integrable_sq
    have h2 : Integrable (fun x ↦ (2 * c) * (f x - x)) (stateMeasure σ) :=
      (hdiff.integrable one_le_two).const_mul (2 * c)
    have h3 : Integrable (fun _ : ℝ ↦ c ^ 2) (stateMeasure σ) := integrable_const (c ^ 2)
    have h12 : Integrable (fun x ↦ (f x - x) ^ 2 - (2 * c) * (f x - x)) (stateMeasure σ) :=
      h1.sub h2
    have hexp : (fun x ↦ (f' x - x) ^ 2) =
        fun x ↦ (f x - x) ^ 2 - (2 * c) * (f x - x) + c ^ 2 := by
      ext x; dsimp only [f']; ring
    have hint_diff : ∫ x, (f x - x) ∂(stateMeasure σ) = c := by
      have hX_int : Integrable (fun x : ℝ ↦ x) (stateMeasure σ) := hX.integrable one_le_two
      rw [integral_sub (hf_L2.integrable one_le_two) hX_int, integral_id_stateMeasure, sub_zero]
    rw [hexp, integral_add h12 h3, integral_sub h1 h2, integral_const_mul, hint_diff,
      integral_const, probReal_univ, one_smul]
    ring
  have hred_le : reducedCost k σ f ≤ reducedCost k σ f' := by
    have hE : reducedECost k σ f ≤ reducedECost k σ f' :=
      hopt.le.trans (optimalECost_le_reducedECost k σ hf'_meas)
    exact ENNReal.toReal_mono (reducedECost_lt_top k σ hf'_meas hf'_L2).ne hE
  rw [reducedCost_eq_add_gaussianMMSE k σ hf hf_L2,
    reducedCost_eq_add_gaussianMMSE k σ hf'_meas hf'_L2, hmmse_eq, hstage1_sub] at hred_le
  have hkc : k ^ 2 * c ^ 2 ≤ 0 := by linarith
  have hk2_pos : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  have hc2 : c ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hkc hk2_pos
  exact sq_eq_zero_iff.mp (le_antisymm hc2 (sq_nonneg c))

/-- Zero-mean property for the induced Stage 1 distribution `Q* = (stateMeasure σ).map f`. -/
theorem integral_id_map_eq_zero_of_optimal {k : ℝ} (hk : k ≠ 0) (σ : ℝ) {f : ℝ → ℝ}
    (hf : Measurable f) (hopt : reducedECost k σ f = optimalECost k σ) :
    ∫ u, u ∂((stateMeasure σ).map f) = 0 := by
  rw [integral_map hf.aemeasurable (by fun_prop)]
  exact integral_eq_zero_of_optimal hk σ hf hopt

/-- **Global Stage 1 Control Energy Bound:** for `k ≠ 0` and any measurable global minimizer `f`,
`E[(f(X₀) - X₀)²] ≤ min (σ²) (σ² / (k² (σ² + 1)))`. -/
theorem integral_sq_sub_le_of_optimal {k : ℝ} (hk : k ≠ 0) (σ : ℝ) {f : ℝ → ℝ}
    (hf : Measurable f) (hopt : reducedECost k σ f = optimalECost k σ) :
    ∫ x, (f x - x) ^ 2 ∂(stateMeasure σ) ≤ min (σ ^ 2) (σ ^ 2 / (k ^ 2 * (σ ^ 2 + 1))) := by
  have hfin_red : reducedECost k σ f ≠ ⊤ := hopt.trans_lt (optimalECost_lt_top k σ) |>.ne
  have h1fin : stage1ECost k σ f ≠ ⊤ := by
    rw [reducedECost_eq_add_gaussianEMMSE k σ hf] at hfin_red
    exact (ENNReal.add_ne_top.mp hfin_red).1
  have hf_L2 : MemLp f 2 (stateMeasure σ) := memLp_of_stage1ECost_ne_top hk hf h1fin
  have hred_eq : reducedCost k σ f = optimalCost k σ := by
    rw [reducedCost, optimalCost, hopt]
  have hstage1_le : k ^ 2 * ∫ x, (f x - x) ^ 2 ∂(stateMeasure σ) ≤ optimalCost k σ := by
    rw [← stage1Cost_eq_integral k σ hf, ← hred_eq, reducedCost_eq_add_gaussianMMSE k σ hf hf_L2]
    linarith [gaussianMMSE_nonneg ((stateMeasure σ).map f)]
  have hopt_le_aff : optimalCost k σ ≤ min (k ^ 2 * σ ^ 2) (σ ^ 2 / (σ ^ 2 + 1)) :=
    (optimalCost_le_optimalAffineCost k σ).trans (optimalAffineCost_le_min k σ)
  have hk2_pos : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  refine le_min ?_ ?_
  · have h1 : k ^ 2 * ∫ x, (f x - x) ^ 2 ∂(stateMeasure σ) ≤ k ^ 2 * σ ^ 2 :=
      hstage1_le.trans (hopt_le_aff.trans (min_le_left _ _))
    exact le_of_mul_le_mul_left h1 hk2_pos
  · have h2 : k ^ 2 * ∫ x, (f x - x) ^ 2 ∂(stateMeasure σ) ≤ σ ^ 2 / (σ ^ 2 + 1) :=
      hstage1_le.trans (hopt_le_aff.trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)]
    have h3 : (σ ^ 2 + 1) * (k ^ 2 * ∫ x, (f x - x) ^ 2 ∂(stateMeasure σ)) ≤ σ ^ 2 := by
      have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ σ ^ 2 + 1)
      have hne : σ ^ 2 + 1 ≠ 0 := by positivity
      rwa [mul_div_cancel₀ _ hne] at this
    linarith

/-- **Global Second-Moment Bound:** for `k ≠ 0` and any measurable global minimizer `f`,
`E[f(X₀)²] ≤ 4 σ²`. -/
theorem integral_sq_le_four_mul_sq_of_optimal {k : ℝ} (hk : k ≠ 0) (σ : ℝ) {f : ℝ → ℝ}
    (hf : Measurable f) (hopt : reducedECost k σ f = optimalECost k σ) :
    ∫ x, (f x) ^ 2 ∂(stateMeasure σ) ≤ 4 * σ ^ 2 := by
  have hfin_red : reducedECost k σ f ≠ ⊤ := hopt.trans_lt (optimalECost_lt_top k σ) |>.ne
  have h1fin : stage1ECost k σ f ≠ ⊤ := by
    rw [reducedECost_eq_add_gaussianEMMSE k σ hf] at hfin_red
    exact (ENNReal.add_ne_top.mp hfin_red).1
  have hf_L2 : MemLp f 2 (stateMeasure σ) := memLp_of_stage1ECost_ne_top hk hf h1fin
  have hX : MemLp id 2 (stateMeasure σ) := memLp_id_stateMeasure σ 2
  have hsub_int : Integrable (fun x ↦ 2 * (f x - x) ^ 2) (stateMeasure σ) :=
    (hf_L2.sub hX).integrable_sq.const_mul 2
  have hx2_int : Integrable (fun x ↦ 2 * x ^ 2) (stateMeasure σ) :=
    hX.integrable_sq.const_mul 2
  have hle_pt : ∀ x : ℝ, (f x) ^ 2 ≤ 2 * (f x - x) ^ 2 + 2 * x ^ 2 := fun x ↦ by
    nlinarith [sq_nonneg (f x - 2 * x)]
  have hsub_le : ∫ x, (f x - x) ^ 2 ∂(stateMeasure σ) ≤ σ ^ 2 :=
    (integral_sq_sub_le_of_optimal hk σ hf hopt).trans (min_le_left _ _)
  calc
    ∫ x, (f x) ^ 2 ∂(stateMeasure σ)
      ≤ ∫ x, (2 * (f x - x) ^ 2 + 2 * x ^ 2) ∂(stateMeasure σ) :=
        integral_mono hf_L2.integrable_sq (hsub_int.add hx2_int) hle_pt
    _ = 2 * (∫ x, (f x - x) ^ 2 ∂(stateMeasure σ)) + 2 * (∫ x, x ^ 2 ∂(stateMeasure σ)) := by
        rw [integral_add hsub_int hx2_int, integral_const_mul, integral_const_mul]
    _ ≤ 2 * σ ^ 2 + 2 * σ ^ 2 := by
        rw [integral_sq_stateMeasure]
        linarith
    _ = 4 * σ ^ 2 := by ring

/-- **Concentration in `[-3|σ|, 3|σ|]`:** for `k ≠ 0` and any measurable global minimizer `f`,
`((stateMeasure σ).map f) (Icc (-3|σ|) (3|σ|)) ≥ 1 / 2`. -/
theorem measure_Icc_ge_half_of_optimal {k : ℝ} (hk : k ≠ 0) (σ : ℝ) {f : ℝ → ℝ}
    (hf : Measurable f) (hopt : reducedECost k σ f = optimalECost k σ) :
    ENNReal.ofReal (1 / 2) ≤ ((stateMeasure σ).map f) (Set.Icc (-(3 * |σ|)) (3 * |σ|)) := by
  have hfin_red : reducedECost k σ f ≠ ⊤ := hopt.trans_lt (optimalECost_lt_top k σ) |>.ne
  have h1fin : stage1ECost k σ f ≠ ⊤ := by
    rw [reducedECost_eq_add_gaussianEMMSE k σ hf] at hfin_red
    exact (ENNReal.add_ne_top.mp hfin_red).1
  have hf_L2 : MemLp f 2 (stateMeasure σ) := memLp_of_stage1ECost_ne_top hk hf h1fin
  set Q := (stateMeasure σ).map f
  have : IsProbabilityMeasure Q := ⟨by simp [Q, Measure.map_apply hf MeasurableSet.univ]⟩
  have hm2 : ∫ x, (f x) ^ 2 ∂(stateMeasure σ) ≤ 4 * σ ^ 2 :=
    integral_sq_le_four_mul_sq_of_optimal hk σ hf hopt
  by_cases hσ : σ = 0
  · subst hσ
    simp only [abs_zero, mul_zero, neg_zero, Set.Icc_self]
    have h0 : f 0 = 0 := by
      have : ∫ x, (f x) ^ 2 ∂(stateMeasure 0) = (f 0) ^ 2 := by
        rw [stateMeasure_zero, integral_dirac]
      rw [this] at hm2
      exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
    have h1 : Q {0} = 1 := by
      rw [show Q = (stateMeasure 0).map f from rfl,
        Measure.map_apply hf (measurableSet_singleton 0),
        stateMeasure_zero, Measure.dirac_apply' _ (hf (measurableSet_singleton 0))]
      simp [h0]
    rw [h1, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  · set R := 3 * |σ|
    have hR_pos : 0 < R := by positivity
    have hR2 : R ^ 2 = 9 * σ ^ 2 := by dsimp only [R]; rw [mul_pow, sq_abs]; norm_num
    have hmarkov : R ^ 2 * (Q (Set.Icc (-R) R)ᶜ).toReal ≤ ∫ x, (f x) ^ 2 ∂(stateMeasure σ) := by
      have hQL2 : MemLp id 2 Q := (memLp_map_measure_iff (by fun_prop) hf.aemeasurable).mpr hf_L2
      have hmap_int : ∫ u, u ^ 2 ∂Q = ∫ x, (f x) ^ 2 ∂(stateMeasure σ) :=
        integral_map hf.aemeasurable (by fun_prop)
      rw [← hmap_int]
      have hset : R ^ 2 * (Q (Set.Icc (-R) R)ᶜ).toReal ≤ ∫ u in (Set.Icc (-R) R)ᶜ, u ^ 2 ∂Q := by
        calc
          R ^ 2 * (Q (Set.Icc (-R) R)ᶜ).toReal
            = ∫ _ in (Set.Icc (-R) R)ᶜ, R ^ 2 ∂Q := by simp [Measure.real, mul_comm]
          _ ≤ ∫ u in (Set.Icc (-R) R)ᶜ, u ^ 2 ∂Q := by
              refine setIntegral_mono_on (integrableOn_const (measure_ne_top Q _))
                hQL2.integrable_sq.integrableOn measurableSet_Icc.compl fun u hu ↦ ?_
              have habs : R < |u| := by
                by_contra hle
                push Not at hle
                exact hu (abs_le.mp hle)
              nlinarith [sq_abs u, abs_nonneg u]
      exact hset.trans
        (setIntegral_le_integral hQL2.integrable_sq (ae_of_all _ fun _ ↦ sq_nonneg _))
    have hcompl_le : (Q (Set.Icc (-R) R)ᶜ).toReal ≤ 1 / 2 := by
      have h1 : 9 * σ ^ 2 * (Q (Set.Icc (-R) R)ᶜ).toReal ≤ 4 * σ ^ 2 := by
        rw [← hR2]; exact hmarkov.trans hm2
      have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
      nlinarith
    have hsum : (Q (Set.Icc (-R) R)).toReal + (Q (Set.Icc (-R) R)ᶜ).toReal = 1 := by
      have hE : Q (Set.Icc (-R) R) + Q (Set.Icc (-R) R)ᶜ = 1 := by
        rw [measure_add_measure_compl measurableSet_Icc, measure_univ]
      have := congr_arg ENNReal.toReal hE
      rwa [ENNReal.toReal_add (measure_ne_top Q _) (measure_ne_top Q _), ENNReal.toReal_one] at this
    have hge : 1 / 2 ≤ (Q (Set.Icc (-R) R)).toReal := by linarith
    rw [← ENNReal.ofReal_toReal (measure_ne_top Q _)]
    exact ENNReal.ofReal_le_ofReal hge

/-- **Explicit A Priori Linear Growth of the Optimal Bayes Estimator:** for `k ≠ 0` and any
measurable global minimizer `f`, its Bayes estimator satisfies everywhere
`|g*(y)| ≤ 6 |y| + 9 |σ| + 2`. -/
theorem abs_gaussianBayesEstimator_le_of_optimal {k : ℝ} (hk : k ≠ 0) (σ : ℝ) {f : ℝ → ℝ}
    (hf : Measurable f) (hopt : reducedECost k σ f = optimalECost k σ) (y : ℝ) :
    |gaussianBayesEstimator ((stateMeasure σ).map f) y| ≤ 6 * |y| + 9 * |σ| + 2 := by
  set Q := (stateMeasure σ).map f
  have : IsProbabilityMeasure Q := ⟨by simp [Q, Measure.map_apply hf MeasurableSet.univ]⟩
  have h := abs_gaussianBayesEstimator_le_of_measure_Icc_pos Q (by positivity : 0 ≤ 3 * |σ|)
    (by norm_num : (0 : ℝ) < 1 / 2) (measure_Icc_ge_half_of_optimal hk σ hf hopt) y
  linarith

/-- **Explicit A Priori Quadratic Growth of the Optimal Stage 2 Conditional Risk:** for `k ≠ 0`
and any measurable global minimizer `f`,
`ψ_{g*}(u) ≤ 98 u² + 144 + 4 (9 |σ| + 2)²` for all `u : ℝ`. -/
theorem gaussianCondRisk_bayesEstimator_le_of_optimal {k : ℝ} (hk : k ≠ 0) (σ : ℝ) {f : ℝ → ℝ}
    (hf : Measurable f) (hopt : reducedECost k σ f = optimalECost k σ) (u : ℝ) :
    gaussianCondRisk (gaussianBayesEstimator ((stateMeasure σ).map f)) u ≤
      98 * u ^ 2 + 144 + 4 * (9 * |σ| + 2) ^ 2 := by
  set Q := (stateMeasure σ).map f
  have : IsProbabilityMeasure Q := ⟨by simp [Q, Measure.map_apply hf MeasurableSet.univ]⟩
  have h := gaussianCondRisk_le_of_linear_bound (measurable_gaussianBayesEstimator Q)
    (A := 6) (B := 9 * |σ| + 2) (by norm_num)
    (fun y ↦ by linarith [abs_gaussianBayesEstimator_le_of_optimal hk σ hf hopt y]) u
  linarith

/-- **A Priori Pointwise Displacement Bound (a.e.):** for `k ≠ 0` and any measurable global
minimizer `f`, for `stateMeasure σ`-a.e. `x : ℝ`,
`|f(x) - x| ≤ √(98 / (k² + 98)) |x| + √(144 + 4 (9 |σ| + 2)²) / |k|`,
with strict contraction slope `√(98 / (k² + 98)) < 1`. -/
theorem ae_abs_sub_le_of_optimal {k : ℝ} (hk : k ≠ 0) (σ : ℝ) {f : ℝ → ℝ}
    (hf : Measurable f) (hopt : reducedECost k σ f = optimalECost k σ) :
    ∀ᵐ x ∂(stateMeasure σ),
      |f x - x| ≤ √(98 / (k ^ 2 + 98)) * |x| + √(144 + 4 * (9 * |σ| + 2) ^ 2) / |k| := by
  set Q := (stateMeasure σ).map f
  set g := gaussianBayesEstimator Q
  set C₂ : ℝ := 144 + 4 * (9 * |σ| + 2) ^ 2
  have hC₂_nn : 0 ≤ C₂ := by positivity
  have hk2_pos : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  have hden_pos : 0 < k ^ 2 + 98 := by linarith
  set α : ℝ := k ^ 2 / (k ^ 2 + 98)
  filter_upwards [ae_isMinOn_stage1PointwiseCost_of_optimal hk σ hf hopt] with x hx
  have hmin := hx (α * x)
  have hpsi_le : gaussianCondRisk g (α * x) ≤ 98 * (α * x) ^ 2 + C₂ := by
    have h := gaussianCondRisk_bayesEstimator_le_of_optimal hk σ hf hopt (α * x)
    dsimp only [C₂, g, Q]
    linarith
  have hpsi_nn : 0 ≤ gaussianCondRisk g (f x) := gaussianCondRisk_nonneg g (f x)
  have hsq1 : k ^ 2 * (f x - x) ^ 2 ≤ (k ^ 2 * (α - 1) ^ 2 + 98 * α ^ 2) * x ^ 2 + C₂ := by
    unfold stage1PointwiseCost at hmin
    nlinarith
  have hcoeff : k ^ 2 * (α - 1) ^ 2 + 98 * α ^ 2 = 98 * k ^ 2 / (k ^ 2 + 98) := by
    dsimp only [α]
    field_simp
    ring
  rw [hcoeff] at hsq1
  have hsq2 : (f x - x) ^ 2 ≤ (98 / (k ^ 2 + 98)) * x ^ 2 + C₂ / k ^ 2 := by
    have hdiv := div_le_div_of_nonneg_right hsq1 hk2_pos.le
    rw [mul_div_cancel_left₀ _ hk2_pos.ne'] at hdiv
    refine hdiv.trans_eq ?_
    field_simp
  have hsqrt_le : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → √(a + b) ≤ √a + √b := fun a b ha hb ↦ by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by
      rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
      nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]⟩
  calc
    |f x - x| = √((f x - x) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ √((98 / (k ^ 2 + 98)) * x ^ 2 + C₂ / k ^ 2) := Real.sqrt_le_sqrt hsq2
    _ ≤ √((98 / (k ^ 2 + 98)) * x ^ 2) + √(C₂ / k ^ 2) :=
        hsqrt_le _ _ (by positivity) (by positivity)
    _ = √(98 / (k ^ 2 + 98)) * |x| + √C₂ / |k| := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs,
          Real.sqrt_div hC₂_nn, Real.sqrt_sq_eq_abs]

/-- **Everywhere Pointwise Displacement Bound for Monotone Optimizers:** for `k ≠ 0`, `σ ≠ 0`,
and EVERY `Monotone` global minimizer `f`,
`|f(x) - x| ≤ √(98 / (k² + 98)) |x| + √(144 + 4 (9 |σ| + 2)²) / |k|` holds for ALL `x : ℝ`. -/
theorem abs_sub_le_of_monotone_optimal {k σ : ℝ} (hk : k ≠ 0) (hσ : σ ≠ 0) {f : ℝ → ℝ}
    (hf_mono : Monotone f) (hopt : reducedECost k σ f = optimalECost k σ) (x : ℝ) :
    |f x - x| ≤ √(98 / (k ^ 2 + 98)) * |x| + √(144 + 4 * (9 * |σ| + 2) ^ 2) / |k| := by
  set θ := √(98 / (k ^ 2 + 98))
  set D := √(144 + 4 * (9 * |σ| + 2) ^ 2) / |k|
  have hae_vol : ∀ᵐ t ∂volume, |f t - t| ≤ θ * |t| + D :=
    (volume_absolutelyContinuous_stateMeasure hσ) (ae_abs_sub_le_of_optimal hk σ hf_mono.measurable
      hopt)
  obtain ⟨u, hu_lt, hu_bd, hu_tend⟩ := exists_seq_lt_tendsto_of_ae hae_vol x
  obtain ⟨v, hv_gt, hv_bd, hv_tend⟩ := exists_seq_gt_tendsto_of_ae hae_vol x
  have hupper : f x ≤ x + θ * |x| + D := by
    have hseq : ∀ n, f x ≤ v n + θ * |v n| + D := fun n ↦ by
      have := (abs_le.mp (hv_bd n)).2
      linarith [hf_mono (hv_gt n).le]
    have htend : Tendsto (fun n ↦ v n + θ * |v n| + D) atTop (𝓝 (x + θ * |x| + D)) :=
      (hv_tend.add (tendsto_const_nhds.mul (continuous_abs.tendsto x |>.comp hv_tend))).add
        tendsto_const_nhds
    exact ge_of_tendsto htend (Eventually.of_forall hseq)
  have hlower : x - θ * |x| - D ≤ f x := by
    have hseq : ∀ n, u n - θ * |u n| - D ≤ f x := fun n ↦ by
      have := (abs_le.mp (hu_bd n)).1
      linarith [hf_mono (hu_lt n).le]
    have htend : Tendsto (fun n ↦ u n - θ * |u n| - D) atTop (𝓝 (x - θ * |x| - D)) :=
      (hu_tend.sub (tendsto_const_nhds.mul (continuous_abs.tendsto x |>.comp hu_tend))).sub
        tendsto_const_nhds
    exact le_of_tendsto htend (Eventually.of_forall hseq)
  rw [abs_le]
  constructor <;> linarith

/-- **Two-Sided Linear Upper Growth Bound:** for `k ≠ 0, σ ≠ 0` and every `Monotone` global
minimizer `f`, `|f(x)| ≤ (1 + √(98 / (k² + 98))) |x| + √(144 + 4 (9 |σ| + 2)²) / |k|`. -/
theorem abs_le_of_monotone_optimal {k σ : ℝ} (hk : k ≠ 0) (hσ : σ ≠ 0) {f : ℝ → ℝ}
    (hf_mono : Monotone f) (hopt : reducedECost k σ f = optimalECost k σ) (x : ℝ) :
    |f x| ≤ (1 + √(98 / (k ^ 2 + 98))) * |x| + √(144 + 4 * (9 * |σ| + 2) ^ 2) / |k| := by
  have h := abs_sub_le_of_monotone_optimal hk hσ hf_mono hopt x
  have htri : |f x| ≤ |f x - x| + |x| := by
    simpa [sub_add_cancel] using abs_add_le (f x - x) x
  linarith

/-- **Two-Sided Linear Lower Growth (Coercivity) Bound:** for `k ≠ 0, σ ≠ 0` and every `Monotone`
global minimizer `f`, `(1 - √(98 / (k² + 98))) |x| - √(144 + 4 (9 |σ| + 2)²) / |k| ≤ |f(x)|`
with strictly positive slope `1 - √(98 / (k² + 98)) > 0`. -/
theorem le_abs_of_monotone_optimal {k σ : ℝ} (hk : k ≠ 0) (hσ : σ ≠ 0) {f : ℝ → ℝ}
    (hf_mono : Monotone f) (hopt : reducedECost k σ f = optimalECost k σ) (x : ℝ) :
    (1 - √(98 / (k ^ 2 + 98))) * |x| - √(144 + 4 * (9 * |σ| + 2) ^ 2) / |k| ≤ |f x| := by
  have h := abs_sub_le_of_monotone_optimal hk hσ hf_mono hopt x
  have htri : |x| - |f x| ≤ |f x - x| := by
    rw [abs_sub_comm]
    exact abs_sub_abs_le_abs_sub x (f x)
  linarith

/-- The contraction constant `√(98 / (k² + 98))` is strictly less than `1` for `k ≠ 0`. -/
lemma sqrt_contraction_lt_one {k : ℝ} (hk : k ≠ 0) :
    √(98 / (k ^ 2 + 98)) < 1 := by
  have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  rw [Real.sqrt_lt' zero_lt_one, one_pow, div_lt_one (by linarith)]
  linarith

/-- **Unboundedness at `+∞`:** every `Monotone` global minimizer satisfies `f(x) → +∞` as
`x → +∞`. -/
theorem tendsto_atTop_atTop_of_monotone_optimal {k σ : ℝ} (hk : k ≠ 0) (hσ : σ ≠ 0) {f : ℝ → ℝ}
    (hf_mono : Monotone f) (hopt : reducedECost k σ f = optimalECost k σ) :
    Tendsto f atTop atTop := by
  set θ := √(98 / (k ^ 2 + 98))
  set D := √(144 + 4 * (9 * |σ| + 2) ^ 2) / |k|
  have hpos : 0 < 1 - θ := sub_pos.mpr (sqrt_contraction_lt_one hk)
  refine tendsto_atTop_mono' atTop (f₁ := fun x : ℝ ↦ (1 - θ) * x - D) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    have h := (abs_le.mp (abs_sub_le_of_monotone_optimal hk hσ hf_mono hopt x)).1
    rw [abs_of_nonneg hx] at h
    linarith
  · exact (tendsto_id.const_mul_atTop hpos).atTop_add tendsto_const_nhds

/-- **Unboundedness at `-∞`:** every `Monotone` global minimizer satisfies `f(x) → -∞` as
`x → -∞`. -/
theorem tendsto_atBot_atBot_of_monotone_optimal {k σ : ℝ} (hk : k ≠ 0) (hσ : σ ≠ 0) {f : ℝ → ℝ}
    (hf_mono : Monotone f) (hopt : reducedECost k σ f = optimalECost k σ) :
    Tendsto f atBot atBot := by
  set θ := √(98 / (k ^ 2 + 98))
  set D := √(144 + 4 * (9 * |σ| + 2) ^ 2) / |k|
  have hpos : 0 < 1 - θ := sub_pos.mpr (sqrt_contraction_lt_one hk)
  refine tendsto_atBot_mono' atBot (f₁ := fun x : ℝ ↦ (1 - θ) * x + D) (f₂ := f) ?_ ?_
  · filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
    have h := (abs_le.mp (abs_sub_le_of_monotone_optimal hk hσ hf_mono hopt x)).2
    rw [abs_of_nonpos hx] at h
    linarith
  · exact (tendsto_id.const_mul_atBot hpos).atBot_add tendsto_const_nhds

/-- **Sharp-Constant Linear Upper Bound (a.e.):** using an anchor point `u₀` with `|u₀| ≤ 3 |σ|`
and `ψ_{g*}(u₀) ≤ 2`, every measurable global minimizer satisfies
`|f(x)| ≤ 2 |x| + 3 |σ| + √2 / |k|` for `stateMeasure σ`-a.e. `x : ℝ`. -/
theorem ae_abs_le_two_mul_of_optimal {k : ℝ} (hk : k ≠ 0) (σ : ℝ) {f : ℝ → ℝ}
    (hf : Measurable f) (hopt : reducedECost k σ f = optimalECost k σ) :
    ∀ᵐ x ∂(stateMeasure σ), |f x| ≤ 2 * |x| + 3 * |σ| + √2 / |k| := by
  have hfin_red : reducedECost k σ f ≠ ⊤ := hopt.trans_lt (optimalECost_lt_top k σ) |>.ne
  have h1fin : stage1ECost k σ f ≠ ⊤ := by
    rw [reducedECost_eq_add_gaussianEMMSE k σ hf] at hfin_red
    exact (ENNReal.add_ne_top.mp hfin_red).1
  have hf_L2 : MemLp f 2 (stateMeasure σ) := memLp_of_stage1ECost_ne_top hk hf h1fin
  set Q := (stateMeasure σ).map f
  have : IsProbabilityMeasure Q := ⟨by simp [Q, Measure.map_apply hf MeasurableSet.univ]⟩
  have hQL2 : MemLp id 2 Q := (memLp_map_measure_iff (by fun_prop) hf.aemeasurable).mpr hf_L2
  set g := gaussianBayesEstimator Q
  -- Find an anchor point `u₀ ∈ [-3|σ|, 3|σ|]` with `ψ_g(u₀) ≤ 2`
  have hex_anchor : ∃ u₀ : ℝ, |u₀| ≤ 3 * |σ| ∧ gaussianCondRisk g u₀ ≤ 2 := by
    set R := 3 * |σ|
    have hmass : ENNReal.ofReal (1 / 2) ≤ Q (Set.Icc (-R) R) :=
      measure_Icc_ge_half_of_optimal hk σ hf hopt
    have hmass_real : 1 / 2 ≤ (Q (Set.Icc (-R) R)).toReal := by
      have := ENNReal.toReal_mono (measure_ne_top Q _) hmass
      rwa [ENNReal.toReal_ofReal (by norm_num)] at this
    by_contra hnone
    push Not at hnone
    have hcont_psi : Continuous (gaussianCondRisk g) :=
      (contDiff_gaussianCondRisk_bayesEstimator Q).continuous
    have hint_psi : Integrable (gaussianCondRisk g) Q := by
      have hmmse_lt : gaussianEMMSE Q < ⊤ := gaussianEMMSEWithVar_lt_top Q 1
      obtain ⟨A, B, hA, _, hbound⟩ := exists_linear_bound_gaussianBayesEstimator Q
      refine ⟨hcont_psi.measurable.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      have heq : (fun u ↦ ‖gaussianCondRisk g u‖ₑ) = fun u ↦ gaussianECondRisk g u := by
        ext u
        rw [Real.eNorm_eq_ofReal (gaussianCondRisk_nonneg g u),
          gaussianECondRisk_eq_ofReal_of_linear_bound (measurable_gaussianBayesEstimator Q)
            hA hbound u]
      rw [heq, ← gaussianEMMSE_eq_lintegral_gaussianECondRisk Q hQL2]
      exact hmmse_lt
    -- Strict lower bound: `∫_{[-R, R]} ψ_g dQ > 2 * Q([-R, R]) ≥ 1 ≥ mmse(Q)`
    have hset_int : 2 * (Q (Set.Icc (-R) R)).toReal <
        ∫ u in Set.Icc (-R) R, gaussianCondRisk g u ∂Q := by
      have hdiff_pos : 0 < ∫ u in Set.Icc (-R) R, (gaussianCondRisk g u - 2) ∂Q := by
        rw [integral_pos_iff_support_of_nonneg_ae]
        · have hsub : Set.Icc (-R) R ⊆ Function.support (fun u ↦ gaussianCondRisk g u - 2) := by
            intro u hu
            simp only [Function.mem_support, ne_eq, sub_eq_zero]
            exact (hnone u (abs_le.mpr hu)).ne'
          rw [Measure.restrict_apply' measurableSet_Icc]
          have hmeas_pos : 0 < Q (Set.Icc (-R) R) :=
            lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by norm_num)) hmass
          exact lt_of_lt_of_le hmeas_pos (measure_mono (Set.subset_inter hsub Subset.rfl))
        · filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
          change (0 : ℝ) ≤ gaussianCondRisk g u - 2
          linarith [hnone u (abs_le.mpr hu)]
        · exact hint_psi.integrableOn.sub (integrableOn_const (measure_ne_top Q _))
      rw [integral_sub hint_psi.integrableOn (integrableOn_const (measure_ne_top Q _)),
        setIntegral_const, smul_eq_mul] at hdiff_pos
      change 0 < (∫ u in Set.Icc (-R) R, gaussianCondRisk g u ∂Q) -
        (Q (Set.Icc (-R) R)).toReal * 2 at hdiff_pos
      linarith
    have hle_total : ∫ u in Set.Icc (-R) R, gaussianCondRisk g u ∂Q ≤ gaussianMMSE Q := by
      rw [gaussianMMSE_eq_integral_gaussianCondRisk Q hQL2]
      exact setIntegral_le_integral hint_psi (ae_of_all _ fun u ↦ gaussianCondRisk_nonneg g u)
    linarith [gaussianMMSE_le_one Q]
  obtain ⟨u₀, hu₀_abs, hu₀_psi⟩ := hex_anchor
  have hk2_pos : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  filter_upwards [ae_isMinOn_stage1PointwiseCost_of_optimal hk σ hf hopt] with x hx
  have hmin := hx u₀
  unfold stage1PointwiseCost at hmin
  have hpsi_nn : 0 ≤ gaussianCondRisk g (f x) := gaussianCondRisk_nonneg g (f x)
  have hsq : (f x - x) ^ 2 ≤ (u₀ - x) ^ 2 + 2 / k ^ 2 := by
    have h1 : k ^ 2 * (f x - x) ^ 2 ≤ k ^ 2 * (u₀ - x) ^ 2 + 2 := by linarith
    have hdiv := div_le_div_of_nonneg_right h1 hk2_pos.le
    rw [mul_div_cancel_left₀ _ hk2_pos.ne'] at hdiv
    refine hdiv.trans_eq ?_
    field_simp
  have hsqrt_le : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → √(a + b) ≤ √a + √b := fun a b ha hb ↦ by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by
      rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
      nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]⟩
  have hdisp : |f x - x| ≤ |u₀ - x| + √2 / |k| := by
    calc
      |f x - x| = √((f x - x) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ √((u₀ - x) ^ 2 + 2 / k ^ 2) := Real.sqrt_le_sqrt hsq
      _ ≤ √((u₀ - x) ^ 2) + √(2 / k ^ 2) := hsqrt_le _ _ (sq_nonneg _) (by positivity)
      _ = |u₀ - x| + √2 / |k| := by
          rw [Real.sqrt_sq_eq_abs, Real.sqrt_div (by norm_num), Real.sqrt_sq_eq_abs]
  have htri1 : |f x| ≤ |f x - x| + |x| := by
    simpa [sub_add_cancel] using abs_add_le (f x - x) x
  have htri2 : |u₀ - x| ≤ |u₀| + |x| := abs_sub u₀ x
  linarith

/-- **Everywhere Sharp-Constant Linear Upper Bound for Monotone Optimizers:**
`|f(x)| ≤ 2 |x| + 3 |σ| + √2 / |k|` for ALL `x : ℝ`. -/
theorem abs_le_two_mul_of_monotone_optimal {k σ : ℝ} (hk : k ≠ 0) (hσ : σ ≠ 0) {f : ℝ → ℝ}
    (hf_mono : Monotone f) (hopt : reducedECost k σ f = optimalECost k σ) (x : ℝ) :
    |f x| ≤ 2 * |x| + 3 * |σ| + √2 / |k| := by
  set R₀ := 3 * |σ| + √2 / |k|
  have hae_vol : ∀ᵐ t ∂volume, |f t| ≤ 2 * |t| + R₀ := by
    have hae := (volume_absolutelyContinuous_stateMeasure hσ)
      (ae_abs_le_two_mul_of_optimal hk σ hf_mono.measurable hopt)
    filter_upwards [hae] with t ht
    dsimp only [R₀]
    linarith
  obtain ⟨u, hu_lt, hu_bd, hu_tend⟩ := exists_seq_lt_tendsto_of_ae hae_vol x
  obtain ⟨v, hv_gt, hv_bd, hv_tend⟩ := exists_seq_gt_tendsto_of_ae hae_vol x
  have hupper : f x ≤ 2 * |x| + R₀ := by
    have hseq : ∀ n, f x ≤ 2 * |v n| + R₀ := fun n ↦
      (hf_mono (hv_gt n).le).trans ((le_abs_self _).trans (hv_bd n))
    have htend : Tendsto (fun n ↦ 2 * |v n| + R₀) atTop (𝓝 (2 * |x| + R₀)) :=
      (tendsto_const_nhds.mul (continuous_abs.tendsto x |>.comp hv_tend)).add tendsto_const_nhds
    exact ge_of_tendsto htend (Eventually.of_forall hseq)
  have hlower : -(2 * |x| + R₀) ≤ f x := by
    have hseq : ∀ n, -(2 * |u n| + R₀) ≤ f x := fun n ↦
      (neg_le.mp ((neg_le_abs _).trans (hu_bd n))).trans (hf_mono (hu_lt n).le)
    have htend : Tendsto (fun n ↦ -(2 * |u n| + R₀)) atTop (𝓝 (-(2 * |x| + R₀))) :=
      ((tendsto_const_nhds.mul
        (continuous_abs.tendsto x |>.comp hu_tend)).add tendsto_const_nhds).neg
    exact le_of_tendsto htend (Eventually.of_forall hseq)
  rw [abs_le]
  dsimp only [R₀] at hlower hupper
  constructor <;> linarith

/-- **All `L^p` Moments Are Finite:** for `k ≠ 0`, every measurable global minimizer `f` belongs to
`L^p(N(0, σ²))` for EVERY `p : ℝ≥0` (and its law `Q* = (stateMeasure σ).map f` satisfies
`MemLp id p Q*`). -/
theorem memLp_of_optimal {k : ℝ} (hk : k ≠ 0) (σ : ℝ) {f : ℝ → ℝ}
    (hf : Measurable f) (hopt : reducedECost k σ f = optimalECost k σ) (p : ℝ≥0) :
    MemLp f p (stateMeasure σ) := by
  set R₀ := 3 * |σ| + √2 / |k|
  have hdom : MemLp (fun x : ℝ ↦ 2 * |x| + R₀) p (stateMeasure σ) :=
    (((memLp_id_stateMeasure σ p).norm.const_mul 2).add (memLp_const R₀))
  refine hdom.mono' hf.aestronglyMeasurable ?_
  filter_upwards [ae_abs_le_two_mul_of_optimal hk σ hf hopt] with x hx
  rw [Real.norm_eq_abs]
  dsimp only [R₀]
  linarith

/-- All `L^p` moments of the induced Stage 1 distribution `Q* = (stateMeasure σ).map f` are
finite. -/
theorem memLp_id_map_of_optimal {k : ℝ} (hk : k ≠ 0) (σ : ℝ) {f : ℝ → ℝ}
    (hf : Measurable f) (hopt : reducedECost k σ f = optimalECost k σ) (p : ℝ≥0) :
    MemLp id p ((stateMeasure σ).map f) :=
  (memLp_map_measure_iff (by fun_prop) hf.aemeasurable).mpr (memLp_of_optimal hk σ hf hopt p)

/-- Two-sided Gaussian Chernoff tail bound for `stateMeasure σ`: for `σ ≠ 0` and `a ≥ 0`,
`stateMeasure σ {x | a ≤ |x|} ≤ ENNReal.ofReal (2 * exp (-a² / (2 σ²)))`. -/
lemma stateMeasure_abs_ge_le_exp {σ : ℝ} (hσ : σ ≠ 0) {a : ℝ} (ha : 0 ≤ a) :
    stateMeasure σ {x : ℝ | a ≤ |x|} ≤ ENNReal.ofReal (2 * rexp (-a ^ 2 / (2 * σ ^ 2))) := by
  set v : ℝ≥0 := .mk (σ ^ 2) (sq_nonneg σ)
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  set t := a / σ ^ 2
  have ht : 0 ≤ t := by positivity
  have hint_pos : Integrable (fun x : ℝ ↦ rexp (t * x)) (stateMeasure σ) :=
    integrable_exp_mul_gaussianReal t
  have hint_neg : Integrable (fun x : ℝ ↦ rexp ((-t) * x)) (stateMeasure σ) :=
    integrable_exp_mul_gaussianReal (-t)
  have hmgf_pos : mgf id (stateMeasure σ) t = rexp (σ ^ 2 * t ^ 2 / 2) := by
    simpa [stateMeasure, v] using congr_fun (mgf_id_gaussianReal (μ := 0) (v := v)) t
  have hmgf_neg : mgf id (stateMeasure σ) (-t) = rexp (σ ^ 2 * t ^ 2 / 2) := by
    simpa [stateMeasure, v, neg_sq] using congr_fun (mgf_id_gaussianReal (μ := 0) (v := v)) (-t)
  have hupper : (stateMeasure σ).real {x : ℝ | a ≤ x} ≤ rexp (-a ^ 2 / (2 * σ ^ 2)) := by
    have h := measure_ge_le_exp_mul_mgf (μ := stateMeasure σ) (X := id) (t := t) a ht hint_pos
    rw [hmgf_pos, ← Real.exp_add] at h
    refine h.trans_eq (congr_arg Real.exp ?_)
    dsimp only [t]
    field_simp
    ring
  have hlower : (stateMeasure σ).real {x : ℝ | x ≤ -a} ≤ rexp (-a ^ 2 / (2 * σ ^ 2)) := by
    have h := measure_le_le_exp_mul_mgf (μ := stateMeasure σ) (X := id) (t := -t) (-a)
      (neg_nonpos.mpr ht) hint_neg
    rw [hmgf_neg, ← Real.exp_add] at h
    refine h.trans_eq (congr_arg Real.exp ?_)
    dsimp only [t]
    field_simp
    ring
  have hsub : {x : ℝ | a ≤ |x|} ⊆ {x : ℝ | a ≤ x} ∪ {x : ℝ | x ≤ -a} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hx ⊢
    exact le_abs'.mp hx |>.symm
  have hE : stateMeasure σ {x : ℝ | a ≤ |x|} ≤
      stateMeasure σ {x : ℝ | a ≤ x} + stateMeasure σ {x : ℝ | x ≤ -a} :=
    (measure_mono hsub).trans (measure_union_le _ _)
  have hR : (stateMeasure σ {x : ℝ | a ≤ |x|}).toReal ≤ 2 * rexp (-a ^ 2 / (2 * σ ^ 2)) := by
    have hto := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hE
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hto
    change (stateMeasure σ {x : ℝ | a ≤ |x|}).toReal ≤
      (stateMeasure σ).real {x : ℝ | a ≤ x} + (stateMeasure σ).real {x : ℝ | x ≤ -a} at hto
    linarith
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal hR

/-- **Sub-Gaussian Upper Tail Bound for Optimal Stage 1 Distributions:** for `k ≠ 0`, `σ ≠ 0`,
any measurable global minimizer `f`, and `R₀ = 3 |σ| + √2 / |k|`, for every `t ≥ R₀`:
`((stateMeasure σ).map f) {u | t ≤ |u|} ≤ ENNReal.ofReal (2 * exp (-(t - R₀)² / (8 σ²)))`. -/
theorem measure_abs_ge_le_of_optimal {k σ : ℝ} (hk : k ≠ 0) (hσ : σ ≠ 0) {f : ℝ → ℝ}
    (hf : Measurable f) (hopt : reducedECost k σ f = optimalECost k σ)
    {t : ℝ} (ht : 3 * |σ| + √2 / |k| ≤ t) :
    ((stateMeasure σ).map f) {u : ℝ | t ≤ |u|} ≤
      ENNReal.ofReal (2 * rexp (-(t - (3 * |σ| + √2 / |k|)) ^ 2 / (8 * σ ^ 2))) := by
  set R₀ := 3 * |σ| + √2 / |k|
  have hms : MeasurableSet {u : ℝ | t ≤ |u|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  rw [Measure.map_apply hf hms]
  have hae : ∀ᵐ x ∂(stateMeasure σ), |f x| ≤ 2 * |x| + R₀ := by
    filter_upwards [ae_abs_le_two_mul_of_optimal hk σ hf hopt] with x hx
    dsimp only [R₀]
    linarith
  have hsub : f ⁻¹' {u : ℝ | t ≤ |u|} ⊆
      {x : ℝ | (t - R₀) / 2 ≤ |x|} ∪ {x : ℝ | ¬ |f x| ≤ 2 * |x| + R₀} := by
    intro x hx
    by_cases hbd : |f x| ≤ 2 * |x| + R₀
    · refine Or.inl ?_
      change t ≤ |f x| at hx
      change (t - R₀) / 2 ≤ |x|
      linarith
    · exact Or.inr hbd
  have hle : stateMeasure σ (f ⁻¹' {u : ℝ | t ≤ |u|}) ≤
      stateMeasure σ {x : ℝ | (t - R₀) / 2 ≤ |x|} := by
    calc
      stateMeasure σ (f ⁻¹' {u : ℝ | t ≤ |u|})
        ≤ stateMeasure σ {x : ℝ | (t - R₀) / 2 ≤ |x|} +
            stateMeasure σ {x : ℝ | ¬ |f x| ≤ 2 * |x| + R₀} :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ = stateMeasure σ {x : ℝ | (t - R₀) / 2 ≤ |x|} := by
          rw [ae_iff.mp hae, add_zero]
  refine hle.trans ?_
  have htail := stateMeasure_abs_ge_le_exp hσ (a := (t - R₀) / 2) (by linarith)
  refine htail.trans_eq ?_
  congr 3
  ring

/-- **Strict Positivity of the Upper Tail:** for `k ≠ 0, σ ≠ 0` and every measurable global
minimizer `f`, `((stateMeasure σ).map f) (Ici t) > 0` for ALL `t : ℝ`. -/
theorem measure_Ici_pos_of_optimal {k σ : ℝ} (hk : k ≠ 0) (hσ : σ ≠ 0) {f : ℝ → ℝ}
    (hf : Measurable f) (hopt : reducedECost k σ f = optimalECost k σ) (t : ℝ) :
    0 < ((stateMeasure σ).map f) (Set.Ici t) := by
  set Q := (stateMeasure σ).map f
  set f' := monotoneRearrangement σ f
  have hmap : (stateMeasure σ).map f' = Q := map_monotoneRearrangement hσ hf
  have hf'_mono : Monotone f' := monotone_monotoneRearrangement hσ f
  have hf'_opt : reducedECost k σ f' = optimalECost k σ :=
    le_antisymm ((reducedECost_monotoneRearrangement_le k hσ hf).trans_eq hopt)
      (optimalECost_le_reducedECost k σ hf'_mono.measurable)
  obtain ⟨M, hM⟩ := ((tendsto_atTop_atTop_of_monotone_optimal hk hσ hf'_mono hf'_opt).eventually
    (eventually_ge_atTop t)).exists_forall_of_atTop
  rw [← hmap, Measure.map_apply hf'_mono.measurable measurableSet_Ici]
  have hsub : Set.Ici M ⊆ f' ⁻¹' Set.Ici t := fun x hx ↦ hM x hx
  have hvol : volume (Set.Ici M) ≠ 0 := by rw [Real.volume_Ici]; exact ENNReal.top_ne_zero
  have hpos : stateMeasure σ (Set.Ici M) ≠ 0 := fun h0 ↦
    hvol ((volume_absolutelyContinuous_stateMeasure hσ) h0)
  exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hpos) (measure_mono hsub)

/-- **Strict Positivity of the Lower Tail:** for `k ≠ 0, σ ≠ 0` and every measurable global
minimizer `f`, `((stateMeasure σ).map f) (Iic t) > 0` for ALL `t : ℝ`. -/
theorem measure_Iic_pos_of_optimal {k σ : ℝ} (hk : k ≠ 0) (hσ : σ ≠ 0) {f : ℝ → ℝ}
    (hf : Measurable f) (hopt : reducedECost k σ f = optimalECost k σ) (t : ℝ) :
    0 < ((stateMeasure σ).map f) (Set.Iic t) := by
  set Q := (stateMeasure σ).map f
  set f' := monotoneRearrangement σ f
  have hmap : (stateMeasure σ).map f' = Q := map_monotoneRearrangement hσ hf
  have hf'_mono : Monotone f' := monotone_monotoneRearrangement hσ f
  have hf'_opt : reducedECost k σ f' = optimalECost k σ :=
    le_antisymm ((reducedECost_monotoneRearrangement_le k hσ hf).trans_eq hopt)
      (optimalECost_le_reducedECost k σ hf'_mono.measurable)
  obtain ⟨M, hM⟩ := eventually_atBot.mp
    ((tendsto_atBot_atBot_of_monotone_optimal hk hσ hf'_mono hf'_opt).eventually
      (eventually_le_atBot t))
  rw [← hmap, Measure.map_apply hf'_mono.measurable measurableSet_Iic]
  have hsub : Set.Iic M ⊆ f' ⁻¹' Set.Iic t := fun x hx ↦ hM x hx
  have hvol : volume (Set.Iic M) ≠ 0 := by rw [Real.volume_Iic]; exact ENNReal.top_ne_zero
  have hpos : stateMeasure σ (Set.Iic M) ≠ 0 := fun h0 ↦
    hvol ((volume_absolutelyContinuous_stateMeasure hσ) h0)
  exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hpos) (measure_mono hsub)

/-- **No A.e. Bounded / Compactly Supported Policy Is Globally Optimal:** for `k ≠ 0` and `σ ≠ 0`,
any measurable policy `f` with `∃ M, ∀ᵐ x ∂(stateMeasure σ), |f x| ≤ M` is strictly suboptimal. -/
theorem not_optimal_of_ae_bdd {k σ : ℝ} (hk : k ≠ 0) (hσ : σ ≠ 0) {f : ℝ → ℝ}
    (hf : Measurable f) (hbdd : ∃ M : ℝ, ∀ᵐ x ∂(stateMeasure σ), |f x| ≤ M) :
    optimalECost k σ < reducedECost k σ f := by
  refine lt_of_le_of_ne (optimalECost_le_reducedECost k σ hf) fun heq ↦ ?_
  obtain ⟨M, hM⟩ := hbdd
  have hpos := measure_Ici_pos_of_optimal hk hσ hf heq.symm (M + 1)
  rw [Measure.map_apply hf measurableSet_Ici] at hpos
  have hsub : f ⁻¹' Set.Ici (M + 1) ⊆ {x : ℝ | ¬ |f x| ≤ M} := by
    intro x hx hle
    change M + 1 ≤ f x at hx
    linarith [le_abs_self (f x)]
  have hzero : stateMeasure σ (f ⁻¹' Set.Ici (M + 1)) = 0 :=
    measure_mono_null hsub (ae_iff.mp hM)
  exact hpos.ne' hzero

/-- Real-valued version of `not_optimal_of_ae_bdd`: every a.e. bounded measurable policy `f`
automatically belongs to `L²(N(0, σ²))` and satisfies `optimalCost k σ < reducedCost k σ f`. -/
theorem not_optimal_of_ae_bdd_real {k σ : ℝ} (hk : k ≠ 0) (hσ : σ ≠ 0) {f : ℝ → ℝ}
    (hf : Measurable f) (hbdd : ∃ M : ℝ, ∀ᵐ x ∂(stateMeasure σ), |f x| ≤ M) :
    optimalCost k σ < reducedCost k σ f := by
  obtain ⟨M, hM⟩ := hbdd
  have hf_L2 : MemLp f 2 (stateMeasure σ) :=
    (memLp_top_of_bound hf.aestronglyMeasurable M
      (by filter_upwards [hM] with x hx; simpa [Real.norm_eq_abs] using hx)).mono_exponent le_top
  have hlt := not_optimal_of_ae_bdd hk hσ hf ⟨M, hM⟩
  rw [← ofReal_optimalCost k σ,
    ← ENNReal.ofReal_toReal (reducedECost_lt_top k σ hf hf_L2).ne] at hlt
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (optimalCost_nonneg k σ)).mp hlt

/-- For `k ≠ 0` and `σ = 0`, the unique globally optimal Wu–Verdú distribution is
`Measure.dirac 0`. -/
theorem eq_dirac_zero_of_optimal_distribution_zero {k : ℝ} (hk : k ≠ 0) {Q : Measure ℝ}
    [IsProbabilityMeasure Q] (hopt : wuVerduEObj k 0 Q = optimalECost k 0) :
    Q = Measure.dirac 0 := by
  rw [optimalECost_zero_right, wuVerduEObj, stateMeasure_zero, add_eq_zero] at hopt
  have hk2 : ENNReal.ofReal (k ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero hk)).ne'
  have hw0 : eWassersteinSq (Measure.dirac 0) Q = 0 :=
    (mul_eq_zero.mp hopt.1).resolve_left hk2
  exact ((eWassersteinSq_eq_zero_iff (Measure.dirac 0) Q).mp hw0).symm

/-- **Zero-Mean Property for Optimal Wu–Verdú Distributions:** for `k ≠ 0` and any `σ : ℝ`, every
optimal distribution `Q*` satisfies `∫ u, u ∂Q* = 0`. -/
theorem integral_id_eq_zero_of_optimal_distribution {k : ℝ} (hk : k ≠ 0) (σ : ℝ)
    {Q : Measure ℝ} [IsProbabilityMeasure Q] (hopt : wuVerduEObj k σ Q = optimalECost k σ) :
    ∫ u, u ∂Q = 0 := by
  by_cases hσ : σ = 0
  · subst hσ
    rw [eq_dirac_zero_of_optimal_distribution_zero hk hopt, integral_dirac]
  · have : NullSingletonClass (stateMeasure σ) := nullSingletonClass_stateMeasure hσ
    set f := monotoneTransport (stateMeasure σ) Q
    have hf_opt : reducedECost k σ f = optimalECost k σ := by
      rw [reducedECost_monotoneTransport k hσ Q, hopt]
    have hmap : (stateMeasure σ).map f = Q := map_monotoneTransport (stateMeasure σ) Q
    rw [← hmap]
    exact integral_id_map_eq_zero_of_optimal hk σ
      (measurable_monotoneTransport (stateMeasure σ) Q) hf_opt

/-- **Global Second-Moment Bound for Optimal Wu–Verdú Distributions:** for `k ≠ 0` and any `σ : ℝ`,
every optimal distribution `Q*` satisfies `∫ u, u ^ 2 ∂Q* ≤ 4 * σ ^ 2`. -/
theorem integral_sq_le_four_mul_sq_of_optimal_distribution {k : ℝ} (hk : k ≠ 0) (σ : ℝ)
    {Q : Measure ℝ} [IsProbabilityMeasure Q] (hopt : wuVerduEObj k σ Q = optimalECost k σ) :
    ∫ u, u ^ 2 ∂Q ≤ 4 * σ ^ 2 := by
  by_cases hσ : σ = 0
  · subst hσ
    rw [eq_dirac_zero_of_optimal_distribution_zero hk hopt, integral_dirac]
    norm_num
  · have : NullSingletonClass (stateMeasure σ) := nullSingletonClass_stateMeasure hσ
    set f := monotoneTransport (stateMeasure σ) Q
    have hf_opt : reducedECost k σ f = optimalECost k σ := by
      rw [reducedECost_monotoneTransport k hσ Q, hopt]
    have hmap : (stateMeasure σ).map f = Q := map_monotoneTransport (stateMeasure σ) Q
    rw [← hmap, integral_map (measurable_monotoneTransport (stateMeasure σ) Q).aemeasurable
      (by fun_prop)]
    exact integral_sq_le_four_mul_sq_of_optimal hk σ
      (measurable_monotoneTransport (stateMeasure σ) Q) hf_opt

/-- **All `L^p` Moments Finite for Optimal Wu–Verdú Distributions:** for `k ≠ 0` and any `σ : ℝ`,
every optimal distribution `Q*` satisfies `MemLp id p Q*` for every `p : ℝ≥0`. -/
theorem memLp_id_of_optimal_distribution {k : ℝ} (hk : k ≠ 0) (σ : ℝ)
    {Q : Measure ℝ} [IsProbabilityMeasure Q] (hopt : wuVerduEObj k σ Q = optimalECost k σ)
    (p : ℝ≥0) :
    MemLp id p Q := by
  by_cases hσ : σ = 0
  · subst hσ
    rw [eq_dirac_zero_of_optimal_distribution_zero hk hopt]
    exact (memLp_top_of_bound measurable_id.aestronglyMeasurable 0 (by simp)).mono_exponent le_top
  · have : NullSingletonClass (stateMeasure σ) := nullSingletonClass_stateMeasure hσ
    set f := monotoneTransport (stateMeasure σ) Q
    have hf_opt : reducedECost k σ f = optimalECost k σ := by
      rw [reducedECost_monotoneTransport k hσ Q, hopt]
    have hmap : (stateMeasure σ).map f = Q := map_monotoneTransport (stateMeasure σ) Q
    rw [← hmap]
    exact memLp_id_map_of_optimal hk σ
      (measurable_monotoneTransport (stateMeasure σ) Q) hf_opt p

/-- **Sub-Gaussian Upper Tail for Optimal Wu–Verdú Distributions:** for `k ≠ 0, σ ≠ 0`, any optimal
distribution `Q*`, and `t ≥ 3 |σ| + √2 / |k|`,
`Q* {u | t ≤ |u|} ≤ ENNReal.ofReal (2 * exp (-(t - (3 |σ| + √2 / |k|))² / (8 σ²)))`. -/
theorem measure_abs_ge_le_of_optimal_distribution {k σ : ℝ} (hk : k ≠ 0) (hσ : σ ≠ 0)
    {Q : Measure ℝ} [IsProbabilityMeasure Q] (hopt : wuVerduEObj k σ Q = optimalECost k σ)
    {t : ℝ} (ht : 3 * |σ| + √2 / |k| ≤ t) :
    Q {u : ℝ | t ≤ |u|} ≤
      ENNReal.ofReal (2 * rexp (-(t - (3 * |σ| + √2 / |k|)) ^ 2 / (8 * σ ^ 2))) := by
  have : NullSingletonClass (stateMeasure σ) := nullSingletonClass_stateMeasure hσ
  set f := monotoneTransport (stateMeasure σ) Q
  have hf_opt : reducedECost k σ f = optimalECost k σ := by
    rw [reducedECost_monotoneTransport k hσ Q, hopt]
  have hmap : (stateMeasure σ).map f = Q := map_monotoneTransport (stateMeasure σ) Q
  rw [← hmap]
  exact measure_abs_ge_le_of_optimal hk hσ
    (measurable_monotoneTransport (stateMeasure σ) Q) hf_opt ht

/-- **Strict Positivity of Upper and Lower Tails for Optimal Wu–Verdú Distributions:** for
`k ≠ 0, σ ≠ 0`, every optimal distribution `Q*` puts strictly positive mass on every half-line
`[t, ∞)` and `(-∞, t]`. -/
theorem measure_Ici_pos_of_optimal_distribution {k σ : ℝ} (hk : k ≠ 0) (hσ : σ ≠ 0)
    {Q : Measure ℝ} [IsProbabilityMeasure Q] (hopt : wuVerduEObj k σ Q = optimalECost k σ)
    (t : ℝ) :
    0 < Q (Set.Ici t) := by
  have : NullSingletonClass (stateMeasure σ) := nullSingletonClass_stateMeasure hσ
  set f := monotoneTransport (stateMeasure σ) Q
  have hf_opt : reducedECost k σ f = optimalECost k σ := by
    rw [reducedECost_monotoneTransport k hσ Q, hopt]
  have hmap : (stateMeasure σ).map f = Q := map_monotoneTransport (stateMeasure σ) Q
  rw [← hmap]
  exact measure_Ici_pos_of_optimal hk hσ
    (measurable_monotoneTransport (stateMeasure σ) Q) hf_opt t

theorem measure_Iic_pos_of_optimal_distribution {k σ : ℝ} (hk : k ≠ 0) (hσ : σ ≠ 0)
    {Q : Measure ℝ} [IsProbabilityMeasure Q] (hopt : wuVerduEObj k σ Q = optimalECost k σ)
    (t : ℝ) :
    0 < Q (Set.Iic t) := by
  have : NullSingletonClass (stateMeasure σ) := nullSingletonClass_stateMeasure hσ
  set f := monotoneTransport (stateMeasure σ) Q
  have hf_opt : reducedECost k σ f = optimalECost k σ := by
    rw [reducedECost_monotoneTransport k hσ Q, hopt]
  have hmap : (stateMeasure σ).map f = Q := map_monotoneTransport (stateMeasure σ) Q
  rw [← hmap]
  exact measure_Iic_pos_of_optimal hk hσ
    (measurable_monotoneTransport (stateMeasure σ) Q) hf_opt t

/-- **No Compactly Supported Distribution Is Globally Optimal:** for `k ≠ 0` and `σ ≠ 0`, any
probability measure `Q` supported on a bounded interval `[-M, M]` (`Q (Icc (-M) M)ᶜ = 0`) is
strictly suboptimal in the Wu–Verdú objective. -/
theorem not_optimal_of_compact_support {k σ : ℝ} (hk : k ≠ 0) (hσ : σ ≠ 0)
    {Q : Measure ℝ} [hQ : IsProbabilityMeasure Q] {M : ℝ} (hsupp : Q (Set.Icc (-M) M)ᶜ = 0) :
    optimalECost k σ < wuVerduEObj k σ Q := by
  have hle : optimalECost k σ ≤ wuVerduEObj k σ Q := by
    rw [optimalECost_eq_iInf_wuVerduEObj]
    exact iInf₂_le Q hQ
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hpos := measure_Ici_pos_of_optimal_distribution hk hσ heq.symm (M + 1)
  have hsub : Set.Ici (M + 1) ⊆ (Set.Icc (-M) M)ᶜ := fun u hu hmem ↦ by
    change M + 1 ≤ u at hu
    linarith [hmem.2]
  exact hpos.ne' (measure_mono_null hsub hsupp)

/-- Real-valued version of `not_optimal_of_compact_support`: every probability measure supported
on `[-M, M]` automatically belongs to `L²` and satisfies `optimalCost k σ < wuVerduObj k σ Q`. -/
theorem not_optimal_of_compact_support_real {k σ : ℝ} (hk : k ≠ 0) (hσ : σ ≠ 0)
    {Q : Measure ℝ} [IsProbabilityMeasure Q] {M : ℝ} (hsupp : Q (Set.Icc (-M) M)ᶜ = 0) :
    optimalCost k σ < wuVerduObj k σ Q := by
  have hQL2 : MemLp (id : ℝ → ℝ) 2 Q := by
    refine (memLp_top_of_bound measurable_id.aestronglyMeasurable (max M 0) ?_).mono_exponent le_top
    have hae : ∀ᵐ u ∂Q, u ∈ Set.Icc (-M) M := by
      rw [ae_iff]
      exact hsupp
    filter_upwards [hae] with u hu
    change ‖u‖ ≤ max M 0
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hu.1, le_max_left M 0], hu.2.trans (le_max_left M 0)⟩
  have hlt := not_optimal_of_compact_support hk hσ hsupp
  have hfin : wuVerduEObj k σ Q ≠ ⊤ := (wuVerduEObj_lt_top k σ hQL2).ne
  rw [← ofReal_optimalCost k σ, ← ENNReal.ofReal_toReal hfin] at hlt
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (optimalCost_nonneg k σ)).mp hlt

/-- **Upgraded Structural Existence Theorem:** for all `k ≠ 0` and `σ ≠ 0`, there exists a globally
optimal Stage 1 policy `f*` that is strictly increasing (`StrictMono`), left-continuous, zero-mean,
in `L^p(N(0, σ²))` for every `p : ℝ≥0`, induces an atomless distribution `Q*`, has a strictly
increasing real-analytic Bayes estimator `g*`, globally minimizes `stage1PointwiseCost k g* x` at
every `x : ℝ`, satisfies `0 ≤ Φ'(f*(x))` everywhere, and admits the real-analytic Euler–Lagrange
map `Φ = eulerLagrangeMap k g*` as an exact global left inverse (`Function.LeftInverse Φ f*`). -/
theorem exists_strictMono_optimal_policy_full {k σ : ℝ} (hk : k ≠ 0) (hσ : σ ≠ 0) :
    ∃ f : ℝ → ℝ,
      StrictMono f ∧
      (∀ x : ℝ, ContinuousWithinAt f (Set.Iic x) x) ∧
      (∀ p : ℝ≥0, MemLp f p (stateMeasure σ)) ∧
      (∫ x, f x ∂(stateMeasure σ) = 0) ∧
      let Q := (stateMeasure σ).map f
      let g := gaussianBayesEstimator Q
      let Φ := eulerLagrangeMap k g
      IsProbabilityMeasure Q ∧
      NullSingletonClass Q ∧
      StrictMono g ∧
      AnalyticOnNhd ℝ g Set.univ ∧
      AnalyticOnNhd ℝ Φ Set.univ ∧
      (∀ x u : ℝ, stage1PointwiseCost k g x (f x) ≤ stage1PointwiseCost k g x u) ∧
      (∀ x : ℝ, 0 ≤ deriv Φ (f x)) ∧
      Function.LeftInverse Φ f ∧
      witsenhausenECost k σ f g = optimalECost k σ ∧
      reducedECost k σ f = optimalECost k σ ∧
      reducedCost k σ f = optimalCost k σ ∧
      witsenhausenCost k σ f g = optimalCost k σ := by
  obtain ⟨Q, hQprob, _, hQE, _⟩ := exists_optimal_distribution k σ
  have : NullSingletonClass (stateMeasure σ) := nullSingletonClass_stateMeasure hσ
  set f := monotoneTransport (stateMeasure σ) Q
  have hf_mono : Monotone f :=
    monotone_monotoneTransport (stateMeasure σ) Q (cdf_stateMeasure_mem_Ioo hσ)
  have hf_left : ∀ x : ℝ, ContinuousWithinAt f (Set.Iic x) x :=
    continuousWithinAt_Iic_monotoneTransport_stateMeasure hσ Q
  have hf_optE : reducedECost k σ f = optimalECost k σ := by
    rw [reducedECost_monotoneTransport k hσ Q, hQE]
  have hf_optR : reducedCost k σ f = optimalCost k σ := by
    rw [reducedCost, optimalCost, hf_optE]
  have hmap : (stateMeasure σ).map f = Q := map_monotoneTransport (stateMeasure σ) Q
  have hf_L2 : MemLp f 2 (stateMeasure σ) := memLp_of_optimal hk σ hf_mono.measurable hf_optE 2
  refine ⟨f,
    strictMono_of_monotone_optimal hk hσ hf_mono hf_optE,
    hf_left,
    memLp_of_optimal hk σ hf_mono.measurable hf_optE,
    integral_eq_zero_of_optimal hk σ hf_mono.measurable hf_optE,
    hmap.symm ▸ hQprob,
    nullSingletonClass_map_of_optimal hk hσ hf_mono.measurable hf_optE,
    strictMono_gaussianBayesEstimator_of_optimal hk hσ hf_mono.measurable hf_optE,
    hmap.symm ▸ analyticOnNhd_gaussianBayesEstimator Q,
    hmap.symm ▸ analyticOnNhd_eulerLagrangeMap k Q,
    isMinOn_stage1PointwiseCost_of_leftContinuous_optimal hk hσ hf_mono hf_left hf_optE,
    deriv_eulerLagrangeMap_nonneg_of_leftContinuous_optimal hk hσ hf_mono hf_left hf_optE,
    hmap.symm ▸ leftInverse_eulerLagrangeMap_monotoneTransport hk hσ hQE,
    by rw [← reducedECost_eq_bayesEstimator k σ hf_mono.measurable hf_L2, hf_optE],
    hf_optE,
    hf_optR,
    by rw [← reducedCost_eq_bayesEstimator k σ hf_mono.measurable hf_L2, hf_optR]⟩

end Witsenhausen
