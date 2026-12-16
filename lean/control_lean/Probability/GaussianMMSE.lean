/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.Sequences

/-!
# L² Conditional Expectation Orthogonality and Gaussian MMSE

This file develops general probability-theoretic results for minimum mean square error (MMSE)
estimation, written in Mathlib-reusable form:

1. **L² Orthogonality & Bayes Optimality of Conditional Expectation (`MeasureTheory`):**
   - `integral_sub_condExp_mul_eq_zero`: `E[(X - E[X | m]) * Z] = 0` for `X, Z ∈ L²` with `Z`
     a.e. `m`-strongly measurable.
   - `integral_sq_sub_eq_add_condExp`: Pythagorean theorem
     `E[(X - Z)²] = E[(X - E[X | m])²] + E[(E[X | m] - Z)²]`.
   - `lintegral_sq_sub_condExp_le`: extended-real optimality without requiring `Z ∈ L²`.
   - `iInf_lintegral_sq_sub_comp_eq_condExp`: Doob–Dynkin attainment of the infimum over all
     measurable functions of an observation `Y`.
   - `analyticOnNhd_eq_of_volume_ne_zero`: positive-measure Identity Principle for real-analytic
     functions on `ℝ`.
2. **Additive Gaussian Channel, Bayes Estimator & Tweedie's Formula (`ProbabilityTheory`):**
   - `gaussianNoiseDensity μ y = ∫ x, φ(y - x) ∂μ` is the smooth positive Lebesgue density of
     `Y = X + V` for `X ~ μ` and independent `V ~ N(0, 1)`.
   - `gaussianBayesEstimator μ y` is
     `(∫ x, x * φ(y - x) ∂μ) / (∫ x, φ(y - x) ∂μ)`.
   - `gaussianBayesEstimator_eq_tweedie` & `gaussianBayesEstimator_eq_add_deriv_log`:
     Tweedie's formula `E[X | Y = y] = y + (log p_Y)'(y)`.
   - `gaussianBayesEstimator_ae_eq_condExp`:
     `gaussianBayesEstimator μ (X + V) =ᵐ E[X | X + V]`.
   - `gaussianBayesEstimator_gaussianReal`:
     for `X ~ N(m, v)`, `E[X | Y = y] = (v * y + m) / (v + 1)`.
3. **Gaussian MMSE & Properties (`ProbabilityTheory`):**
   - `gaussianEMMSEWithVar`, `gaussianMMSEWithVar`, `gaussianEMMSE`, `gaussianMMSE`.
   - Attainment by `gaussianBayesEstimator`, upper bounds `mmse(μ) ≤ 1` and
     `mmse(μ) ≤ Var(μ)`, pushforward identity, shift invariance, negation invariance,
     scaling identity, and the explicit formula
     `gaussianMMSE (gaussianReal m v) = v / (v + 1)`.
4. **Brown's Identity, Cramér–Rao, and Weak Continuity (`ProbabilityTheory`):**
   - `gaussianMMSE_add_gaussianFisherInfo_eq_one` and
     `gaussianMMSE_eq_one_sub_gaussianFisherInfo`: unconditional (moment-free) Brown's identity
     `mmse(μ) + I(μ * N(0, 1)) = 1`.
   - `inv_one_add_variance_le_gaussianFisherInfo`: Cramér–Rao lower bound.
   - `continuous_gaussianFisherInfo`, `continuous_gaussianMMSE`, `continuous_gaussianEMMSE`:
     weak continuity of Gaussian-smoothed Fisher information and Gaussian MMSE on
     `ProbabilityMeasure ℝ` with no moment assumptions (Wu–Verdú 2012, Theorem 1).
5. **Real-Analyticity, Posterior Variance, Monotonicity, Growth Bounds & Conditional Risk
   (`ProbabilityTheory`):**
   - `analyticOnNhd_integral_mul_gaussianPDFReal`: master complex-extension analyticity theorem
     for Gaussian-kernel convolutions `y ↦ ∫ h(x) φ(y - x) dν(x)`.
   - `analyticOnNhd_gaussianNoiseDensity`, `analyticOnNhd_gaussianBayesEstimator`,
     `contDiff_gaussianBayesEstimator`: real-analyticity and `C^∞` smoothness of `p_Y` and `g*`.
   - `hasDerivAt_gaussianBayesEstimator`, `monotone_gaussianBayesEstimator`,
     `strictMono_gaussianBayesEstimator_of_ne_dirac`: posterior variance identity
     `(g*)'(y) = Var[X | X + V = y] ≥ 0`, monotonicity, and strict monotonicity for non-Dirac
     priors.
   - `abs_gaussianBayesEstimator_le_of_measure_Icc_pos`,
     `exists_linear_bound_gaussianBayesEstimator`,
     `deriv_gaussianBayesEstimator_le_of_measure_Icc_pos`,
     `exists_quadratic_bound_deriv_gaussianBayesEstimator`: unconditional linear growth of `g*`
     and quadratic growth of `(g*)'` for every probability measure `μ`.
   - `gaussianECondRisk`, `gaussianCondRisk`: conditional Gaussian estimation risk
     `ψ_g(u) = E[(u - g(u + V))²]`, exact formula for affine estimators (`gaussianCondRisk_affine`),
     its a.e.-invariance, real-analyticity, quadratic growth bound,
     and explicit derivative formulas, plus `volume_absolutelyContinuous_map_add_gaussianReal` and
     `ae_eq_gaussianBayesEstimator_of_eq_gaussianEMMSE`.
6. **Symmetric Two-Point Gaussian MMSE & Elementary Lower Bound (`ProbabilityTheory`):**
   - `symTwoPointMeasure`: symmetric two-point distribution `(1/2) δ_d + (1/2) δ_{-d}`.
   - `gaussianEMMSE_symTwoPointMeasure_le_avg_gaussianECondRisk`: unconditional two-point risk
     lower bound `emmse(ν_{(u₂-u₁)/2}) ≤ (1/2) (ψ_g(u₁) + ψ_g(u₂))` for every measurable `g`.
   - `gaussianBayesEstimator_symTwoPointMeasure`, `gaussianMMSE_symTwoPointMeasure_eq_integral`:
     exact Bayes estimator `d * tanh (d * y)` and exact MMSE integral
     `d² exp (-d² / 2) E[(cosh (d * V))⁻¹]`.
   - `cosh_le_exp_sq_div_two`, `twoPointMMSELower`,
     `twoPointMMSELower_le_gaussianMMSE_symTwoPointMeasure`: elementary analytic lower bound
     `d² / √(1 + d²) * exp (-d² / 2) ≤ mmse(ν_d)`, together with its exact derivatives,
     unimodality (quasiconcavity on `[0, ∞)`), and tangent-line lower bound on `[2, ∞)`.
7. **Standard Normal Upper Tail, Truncated Moments, Mills Bounds & Kernel Decoupling
   (`ProbabilityTheory`):**
   - `stdNormalTail z = ∫ t in Set.Ioi z, gaussianPDFReal 0 1 t = (gaussianReal 0 1).real (Ioi z)`.
   - Nonnegativity, `≤ 1`, antitonicity, symmetry `stdNormalTail z + stdNormalTail (-z) = 1`,
     `stdNormalTail 0 = 1 / 2`, decay `tendsto_stdNormalTail_atTop`, interval-integral difference
     formula, Mills-ratio bounds (`stdNormalTail_le_mills`, `stdNormalTail_le_mills_c3`,
     `mills_c4_le_stdNormalTail`), scaled Gaussian half-line (`Ioi` and `Iic`) and interval
     truncated moments (`0, 1, 2`, and affine-squared), and bivariate Gaussian exponential-quadratic
     integrability (`integrable_exp_quad_prod_gaussianReal`,
     `integrable_sq_mul_exp_sq_prod_gaussianReal`).
   - Gaussian kernel convexity on `|z| ≥ 1` (`convexOn_Ici_one_gaussianPDFReal_zero_one`,
     `gaussianPDFReal_sub_le_secant`),
     antitone–monotone kernel decoupling
     (`sq_sub_mul_gaussianPDFReal_le_decoupled_right` / `_left`),
     and cancellation-free Gaussian ramp integral upper bounds
     (`integral_Ioc_affine_sq_mul_gaussianPDFReal_le_right` / `_left`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Real

/-! ### Part 1: L² Orthogonality and Bayes Optimality of Conditional Expectation -/

namespace MeasureTheory

section CondExpL2Orthogonality

variable {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} [IsFiniteMeasure μ]

lemma integral_mul_condExp_eq (hm : m ≤ m₀) {X Z : Ω → ℝ}
    (hX : MemLp X 2 μ) (hZ : MemLp Z 2 μ) (hZm : AEStronglyMeasurable[m] Z μ) :
    ∫ ω, X ω * Z ω ∂μ = ∫ ω, (μ[X | m]) ω * Z ω ∂μ := by
  have hXZ : Integrable (X * Z) μ := memLp_one_iff_integrable.mp (hX.mul hZ)
  calc
    ∫ ω, X ω * Z ω ∂μ
      = ∫ ω, (μ[X * Z | m]) ω ∂μ := (integral_condExp hm).symm
    _ = ∫ ω, (μ[X | m]) ω * Z ω ∂μ :=
        integral_congr_ae (condExp_mul_of_aestronglyMeasurable_right hZm hXZ
          (hX.integrable one_le_two))

/-- L² orthogonality of the conditional expectation residual `X - μ[X | m]` against any
`m`-measurable square-integrable random variable `Z`. -/
theorem integral_sub_condExp_mul_eq_zero (hm : m ≤ m₀) {X Z : Ω → ℝ}
    (hX : MemLp X 2 μ) (hZ : MemLp Z 2 μ) (hZm : AEStronglyMeasurable[m] Z μ) :
    ∫ ω, (X ω - (μ[X | m]) ω) * Z ω ∂μ = 0 := by
  have hXZ : Integrable (fun ω ↦ X ω * Z ω) μ := memLp_one_iff_integrable.mp (hX.mul hZ)
  have hEZ : Integrable (fun ω ↦ (μ[X | m]) ω * Z ω) μ :=
    memLp_one_iff_integrable.mp ((hX.condExp one_le_two).mul hZ)
  have hsub : (fun ω ↦ (X ω - (μ[X | m]) ω) * Z ω) =
      fun ω ↦ X ω * Z ω - (μ[X | m]) ω * Z ω := by
    ext ω; ring
  rw [hsub, integral_sub hXZ hEZ, integral_mul_condExp_eq hm hX hZ hZm, sub_self]

/-- Pythagorean decomposition of mean squared error around the conditional expectation. -/
theorem integral_sq_sub_eq_add_condExp (hm : m ≤ m₀) {X Z : Ω → ℝ}
    (hX : MemLp X 2 μ) (hZ : MemLp Z 2 μ) (hZm : AEStronglyMeasurable[m] Z μ) :
    ∫ ω, (X ω - Z ω) ^ 2 ∂μ =
      (∫ ω, (X ω - (μ[X | m]) ω) ^ 2 ∂μ) + ∫ ω, ((μ[X | m]) ω - Z ω) ^ 2 ∂μ := by
  have hE : MemLp (μ[X | m]) 2 μ := hX.condExp one_le_two
  have h1 : Integrable (fun ω ↦ (X ω - (μ[X | m]) ω) ^ 2) μ := (hX.sub hE).integrable_sq
  have h2 : Integrable (fun ω ↦ ((μ[X | m]) ω - Z ω) ^ 2) μ := (hE.sub hZ).integrable_sq
  have hcross : Integrable (fun ω ↦ 2 * ((X ω - (μ[X | m]) ω) * ((μ[X | m]) ω - Z ω))) μ :=
    (memLp_one_iff_integrable.mp ((hX.sub hE).mul (hE.sub hZ))).const_mul 2
  have h12 : Integrable (fun ω ↦ (X ω - (μ[X | m]) ω) ^ 2 +
      2 * ((X ω - (μ[X | m]) ω) * ((μ[X | m]) ω - Z ω))) μ := h1.add hcross
  have hexpand : (fun ω ↦ (X ω - Z ω) ^ 2) = fun ω ↦
      (X ω - (μ[X | m]) ω) ^ 2 +
        2 * ((X ω - (μ[X | m]) ω) * ((μ[X | m]) ω - Z ω)) +
        ((μ[X | m]) ω - Z ω) ^ 2 := by
    ext ω; ring
  have horth : ∫ ω, (X ω - (μ[X | m]) ω) * ((μ[X | m]) ω - Z ω) ∂μ = 0 :=
    integral_sub_condExp_mul_eq_zero hm hX (hE.sub hZ)
      (stronglyMeasurable_condExp.aestronglyMeasurable.sub hZm)
  rw [hexpand, integral_add h12 h2, integral_add h1 hcross, integral_const_mul,
    horth, mul_zero, add_zero]

/-- Conditional expectation minimizes L² error among `m`-measurable `L²` estimators. -/
theorem integral_sq_sub_condExp_le (hm : m ≤ m₀) {X Z : Ω → ℝ}
    (hX : MemLp X 2 μ) (hZ : MemLp Z 2 μ) (hZm : AEStronglyMeasurable[m] Z μ) :
    ∫ ω, (X ω - (μ[X | m]) ω) ^ 2 ∂μ ≤ ∫ ω, (X ω - Z ω) ^ 2 ∂μ := by
  rw [integral_sq_sub_eq_add_condExp hm hX hZ hZm]
  exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Extended-real L² optimality of conditional expectation without requiring `Z ∈ L²`. -/
theorem lintegral_sq_sub_condExp_le (hm : m ≤ m₀) {X Z : Ω → ℝ}
    (hX : MemLp X 2 μ) (hZm : AEStronglyMeasurable[m] Z μ) :
    ∫⁻ ω, ENNReal.ofReal ((X ω - (μ[X | m]) ω) ^ 2) ∂μ ≤
      ∫⁻ ω, ENNReal.ofReal ((X ω - Z ω) ^ 2) ∂μ := by
  by_cases hZ : MemLp Z 2 μ
  · have hE : MemLp (μ[X | m]) 2 μ := hX.condExp one_le_two
    have hXE : Integrable (fun ω ↦ (X ω - (μ[X | m]) ω) ^ 2) μ := (hX.sub hE).integrable_sq
    have hXZ : Integrable (fun ω ↦ (X ω - Z ω) ^ 2) μ := (hX.sub hZ).integrable_sq
    rw [← ofReal_integral_eq_lintegral_ofReal hXE (ae_of_all _ fun _ ↦ sq_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal hXZ (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (integral_sq_sub_condExp_le hm hX hZ hZm)
  · have htop : ∫⁻ ω, ENNReal.ofReal ((X ω - Z ω) ^ 2) ∂μ = ⊤ := by
      by_contra hne
      have hXZ_meas : AEStronglyMeasurable (X - Z) μ :=
        hX.aestronglyMeasurable.sub (hZm.mono hm)
      have hXZ_int : Integrable (fun ω ↦ (X ω - Z ω) ^ 2) μ := by
        refine ⟨hXZ_meas.pow 2, ?_⟩
        rw [hasFiniteIntegral_iff_eNorm]
        have heq : (fun ω ↦ ‖(X ω - Z ω) ^ 2‖ₑ) =
            fun ω ↦ ENNReal.ofReal ((X ω - Z ω) ^ 2) := by
          ext ω
          rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
        rw [heq]
        exact lt_top_iff_ne_top.mpr hne
      have hXZ_L2 : MemLp (X - Z) 2 μ := by
        rw [memLp_two_iff_integrable_sq hXZ_meas]
        exact hXZ_int
      have hZ_L2 : MemLp Z 2 μ := by
        have : Z = X - (X - Z) := by ext ω; simp
        rw [this]
        exact hX.sub hXZ_L2
      exact hZ hZ_L2
    rw [htop]
    exact le_top

section ComapObservation

variable {β : Type*} [mβ : MeasurableSpace β]

/-- L² Bayes optimality for measurable functions of an observation `Y : Ω → β`. -/
theorem integral_sq_sub_condExp_comap_le {Y : Ω → β} (hY : Measurable Y)
    {X : Ω → ℝ} (hX : MemLp X 2 μ) {g : β → ℝ} (hg : Measurable g)
    (hgY : MemLp (g ∘ Y) 2 μ) :
    ∫ ω, (X ω - (μ[X | mβ.comap Y]) ω) ^ 2 ∂μ ≤ ∫ ω, (X ω - g (Y ω)) ^ 2 ∂μ :=
  integral_sq_sub_condExp_le hY.comap_le hX hgY
    (hg.comp (comap_measurable Y)).stronglyMeasurable.aestronglyMeasurable

/-- Extended-real L² Bayes optimality for any measurable `g : β → ℝ`, without requiring
`g ∘ Y ∈ L²`. -/
theorem lintegral_sq_sub_condExp_comap_le {Y : Ω → β} (hY : Measurable Y)
    {X : Ω → ℝ} (hX : MemLp X 2 μ) {g : β → ℝ} (hg : Measurable g) :
    ∫⁻ ω, ENNReal.ofReal ((X ω - (μ[X | mβ.comap Y]) ω) ^ 2) ∂μ ≤
      ∫⁻ ω, ENNReal.ofReal ((X ω - g (Y ω)) ^ 2) ∂μ :=
  lintegral_sq_sub_condExp_le hY.comap_le hX
    (hg.comp (comap_measurable Y)).stronglyMeasurable.aestronglyMeasurable

/-- By Doob–Dynkin factorization and L² orthogonality, the infimum of `E[(X - g(Y))²]` over
measurable `g : β → ℝ` equals `E[(X - E[X | Y])²]`. -/
theorem iInf_lintegral_sq_sub_comp_eq_condExp {Y : Ω → β} (hY : Measurable Y)
    {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    (⨅ (g : β → ℝ) (_ : Measurable g), ∫⁻ ω, ENNReal.ofReal ((X ω - g (Y ω)) ^ 2) ∂μ) =
      ENNReal.ofReal (∫ ω, (X ω - (μ[X | mβ.comap Y]) ω) ^ 2 ∂μ) := by
  have hE : MemLp (μ[X | mβ.comap Y]) 2 μ := hX.condExp one_le_two
  have hsq : Integrable (fun ω ↦ (X ω - (μ[X | mβ.comap Y]) ω) ^ 2) μ :=
    (hX.sub hE).integrable_sq
  rw [ofReal_integral_eq_lintegral_ofReal hsq (ae_of_all _ fun _ ↦ sq_nonneg _)]
  apply le_antisymm
  · obtain ⟨g, hg, hEq⟩ :=
      (stronglyMeasurable_condExp (μ := μ) (m := mβ.comap Y) (f := X)).exists_eq_measurable_comp
    refine iInf₂_le_of_le g hg.measurable ?_
    simp_rw [hEq, Function.comp_apply]
    exact le_rfl
  · exact le_iInf₂ fun g hg ↦ lintegral_sq_sub_condExp_comap_le hY hX hg

end ComapObservation

end CondExpL2Orthogonality

/-- **Identity Principle on Positive-Measure Sets:** two real-analytic functions on `ℝ` that agree
on a set of positive Lebesgue outer measure are identically equal on `ℝ`. -/
theorem analyticOnNhd_eq_of_volume_ne_zero {f g : ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f Set.univ) (hg : AnalyticOnNhd ℝ g Set.univ)
    (hvol : volume {x : ℝ | f x = g x} ≠ 0) :
    ∀ x : ℝ, f x = g x := by
  obtain ⟨x₀, hx₀⟩ := exists_accPt_of_nullSingletonClass (μ := volume) (pos_iff_ne_zero.mpr hvol)
  have hfreq : ∃ᶠ x in 𝓝[≠] x₀, f x = g x := accPt_iff_frequently_nhdsNE.mp hx₀
  exact fun x ↦ hf.eqOn_of_preconnected_of_frequently_eq hg isPreconnected_univ
    (Set.mem_univ x₀) hfreq (Set.mem_univ x)

end MeasureTheory

/-! ### Part 2: Additive Gaussian Channel, Bayes Estimator, and Tweedie's Formula -/

namespace ProbabilityTheory

section GaussianPDFHelpers

lemma gaussianPDFReal_zero_one_eq (u : ℝ) :
    gaussianPDFReal 0 1 u = (√(2 * π))⁻¹ * rexp (-u ^ 2 / 2) := by
  simp [gaussianPDFReal]

@[fun_prop]
lemma continuous_gaussianPDFReal_zero_one : Continuous (gaussianPDFReal 0 1) := by
  have heq : gaussianPDFReal 0 1 = fun t ↦ (√(2 * π))⁻¹ * rexp (-t ^ 2 / 2) := by
    ext t; exact gaussianPDFReal_zero_one_eq t
  rw [heq]
  fun_prop

lemma gaussianPDFReal_zero_one_le (u : ℝ) :
    gaussianPDFReal 0 1 u ≤ (√(2 * π))⁻¹ := by
  rw [gaussianPDFReal_zero_one_eq]
  have hexp : rexp (-u ^ 2 / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [sq_nonneg u]
  calc
    (√(2 * π))⁻¹ * rexp (-u ^ 2 / 2) ≤ (√(2 * π))⁻¹ * 1 :=
      mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (√(2 * π))⁻¹ := mul_one _

lemma hasDerivAt_gaussianPDFReal_zero_one (u : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-u * gaussianPDFReal 0 1 u) u := by
  have heq : gaussianPDFReal 0 1 = fun t ↦ (√(2 * π))⁻¹ * rexp (-t ^ 2 / 2) := by
    ext t; exact gaussianPDFReal_zero_one_eq t
  rw [heq]
  have hinner : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-u) u := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * u) u := by
      simpa using hasDerivAt_pow 2 u
    convert (h1.neg.div_const 2) using 1
    ring
  have h2 := (hinner.exp).const_mul (√(2 * π))⁻¹
  convert h2 using 1
  ring

lemma abs_mul_gaussianPDFReal_zero_one_le (u : ℝ) :
    |u * gaussianPDFReal 0 1 u| ≤ (√(2 * π))⁻¹ := by
  rw [abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 u), gaussianPDFReal_zero_one_eq]
  have habs : |u| ≤ rexp (u ^ 2 / 2) := by
    have h1 : |u| ≤ u ^ 2 / 2 + 1 := by
      have : 0 ≤ (|u| - 1) ^ 2 + 1 := by positivity
      have hsq : |u| ^ 2 = u ^ 2 := sq_abs u
      nlinarith
    exact h1.trans (Real.add_one_le_exp (u ^ 2 / 2))
  have hprod : |u| * rexp (-u ^ 2 / 2) ≤ 1 := by
    calc
      |u| * rexp (-u ^ 2 / 2) ≤ rexp (u ^ 2 / 2) * rexp (-u ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right habs (Real.exp_nonneg _)
      _ = rexp (u ^ 2 / 2 + -u ^ 2 / 2) := (Real.exp_add _ _).symm
      _ = 1 := by simp [show u ^ 2 / 2 + -u ^ 2 / 2 = 0 by ring]
  calc
    |u| * ((√(2 * π))⁻¹ * rexp (-u ^ 2 / 2))
      = (√(2 * π))⁻¹ * (|u| * rexp (-u ^ 2 / 2)) := by ring
    _ ≤ (√(2 * π))⁻¹ * 1 := mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = (√(2 * π))⁻¹ := mul_one _

lemma sq_mul_gaussianPDFReal_zero_one_le (u : ℝ) :
    u ^ 2 * gaussianPDFReal 0 1 u ≤ 2 * (√(2 * π))⁻¹ := by
  rw [gaussianPDFReal_zero_one_eq]
  have h1 : u ^ 2 / 2 ≤ rexp (u ^ 2 / 2) := by
    linarith [Real.add_one_le_exp (u ^ 2 / 2)]
  have hprod : u ^ 2 * rexp (-u ^ 2 / 2) ≤ 2 := by
    have h2 : (u ^ 2 / 2) * rexp (-u ^ 2 / 2) ≤ 1 := by
      calc
        (u ^ 2 / 2) * rexp (-u ^ 2 / 2) ≤ rexp (u ^ 2 / 2) * rexp (-u ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
        _ = rexp (u ^ 2 / 2 + -u ^ 2 / 2) := (Real.exp_add _ _).symm
        _ = 1 := by simp [show u ^ 2 / 2 + -u ^ 2 / 2 = 0 by ring]
    linarith
  calc
    u ^ 2 * ((√(2 * π))⁻¹ * rexp (-u ^ 2 / 2))
      = (√(2 * π))⁻¹ * (u ^ 2 * rexp (-u ^ 2 / 2)) := by ring
    _ ≤ (√(2 * π))⁻¹ * 2 := mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = 2 * (√(2 * π))⁻¹ := by ring

end GaussianPDFHelpers

section GaussianBayesEstimator

/-- Marginal Lebesgue density `p_Y(y) = ∫ φ(y - x) dμ(x)` of `Y = X + V` where `X ~ μ` and
`V ~ N(0, 1)` are independent. -/
noncomputable def gaussianNoiseDensity (μ : Measure ℝ) (y : ℝ) : ℝ :=
  ∫ x, gaussianPDFReal 0 1 (y - x) ∂μ

/-- Numerator `∫ x * φ(y - x) dμ(x)` of the Gaussian posterior mean. -/
noncomputable def gaussianBayesNumer (μ : Measure ℝ) (y : ℝ) : ℝ :=
  ∫ x, x * gaussianPDFReal 0 1 (y - x) ∂μ

/-- Explicit Gaussian Bayes / MMSE estimator `y ↦ E[X | X + V = y]` for `X ~ μ` and independent
standard Gaussian noise `V ~ N(0, 1)`. -/
noncomputable def gaussianBayesEstimator (μ : Measure ℝ) (y : ℝ) : ℝ :=
  gaussianBayesNumer μ y / gaussianNoiseDensity μ y

lemma integrable_gaussianPDFReal_sub (μ : Measure ℝ) [IsFiniteMeasure μ] (y : ℝ) :
    Integrable (fun x ↦ gaussianPDFReal 0 1 (y - x)) μ := by
  refine (integrable_const (√(2 * π))⁻¹).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 _)]
  exact gaussianPDFReal_zero_one_le (y - x)

lemma integrable_mul_gaussianPDFReal_sub (μ : Measure ℝ) [IsFiniteMeasure μ] (y : ℝ) :
    Integrable (fun x ↦ x * gaussianPDFReal 0 1 (y - x)) μ := by
  refine (integrable_const ((1 + |y|) * (√(2 * π))⁻¹)).mono' (by fun_prop)
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  have hsplit : x * gaussianPDFReal 0 1 (y - x) =
      -((y - x) * gaussianPDFReal 0 1 (y - x)) + y * gaussianPDFReal 0 1 (y - x) := by ring
  rw [hsplit]
  calc
    |-((y - x) * gaussianPDFReal 0 1 (y - x)) + y * gaussianPDFReal 0 1 (y - x)|
      ≤ |-((y - x) * gaussianPDFReal 0 1 (y - x))| + |y * gaussianPDFReal 0 1 (y - x)| :=
        abs_add_le _ _
    _ = |(y - x) * gaussianPDFReal 0 1 (y - x)| + |y| * gaussianPDFReal 0 1 (y - x) := by
        rw [abs_neg, abs_mul y, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 _)]
    _ ≤ (√(2 * π))⁻¹ + |y| * (√(2 * π))⁻¹ :=
        add_le_add (abs_mul_gaussianPDFReal_zero_one_le (y - x))
          (mul_le_mul_of_nonneg_left (gaussianPDFReal_zero_one_le (y - x)) (abs_nonneg y))
    _ = (1 + |y|) * (√(2 * π))⁻¹ := by ring

lemma integrable_sq_sub_mul_gaussianPDFReal_sub (μ : Measure ℝ) [IsFiniteMeasure μ] (y : ℝ) :
    Integrable (fun x ↦ (y - x) ^ 2 * gaussianPDFReal 0 1 (y - x)) μ := by
  refine (integrable_const (2 * (√(2 * π))⁻¹)).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (gaussianPDFReal_nonneg 0 1 _))]
  exact sq_mul_gaussianPDFReal_zero_one_le (y - x)

lemma gaussianNoiseDensity_nonneg (μ : Measure ℝ) (y : ℝ) :
    0 ≤ gaussianNoiseDensity μ y :=
  integral_nonneg fun _ ↦ gaussianPDFReal_nonneg 0 1 _

lemma gaussianNoiseDensity_pos (μ : Measure ℝ) [IsProbabilityMeasure μ] (y : ℝ) :
    0 < gaussianNoiseDensity μ y := by
  rw [gaussianNoiseDensity, integral_pos_iff_support_of_nonneg
    (fun x ↦ gaussianPDFReal_nonneg 0 1 (y - x)) (integrable_gaussianPDFReal_sub μ y)]
  have hsupp : Function.support (fun x ↦ gaussianPDFReal 0 1 (y - x)) = Set.univ := by
    ext x
    simp [(gaussianPDFReal_pos 0 1 (y - x) one_ne_zero).ne']
  rw [hsupp, measure_univ]
  exact zero_lt_one

lemma hasDerivAt_gaussianNoiseDensity (μ : Measure ℝ) [IsFiniteMeasure μ] (y : ℝ) :
    HasDerivAt (gaussianNoiseDensity μ) (∫ x, (x - y) * gaussianPDFReal 0 1 (y - x) ∂μ) y := by
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ)
    (F := fun t x ↦ gaussianPDFReal 0 1 (t - x))
    (F' := fun t x ↦ (x - t) * gaussianPDFReal 0 1 (t - x))
    (bound := fun _ ↦ (√(2 * π))⁻¹)
    (s := Set.univ) (x₀ := y)
    Filter.univ_mem
    (Filter.Eventually.of_forall fun t ↦ by fun_prop)
    (integrable_gaussianPDFReal_sub μ y)
    (by fun_prop)
    (ae_of_all _ fun x t _ ↦ by
      rw [Real.norm_eq_abs, show (x - t) * gaussianPDFReal 0 1 (t - x) =
        -((t - x) * gaussianPDFReal 0 1 (t - x)) by ring, abs_neg]
      exact abs_mul_gaussianPDFReal_zero_one_le (t - x))
    (integrable_const _)
    (ae_of_all _ fun x t _ ↦ by
      have h1 := (hasDerivAt_gaussianPDFReal_zero_one (t - x)).comp t
        ((hasDerivAt_id' t).sub_const x)
      have h2 : (fun s : ℝ ↦ gaussianPDFReal 0 1 (s - x)) =
          gaussianPDFReal 0 1 ∘ fun s ↦ s - x := rfl
      rw [h2]
      convert h1 using 1
      ring)
  exact h.2

lemma differentiable_gaussianNoiseDensity (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Differentiable ℝ (gaussianNoiseDensity μ) :=
  fun y ↦ (hasDerivAt_gaussianNoiseDensity μ y).differentiableAt

lemma continuous_gaussianNoiseDensity (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Continuous (gaussianNoiseDensity μ) :=
  (differentiable_gaussianNoiseDensity μ).continuous

@[fun_prop]
lemma measurable_gaussianNoiseDensity (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Measurable (gaussianNoiseDensity μ) :=
  (continuous_gaussianNoiseDensity μ).measurable

@[fun_prop]
lemma measurable_gaussianBayesNumer (μ : Measure ℝ) [SFinite μ] :
    Measurable (gaussianBayesNumer μ) := by
  have hsm : StronglyMeasurable (fun p : ℝ × ℝ ↦ p.2 * gaussianPDFReal 0 1 (p.1 - p.2)) := by
    fun_prop
  exact (StronglyMeasurable.integral_prod_right (ν := μ) (f := fun y x ↦
    x * gaussianPDFReal 0 1 (y - x)) hsm).measurable

@[fun_prop]
lemma measurable_gaussianBayesEstimator (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Measurable (gaussianBayesEstimator μ) :=
  (measurable_gaussianBayesNumer μ).div (measurable_gaussianNoiseDensity μ)

lemma deriv_gaussianNoiseDensity_eq (μ : Measure ℝ) [IsFiniteMeasure μ] (y : ℝ) :
    deriv (gaussianNoiseDensity μ) y = gaussianBayesNumer μ y - y * gaussianNoiseDensity μ y := by
  rw [(hasDerivAt_gaussianNoiseDensity μ y).deriv]
  have hsub : (fun x ↦ (x - y) * gaussianPDFReal 0 1 (y - x)) =
      fun x ↦ x * gaussianPDFReal 0 1 (y - x) - y * gaussianPDFReal 0 1 (y - x) := by
    ext x; ring
  rw [hsub, integral_sub (integrable_mul_gaussianPDFReal_sub μ y)
    ((integrable_gaussianPDFReal_sub μ y).const_mul y), integral_const_mul]
  rfl

@[fun_prop]
lemma measurable_deriv_gaussianNoiseDensity (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Measurable (deriv (gaussianNoiseDensity μ)) := by
  have heq : deriv (gaussianNoiseDensity μ) =
      fun y ↦ gaussianBayesNumer μ y - y * gaussianNoiseDensity μ y :=
    funext (deriv_gaussianNoiseDensity_eq μ)
  rw [heq]
  fun_prop

/-- **Tweedie's formula** (score-function form): for any probability measure `μ` on `ℝ` and
independent standard Gaussian noise `V ~ N(0, 1)`,
`E[X | X + V = y] = y + p_Y'(y) / p_Y(y)`. -/
theorem gaussianBayesEstimator_eq_tweedie (μ : Measure ℝ) [IsProbabilityMeasure μ] (y : ℝ) :
    gaussianBayesEstimator μ y =
      y + deriv (gaussianNoiseDensity μ) y / gaussianNoiseDensity μ y := by
  have hpos : gaussianNoiseDensity μ y ≠ 0 := (gaussianNoiseDensity_pos μ y).ne'
  rw [gaussianBayesEstimator, deriv_gaussianNoiseDensity_eq μ y]
  field_simp
  ring

/-- **Tweedie's formula** (log-density form):
`E[X | X + V = y] = y + d/dy (log p_Y(y))`. -/
theorem gaussianBayesEstimator_eq_add_deriv_log (μ : Measure ℝ) [IsProbabilityMeasure μ] (y : ℝ) :
    gaussianBayesEstimator μ y =
      y + deriv (fun t ↦ Real.log (gaussianNoiseDensity μ t)) y := by
  have hlog : HasDerivAt (fun t ↦ Real.log (gaussianNoiseDensity μ t))
      (deriv (gaussianNoiseDensity μ) y / gaussianNoiseDensity μ y) y := by
    have hd := (hasDerivAt_gaussianNoiseDensity μ y)
    rw [← hd.deriv] at hd
    exact hd.log (gaussianNoiseDensity_pos μ y).ne'
  rw [hlog.deriv, gaussianBayesEstimator_eq_tweedie μ y]

/-- The law of `Y = X + V` for `(X, V) ~ μ ⊗ N(0, 1)` has Lebesgue density
`gaussianNoiseDensity μ`. -/
theorem map_add_prod_gaussianReal_eq_withDensity (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (μ.prod (gaussianReal 0 1)).map (fun p : ℝ × ℝ ↦ p.1 + p.2) =
      volume.withDensity (fun y ↦ ENNReal.ofReal (gaussianNoiseDensity μ y)) := by
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs,
    withDensity_apply _ hs]
  have h1 : (μ.prod (gaussianReal 0 1)) ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' s) =
      ∫⁻ p, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.1 + p.2) ∂(μ.prod (gaussianReal 0 1)) := by
    rw [← setLIntegral_one,
      ← lintegral_indicator ((by fun_prop : Measurable fun p : ℝ × ℝ ↦ p.1 + p.2) hs)]
    refine lintegral_congr fun p ↦ ?_
    by_cases hp : p.1 + p.2 ∈ s <;> simp [hp]
  rw [h1, lintegral_prod _ (by fun_prop)]
  have hinner : ∀ x : ℝ,
      ∫⁻ v, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + v) ∂(gaussianReal 0 1) =
        ∫⁻ y in s, gaussianPDF 0 1 (y - x) := by
    intro x
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) (by fun_prop)]
    simp only [Pi.mul_apply]
    have hshift :
        ∫⁻ v, gaussianPDF 0 1 v * s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + v) =
          ∫⁻ y, gaussianPDF 0 1 (y - x) * s.indicator (fun _ ↦ (1 : ℝ≥0∞)) y := by
      have := lintegral_add_left_eq_self (μ := volume)
        (fun y ↦ gaussianPDF 0 1 (y - x) * s.indicator (fun _ ↦ (1 : ℝ≥0∞)) y) x
      simpa [add_sub_cancel_left] using this
    rw [hshift, ← lintegral_indicator hs]
    congr 1; ext y
    by_cases hy : y ∈ s <;> simp [hy]
  simp_rw [hinner]
  rw [lintegral_lintegral_swap (by fun_prop)]
  refine setLIntegral_congr_fun hs (fun y _ ↦ ?_)
  rw [gaussianNoiseDensity,
    ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPDFReal_sub μ y)
      (ae_of_all _ fun _ ↦ gaussianPDFReal_nonneg 0 1 _)]
  rfl

lemma integrable_gaussianBayesEstimator_comp_add (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) :
    Integrable (fun p : ℝ × ℝ ↦ gaussianBayesEstimator μ (p.1 + p.2))
      (μ.prod (gaussianReal 0 1)) := by
  have hmeas_g : Measurable (gaussianBayesEstimator μ) := measurable_gaussianBayesEstimator μ
  have hmeas_p : Measurable (fun y ↦ ENNReal.ofReal (gaussianNoiseDensity μ y)) := by fun_prop
  rw [show (fun p : ℝ × ℝ ↦ gaussianBayesEstimator μ (p.1 + p.2)) =
      gaussianBayesEstimator μ ∘ (fun p : ℝ × ℝ ↦ p.1 + p.2) from rfl,
    ← integrable_map_measure hmeas_g.aestronglyMeasurable (by fun_prop),
    map_add_prod_gaussianReal_eq_withDensity μ,
    integrable_withDensity_iff hmeas_p (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine ⟨by fun_prop, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hbound : ∀ y : ℝ,
      ‖gaussianBayesEstimator μ y * (ENNReal.ofReal (gaussianNoiseDensity μ y)).toReal‖ₑ ≤
        ∫⁻ x, ENNReal.ofReal (|x| * gaussianPDFReal 0 1 (y - x)) ∂μ := by
    intro y
    rw [ENNReal.toReal_ofReal (gaussianNoiseDensity_nonneg μ y), gaussianBayesEstimator,
      div_mul_cancel₀ _ (gaussianNoiseDensity_pos μ y).ne', Real.eNorm_eq_ofReal_abs,
      gaussianBayesNumer]
    have habs : |∫ x, x * gaussianPDFReal 0 1 (y - x) ∂μ| ≤
        ∫ x, |x| * gaussianPDFReal 0 1 (y - x) ∂μ := by
      refine (abs_integral_le_integral_abs).trans_eq ?_
      congr 1; ext x
      rw [abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 _)]
    have hint : Integrable (fun x ↦ |x| * gaussianPDFReal 0 1 (y - x)) μ := by
      have := (integrable_mul_gaussianPDFReal_sub μ y).abs
      simpa [abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 _)] using this
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun _ ↦ mul_nonneg (abs_nonneg _) (gaussianPDFReal_nonneg 0 1 _))]
    exact ENNReal.ofReal_le_ofReal habs
  refine lt_of_le_of_lt (lintegral_mono hbound) ?_
  rw [lintegral_lintegral_swap (by fun_prop)]
  have hinner : ∀ x : ℝ,
      ∫⁻ y, ENNReal.ofReal (|x| * gaussianPDFReal 0 1 (y - x)) = ENNReal.ofReal |x| := by
    intro x
    simp_rw [ENNReal.ofReal_mul (abs_nonneg x)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hshift : ∫⁻ y, ENNReal.ofReal (gaussianPDFReal 0 1 (y - x)) =
        ∫⁻ v, ENNReal.ofReal (gaussianPDFReal 0 1 v) := by
      have := lintegral_add_left_eq_self (μ := volume)
        (fun y ↦ ENNReal.ofReal (gaussianPDFReal 0 1 (y - x))) x
      simpa [add_sub_cancel_left] using this.symm
    rw [hshift, lintegral_gaussianPDFReal_eq_one 0 one_ne_zero, mul_one]
  simp_rw [hinner]
  have hfin := hμ.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_eNorm] at hfin
  simpa [Real.eNorm_eq_ofReal_abs] using hfin

/-- The explicit Gaussian Bayes estimator `gaussianBayesEstimator μ (X + V)` is a.e. equal to
the conditional expectation `E[X | X + V]`. -/
theorem gaussianBayesEstimator_ae_eq_condExp (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) :
    (fun p : ℝ × ℝ ↦ gaussianBayesEstimator μ (p.1 + p.2)) =ᵐ[μ.prod (gaussianReal 0 1)]
      (μ.prod (gaussianReal 0 1))[Prod.fst |
        MeasurableSpace.comap (fun p : ℝ × ℝ ↦ p.1 + p.2) inferInstance] := by
  set P := μ.prod (gaussianReal 0 1)
  set Y : ℝ × ℝ → ℝ := fun p ↦ p.1 + p.2
  have hY : Measurable Y := by fun_prop
  refine ae_eq_condExp_of_forall_setIntegral_eq hY.comap_le (hμ.comp_fst (gaussianReal 0 1))
    (fun s _ _ ↦ (integrable_gaussianBayesEstimator_comp_add μ hμ).integrableOn) ?_
    ((measurable_gaussianBayesEstimator μ).comp
      (comap_measurable Y)).stronglyMeasurable.aestronglyMeasurable
  intro s hs _
  rcases hs with ⟨t, ht, rfl⟩
  -- Left-hand side via marginal density of Y
  have hLHS : ∫ p in Y ⁻¹' t, gaussianBayesEstimator μ (Y p) ∂P =
      ∫ y in t, gaussianBayesNumer μ y := by
    have hmeas_g : Measurable (gaussianBayesEstimator μ) := measurable_gaussianBayesEstimator μ
    have h1 : ∫ p in Y ⁻¹' t, gaussianBayesEstimator μ (Y p) ∂P =
        ∫ y in t, gaussianBayesEstimator μ y ∂(P.map Y) :=
      (setIntegral_map ht hmeas_g.aestronglyMeasurable hY.aemeasurable).symm
    rw [h1, map_add_prod_gaussianReal_eq_withDensity μ, restrict_withDensity ht,
      integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine setIntegral_congr_fun ht (fun y _ ↦ ?_)
    simp only [ENNReal.toReal_ofReal (gaussianNoiseDensity_nonneg μ y), smul_eq_mul,
      gaussianBayesEstimator]
    rw [mul_div_cancel₀ _ (gaussianNoiseDensity_pos μ y).ne']
  -- Right-hand side via Fubini + shift y = x + v
  have hRHS : ∫ p in Y ⁻¹' t, p.1 ∂P = ∫ y in t, gaussianBayesNumer μ y := by
    rw [← integral_indicator (hY ht)]
    have hint_ind : Integrable ((Y ⁻¹' t).indicator (Prod.fst : ℝ × ℝ → ℝ)) P :=
      (hμ.comp_fst (gaussianReal 0 1)).indicator (hY ht)
    rw [integral_prod _ hint_ind]
    have hinner : ∀ x : ℝ,
        ∫ v, (Y ⁻¹' t).indicator (Prod.fst : ℝ × ℝ → ℝ) (x, v) ∂(gaussianReal 0 1) =
          ∫ y, t.indicator (fun u ↦ x * gaussianPDFReal 0 1 (u - x)) y := by
      intro x
      rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
      have hshift := integral_add_left_eq_self (μ := volume)
        (fun y ↦ t.indicator (fun u ↦ x * gaussianPDFReal 0 1 (u - x)) y) x
      rw [← hshift]
      congr 1; ext v
      by_cases hv : x + v ∈ t <;> simp [Y, hv, smul_eq_mul, mul_comm]
    simp_rw [hinner]
    have hsm_swap : StronglyMeasurable
        (Function.uncurry fun x y ↦ t.indicator (fun u ↦ x * gaussianPDFReal 0 1 (u - x)) y) := by
      have heq : (Function.uncurry fun x y ↦
            t.indicator (fun u ↦ x * gaussianPDFReal 0 1 (u - x)) y) =
          (Set.univ ×ˢ t).indicator (fun p : ℝ × ℝ ↦ p.1 * gaussianPDFReal 0 1 (p.2 - p.1)) := by
        ext ⟨x, y⟩
        by_cases hy : y ∈ t <;> simp [hy]
      rw [heq]
      exact (by fun_prop : StronglyMeasurable
        fun p : ℝ × ℝ ↦ p.1 * gaussianPDFReal 0 1 (p.2 - p.1)).indicator
        (MeasurableSet.univ.prod ht)
    have hswap_int : Integrable
        (Function.uncurry fun x y ↦ t.indicator (fun u ↦ x * gaussianPDFReal 0 1 (u - x)) y)
        (μ.prod volume) := by
      rw [integrable_prod_iff hsm_swap.aestronglyMeasurable]
      refine ⟨ae_of_all _ fun x ↦ ?_, ?_⟩
      · refine ((integrable_gaussianPDFReal 0 1).comp_sub_right x).const_mul x |>.indicator ht
      · have hbound : ∀ x : ℝ,
            ∫ y, ‖t.indicator (fun u ↦ x * gaussianPDFReal 0 1 (u - x)) y‖ ≤ |x| := by
          intro x
          calc
            ∫ y, ‖t.indicator (fun u ↦ x * gaussianPDFReal 0 1 (u - x)) y‖
              ≤ ∫ y, |x| * gaussianPDFReal 0 1 (y - x) := by
                refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
                  (((integrable_gaussianPDFReal 0 1).comp_sub_right x).const_mul |x|)
                  (ae_of_all _ fun y ↦ ?_)
                by_cases hy : y ∈ t
                · simp [hy, Real.norm_eq_abs, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 _)]
                · simp only [Set.indicator_of_notMem hy, norm_zero]
                  exact mul_nonneg (abs_nonneg _) (gaussianPDFReal_nonneg 0 1 _)
            _ = |x| * ∫ y, gaussianPDFReal 0 1 (y - x) := integral_const_mul _ _
            _ = |x| := by
                rw [integral_sub_right_eq_self (gaussianPDFReal 0 1) x,
                  integral_gaussianPDFReal_eq_one 0 one_ne_zero, mul_one]
        refine hμ.norm.mono' (hsm_swap.norm.integral_prod_right').aestronglyMeasurable
          (ae_of_all _ fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        simpa [Real.norm_eq_abs] using hbound x
    rw [integral_integral_swap hswap_int, ← integral_indicator ht]
    congr 1; ext y
    by_cases hy : y ∈ t <;> simp [hy, gaussianBayesNumer]
  rw [hLHS, hRHS]

/-- For an `L²` prior `μ`, the Bayes estimator `gaussianBayesEstimator μ (X + V)` is in `L²`. -/
lemma memLp_gaussianBayesEstimator_comp_add (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) :
    MemLp (fun p : ℝ × ℝ ↦ gaussianBayesEstimator μ (p.1 + p.2)) 2
      (μ.prod (gaussianReal 0 1)) :=
  ((hμ.comp_fst (gaussianReal 0 1)).condExp one_le_two).ae_eq
    (gaussianBayesEstimator_ae_eq_condExp μ (hμ.integrable one_le_two)).symm

/-- For a Gaussian prior `X ~ N(m, v)`, the marginal density of `X + V` is
`gaussianPDFReal m (v + 1)`. -/
lemma gaussianNoiseDensity_gaussianReal (m : ℝ) (v : ℝ≥0) (y : ℝ) :
    gaussianNoiseDensity (gaussianReal m v) y = gaussianPDFReal m (v + 1) y := by
  have hmap : ((gaussianReal m v).prod (gaussianReal 0 1)).map (fun p : ℝ × ℝ ↦ p.1 + p.2) =
      gaussianReal m (v + 1) := by
    have hind : IndepFun (Prod.fst : ℝ × ℝ → ℝ) (Prod.snd : ℝ × ℝ → ℝ)
        ((gaussianReal m v).prod (gaussianReal 0 1)) :=
      indepFun_prod measurable_id measurable_id
    have hX : HasLaw (Prod.fst : ℝ × ℝ → ℝ) (gaussianReal m v)
        ((gaussianReal m v).prod (gaussianReal 0 1)) :=
      ⟨measurable_fst.aemeasurable, by simp [Measure.map_fst_prod]⟩
    have hV : HasLaw (Prod.snd : ℝ × ℝ → ℝ) (gaussianReal 0 1)
        ((gaussianReal m v).prod (gaussianReal 0 1)) :=
      ⟨measurable_snd.aemeasurable, by simp [Measure.map_snd_prod]⟩
    simpa [Pi.add_def] using gaussianReal_add_gaussianReal_of_indepFun hind hX hV
  have hdens :
      volume.withDensity (fun t ↦ ENNReal.ofReal (gaussianNoiseDensity (gaussianReal m v) t)) =
        volume.withDensity (gaussianPDF m (v + 1)) := by
    rw [← map_add_prod_gaussianReal_eq_withDensity, hmap,
      gaussianReal_of_var_ne_zero m (by positivity)]
  have hae : (fun t ↦ ENNReal.ofReal (gaussianNoiseDensity (gaussianReal m v) t)) =ᵐ[volume]
      gaussianPDF m (v + 1) :=
    (withDensity_eq_iff_of_sigmaFinite (by fun_prop) (by fun_prop)).mp hdens
  have hae_real : gaussianNoiseDensity (gaussianReal m v) =ᵐ[volume] gaussianPDFReal m (v + 1) := by
    filter_upwards [hae] with t ht
    have h := congr_arg ENNReal.toReal ht
    simpa [ENNReal.toReal_ofReal (gaussianNoiseDensity_nonneg _ _), toReal_gaussianPDF] using h
  have hcont_rhs : Continuous (gaussianPDFReal m (v + 1)) := by
    unfold gaussianPDFReal
    fun_prop
  have heq := (Continuous.ae_eq_iff_eq volume (continuous_gaussianNoiseDensity _) hcont_rhs).mp
    hae_real
  exact congr_fun heq y

/-- Explicit Bayes estimator for a Gaussian prior `X ~ N(m, v)` under unit-variance Gaussian
noise: `E[X | X + V = y] = (v * y + m) / (v + 1)`. -/
theorem gaussianBayesEstimator_gaussianReal (m : ℝ) (v : ℝ≥0) (y : ℝ) :
    gaussianBayesEstimator (gaussianReal m v) y = ((v : ℝ) * y + m) / ((v : ℝ) + 1) := by
  rw [gaussianBayesEstimator_eq_tweedie (gaussianReal m v) y]
  have hfun : gaussianNoiseDensity (gaussianReal m v) = gaussianPDFReal m (v + 1) :=
    funext (gaussianNoiseDensity_gaussianReal m v)
  rw [hfun]
  have hvpos : (0 : ℝ) < (v : ℝ) + 1 := by positivity
  have hderiv : HasDerivAt (gaussianPDFReal m (v + 1))
      (-((y - m) / ((v : ℝ) + 1)) * gaussianPDFReal m (v + 1) y) y := by
    have heq : gaussianPDFReal m (v + 1) =
        fun t ↦ (√(2 * π * ((v : ℝ) + 1)))⁻¹ * rexp (-(t - m) ^ 2 / (2 * ((v : ℝ) + 1))) := by
      ext t; simp [gaussianPDFReal]
    rw [heq]
    have hinner : HasDerivAt (fun t : ℝ ↦ -(t - m) ^ 2 / (2 * ((v : ℝ) + 1)))
        (-((y - m) / ((v : ℝ) + 1))) y := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (t - m) ^ 2) (2 * (y - m)) y := by
        simpa [Pi.pow_def] using ((hasDerivAt_id y).sub_const m).pow 2
      convert (h1.neg.div_const (2 * ((v : ℝ) + 1))) using 1
      field_simp
    convert (hinner.exp).const_mul (√(2 * π * ((v : ℝ) + 1)))⁻¹ using 1
    ring
  rw [hderiv.deriv]
  have hpdf_pos : gaussianPDFReal m (v + 1) y ≠ 0 :=
    (gaussianPDFReal_pos m (v + 1) y (by positivity)).ne'
  field_simp
  ring

end GaussianBayesEstimator

/-! ### Part 3: Gaussian MMSE and Its Properties -/

section GaussianMMSE

/-- Extended minimum mean square error of estimating `X ~ μ` from `Y = X + V` where
`V ~ N(0, v)` is independent of `X`, valued in `ℝ≥0∞`. -/
noncomputable def gaussianEMMSEWithVar (μ : Measure ℝ) (v : ℝ≥0) : ℝ≥0∞ :=
  ⨅ (g : ℝ → ℝ) (_ : Measurable g),
    ∫⁻ p, ENNReal.ofReal ((p.1 - g (p.1 + p.2)) ^ 2) ∂(μ.prod (gaussianReal 0 v))

/-- Real-valued minimum mean square error of estimating `X ~ μ` from `Y = X + V` where
`V ~ N(0, v)` is independent of `X`. -/
noncomputable def gaussianMMSEWithVar (μ : Measure ℝ) (v : ℝ≥0) : ℝ :=
  (gaussianEMMSEWithVar μ v).toReal

/-- Extended MMSE under standard Gaussian noise `V ~ N(0, 1)`. -/
noncomputable abbrev gaussianEMMSE (μ : Measure ℝ) : ℝ≥0∞ :=
  gaussianEMMSEWithVar μ 1

/-- Real-valued MMSE under standard Gaussian noise `V ~ N(0, 1)`. -/
noncomputable abbrev gaussianMMSE (μ : Measure ℝ) : ℝ :=
  gaussianMMSEWithVar μ 1

lemma gaussianMMSEWithVar_nonneg (μ : Measure ℝ) (v : ℝ≥0) : 0 ≤ gaussianMMSEWithVar μ v :=
  ENNReal.toReal_nonneg

lemma gaussianMMSE_nonneg (μ : Measure ℝ) : 0 ≤ gaussianMMSE μ :=
  ENNReal.toReal_nonneg

lemma gaussianEMMSEWithVar_le (μ : Measure ℝ) (v : ℝ≥0) {g : ℝ → ℝ} (hg : Measurable g) :
    gaussianEMMSEWithVar μ v ≤
      ∫⁻ p, ENNReal.ofReal ((p.1 - g (p.1 + p.2)) ^ 2) ∂(μ.prod (gaussianReal 0 v)) :=
  iInf₂_le g hg

/-- Testing `g = id` yields the universal upper bound `emmse(μ; v) ≤ v` for any probability
measure `μ` (even without finite moments). -/
theorem gaussianEMMSEWithVar_le_var (μ : Measure ℝ) [IsProbabilityMeasure μ] (v : ℝ≥0) :
    gaussianEMMSEWithVar μ v ≤ ENNReal.ofReal (v : ℝ) := by
  refine (gaussianEMMSEWithVar_le μ v measurable_id).trans_eq ?_
  have h1 : (fun p : ℝ × ℝ ↦ ENNReal.ofReal ((p.1 - id (p.1 + p.2)) ^ 2)) =
      fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.2 ^ 2) := by
    ext p; congr 1; simp
  rw [h1, lintegral_prod _ (by fun_prop)]
  have hinner : ∫⁻ w, ENNReal.ofReal (w ^ 2) ∂(gaussianReal 0 v) = ENNReal.ofReal (v : ℝ) := by
    have hsq : Integrable (fun w : ℝ ↦ w ^ 2) (gaussianReal 0 v) :=
      (memLp_id_gaussianReal 2).integrable_sq
    rw [← ofReal_integral_eq_lintegral_ofReal hsq (ae_of_all _ fun _ ↦ sq_nonneg _)]
    have hvar := variance_id_gaussianReal (μ := 0) (v := v)
    rw [variance_eq_integral measurable_id.aemeasurable] at hvar
    simpa [integral_id_gaussianReal] using congr_arg ENNReal.ofReal hvar
  simp [hinner]

lemma gaussianEMMSEWithVar_lt_top (μ : Measure ℝ) [IsProbabilityMeasure μ] (v : ℝ≥0) :
    gaussianEMMSEWithVar μ v < ⊤ :=
  lt_of_le_of_lt (gaussianEMMSEWithVar_le_var μ v) ENNReal.ofReal_lt_top

lemma ofReal_gaussianMMSEWithVar (μ : Measure ℝ) [IsProbabilityMeasure μ] (v : ℝ≥0) :
    ENNReal.ofReal (gaussianMMSEWithVar μ v) = gaussianEMMSEWithVar μ v :=
  ENNReal.ofReal_toReal (gaussianEMMSEWithVar_lt_top μ v).ne

/-- Universal noise-variance upper bound `mmse(μ; v) ≤ v`. -/
theorem gaussianMMSEWithVar_le_var (μ : Measure ℝ) [IsProbabilityMeasure μ] (v : ℝ≥0) :
    gaussianMMSEWithVar μ v ≤ v := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (gaussianEMMSEWithVar_le_var μ v)
  simpa [gaussianMMSEWithVar, ENNReal.toReal_ofReal (NNReal.coe_nonneg v)] using h

/-- Universal upper bound `mmse(μ) ≤ 1` under standard Gaussian noise. -/
theorem gaussianMMSE_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    gaussianMMSE μ ≤ 1 := by
  simpa using gaussianMMSEWithVar_le_var μ 1

@[simp]
lemma gaussianEMMSEWithVar_dirac (c : ℝ) (v : ℝ≥0) :
    gaussianEMMSEWithVar (Measure.dirac c) v = 0 := by
  refine le_antisymm ?_ zero_le
  refine (gaussianEMMSEWithVar_le (Measure.dirac c) v (g := fun _ ↦ c) measurable_const).trans_eq ?_
  rw [lintegral_prod _ (by fun_prop)]
  simp

@[simp]
lemma gaussianMMSEWithVar_dirac (c : ℝ) (v : ℝ≥0) :
    gaussianMMSEWithVar (Measure.dirac c) v = 0 := by
  simp [gaussianMMSEWithVar]

/-- Testing the constant mean estimator gives `mmse(μ; v) ≤ Var(μ)`. -/
theorem gaussianMMSEWithVar_le_variance (μ : Measure ℝ) [IsProbabilityMeasure μ] (v : ℝ≥0)
    (hμ : MemLp id 2 μ) :
    gaussianMMSEWithVar μ v ≤ Var[id; μ] := by
  set m := ∫ x, x ∂μ
  have hle := gaussianEMMSEWithVar_le μ v (g := fun _ ↦ m) measurable_const
  have hconst : ∫⁻ p, ENNReal.ofReal ((p.1 - m) ^ 2) ∂(μ.prod (gaussianReal 0 v)) =
      ENNReal.ofReal Var[id; μ] := by
    rw [lintegral_prod _ (by fun_prop)]
    simp only [lintegral_const, measure_univ, mul_one]
    have hint : Integrable (fun x : ℝ ↦ (x - m) ^ 2) μ :=
      (hμ.sub (memLp_const m)).integrable_sq
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _),
      variance_eq_integral measurable_id.aemeasurable]
    rfl
  rw [hconst] at hle
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  simpa [gaussianMMSEWithVar, ENNReal.toReal_ofReal (variance_nonneg id μ)] using h

/-- `mmse(μ) ≤ Var(μ)` under standard Gaussian noise. -/
theorem gaussianMMSE_le_variance (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) :
    gaussianMMSE μ ≤ Var[id; μ] :=
  gaussianMMSEWithVar_le_variance μ 1 hμ

/-- Extended MMSE equals conditional expectation MSE for `X ~ μ ∈ L²`. -/
theorem gaussianEMMSEWithVar_eq_condExp (μ : Measure ℝ) [IsProbabilityMeasure μ] (v : ℝ≥0)
    (hμ : MemLp id 2 μ) :
    gaussianEMMSEWithVar μ v =
      ENNReal.ofReal (∫ p, (p.1 - (μ.prod (gaussianReal 0 v))[Prod.fst |
        MeasurableSpace.comap (fun q : ℝ × ℝ ↦ q.1 + q.2) inferInstance] p) ^ 2
        ∂(μ.prod (gaussianReal 0 v))) :=
  iInf_lintegral_sq_sub_comp_eq_condExp (by fun_prop) (hμ.comp_fst (gaussianReal 0 v))

/-- Real-valued MMSE equals conditional expectation MSE for `X ~ μ ∈ L²`. -/
theorem gaussianMMSEWithVar_eq_condExp (μ : Measure ℝ) [IsProbabilityMeasure μ] (v : ℝ≥0)
    (hμ : MemLp id 2 μ) :
    gaussianMMSEWithVar μ v =
      ∫ p, (p.1 - (μ.prod (gaussianReal 0 v))[Prod.fst |
        MeasurableSpace.comap (fun q : ℝ × ℝ ↦ q.1 + q.2) inferInstance] p) ^ 2
        ∂(μ.prod (gaussianReal 0 v)) := by
  rw [gaussianMMSEWithVar, gaussianEMMSEWithVar_eq_condExp μ v hμ,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]

/-- Under unit-variance Gaussian noise, the explicit `gaussianBayesEstimator μ` attains
`gaussianEMMSE μ`. -/
theorem gaussianEMMSE_eq_bayesEstimator (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) :
    gaussianEMMSE μ =
      ∫⁻ p, ENNReal.ofReal ((p.1 - gaussianBayesEstimator μ (p.1 + p.2)) ^ 2)
        ∂(μ.prod (gaussianReal 0 1)) := by
  set P := μ.prod (gaussianReal 0 1)
  have h1 : Integrable id μ := hμ.integrable one_le_two
  have hae := gaussianBayesEstimator_ae_eq_condExp μ h1
  have hE : MemLp (P[Prod.fst | MeasurableSpace.comap (fun q : ℝ × ℝ ↦ q.1 + q.2) inferInstance])
      2 P := (hμ.comp_fst (gaussianReal 0 1)).condExp one_le_two
  have hsq : Integrable (fun p : ℝ × ℝ ↦ (p.1 - P[Prod.fst |
      MeasurableSpace.comap (fun q : ℝ × ℝ ↦ q.1 + q.2) inferInstance] p) ^ 2) P :=
    ((hμ.comp_fst (gaussianReal 0 1)).sub hE).integrable_sq
  rw [gaussianEMMSE, gaussianEMMSEWithVar_eq_condExp μ 1 hμ,
    ofReal_integral_eq_lintegral_ofReal hsq (ae_of_all _ fun _ ↦ sq_nonneg _)]
  refine lintegral_congr_ae ?_
  filter_upwards [hae] with p hp
  simp [P, hp]

/-- Under unit-variance Gaussian noise, the explicit `gaussianBayesEstimator μ` attains
`gaussianMMSE μ`. -/
theorem gaussianMMSE_eq_bayesEstimator (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) :
    gaussianMMSE μ =
      ∫ p, (p.1 - gaussianBayesEstimator μ (p.1 + p.2)) ^ 2 ∂(μ.prod (gaussianReal 0 1)) := by
  change (gaussianEMMSE μ).toReal = _
  rw [gaussianEMMSE_eq_bayesEstimator μ hμ,
    ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) (by fun_prop)]

/-- Pushforward characterization: the MMSE of `f(X)` depends only on the law `ν.map f`. -/
theorem gaussianEMMSEWithVar_map {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    {f : Ω → ℝ} (hf : Measurable f) (v : ℝ≥0) :
    gaussianEMMSEWithVar (ν.map f) v =
      ⨅ (g : ℝ → ℝ) (_ : Measurable g),
        ∫⁻ p, ENNReal.ofReal ((f p.1 - g (f p.1 + p.2)) ^ 2) ∂(ν.prod (gaussianReal 0 v)) := by
  unfold gaussianEMMSEWithVar
  congr 1; ext g; congr 1; ext hg
  have hprod : (ν.map f).prod (gaussianReal 0 v) =
      (ν.prod (gaussianReal 0 v)).map (Prod.map f id) := by
    rw [← Measure.map_prod_map ν (gaussianReal 0 v) hf measurable_id, Measure.map_id]
  rw [hprod, lintegral_map (by fun_prop) (by fun_prop)]
  rfl

/-- Shift invariance of extended MMSE: `emmse(X + b; v) = emmse(X; v)`. -/
theorem gaussianEMMSEWithVar_map_add_const (μ : Measure ℝ) (v : ℝ≥0) (b : ℝ) :
    gaussianEMMSEWithVar (μ.map (· + b)) v = gaussianEMMSEWithVar μ v := by
  rw [gaussianEMMSEWithVar_map μ (by fun_prop) v]
  apply le_antisymm
  · refine le_iInf₂ fun g hg ↦ ?_
    refine iInf₂_le_of_le (fun y ↦ g (y - b) + b) (by fun_prop) ?_
    refine le_of_eq (lintegral_congr fun p ↦ ?_)
    congr 2
    dsimp only
    have harg : p.1 + b + p.2 - b = p.1 + p.2 := by ring
    rw [harg]
    ring
  · refine le_iInf₂ fun g hg ↦ ?_
    refine iInf₂_le_of_le (fun y ↦ g (y + b) - b) (by fun_prop) ?_
    refine le_of_eq (lintegral_congr fun p ↦ ?_)
    congr 2
    dsimp only
    have harg : p.1 + p.2 + b = p.1 + b + p.2 := by ring
    rw [harg]
    ring

/-- Shift invariance of Gaussian MMSE: `mmse(X + b) = mmse(X)`. -/
theorem gaussianMMSE_map_add_const (μ : Measure ℝ) (b : ℝ) :
    gaussianMMSE (μ.map (· + b)) = gaussianMMSE μ := by
  simp only [gaussianMMSE, gaussianMMSEWithVar, gaussianEMMSEWithVar_map_add_const]

/-- Negation invariance of extended MMSE: `emmse(-X; v) = emmse(X; v)`. -/
theorem gaussianEMMSEWithVar_map_neg (μ : Measure ℝ) (v : ℝ≥0) :
    gaussianEMMSEWithVar (μ.map (fun x ↦ -x)) v = gaussianEMMSEWithVar μ v := by
  have hprod : (μ.map (fun x ↦ -x)).prod (gaussianReal 0 v) =
      (μ.prod (gaussianReal 0 v)).map (Prod.map (fun x ↦ -x) (fun x ↦ -x)) := by
    rw [← Measure.map_prod_map μ (gaussianReal 0 v) measurable_neg measurable_neg,
      gaussianReal_map_neg, neg_zero]
  have hrew : ∀ g : ℝ → ℝ, Measurable g →
      ∫⁻ p, ENNReal.ofReal ((p.1 - g (p.1 + p.2)) ^ 2)
        ∂((μ.map (fun x ↦ -x)).prod (gaussianReal 0 v)) =
      ∫⁻ p, ENNReal.ofReal ((p.1 - (-g (-(p.1 + p.2)))) ^ 2)
        ∂(μ.prod (gaussianReal 0 v)) := by
    intro g hg
    rw [hprod, lintegral_map (by fun_prop) (by fun_prop)]
    refine lintegral_congr fun p ↦ ?_
    congr 1
    simp only [Prod.map_fst, Prod.map_snd]
    have harg : -p.1 + -p.2 = -(p.1 + p.2) := by ring
    rw [harg]
    ring
  apply le_antisymm
  · refine le_iInf₂ fun g hg ↦ ?_
    refine iInf₂_le_of_le (fun y ↦ -g (-y)) (by fun_prop) ?_
    rw [hrew (fun y ↦ -g (-y)) (by fun_prop)]
    simp
  · refine le_iInf₂ fun g hg ↦ ?_
    rw [hrew g hg]
    exact iInf₂_le (fun y ↦ -g (-y)) (by fun_prop)

/-- Negation invariance of Gaussian MMSE: `mmse(-X) = mmse(X)`. -/
theorem gaussianMMSE_map_neg (μ : Measure ℝ) :
    gaussianMMSE (μ.map (fun x ↦ -x)) = gaussianMMSE μ := by
  simp only [gaussianMMSE, gaussianMMSEWithVar, gaussianEMMSEWithVar_map_neg]

/-- Scaling identity for extended MMSE: for `c ≠ 0`,
`emmse(c * X; c² * v) = c² * emmse(X; v)`. -/
theorem gaussianEMMSEWithVar_map_const_mul (μ : Measure ℝ) (v : ℝ≥0) {c : ℝ} (hc : c ≠ 0) :
    gaussianEMMSEWithVar (μ.map (c * ·)) (.mk (c ^ 2) (sq_nonneg c) * v) =
      ENNReal.ofReal (c ^ 2) * gaussianEMMSEWithVar μ v := by
  have hprod : (μ.map (c * ·)).prod (gaussianReal 0 (.mk (c ^ 2) (sq_nonneg c) * v)) =
      (μ.prod (gaussianReal 0 v)).map (Prod.map (c * ·) (c * ·)) := by
    rw [← Measure.map_prod_map μ (gaussianReal 0 v) (by fun_prop) (by fun_prop),
      gaussianReal_map_const_mul c, mul_zero]
  have hrew : ∀ g : ℝ → ℝ, Measurable g →
      ∫⁻ p, ENNReal.ofReal ((p.1 - g (p.1 + p.2)) ^ 2)
        ∂((μ.map (c * ·)).prod (gaussianReal 0 (.mk (c ^ 2) (sq_nonneg c) * v))) =
      ENNReal.ofReal (c ^ 2) *
        ∫⁻ p, ENNReal.ofReal ((p.1 - c⁻¹ * g (c * (p.1 + p.2))) ^ 2)
          ∂(μ.prod (gaussianReal 0 v)) := by
    intro g hg
    rw [hprod, lintegral_map (by fun_prop) (by fun_prop),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun p ↦ ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg c)]
    congr 1
    simp only [Prod.map_fst, Prod.map_snd]
    have harg : c * p.1 + c * p.2 = c * (p.1 + p.2) := by ring
    rw [harg]
    field_simp
  have hne0 : ENNReal.ofReal (c ^ 2) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero hc)).ne'
  unfold gaussianEMMSEWithVar
  rw [ENNReal.mul_iInf_of_ne hne0 ENNReal.ofReal_ne_top]
  simp_rw [ENNReal.mul_iInf_of_ne hne0 ENNReal.ofReal_ne_top]
  apply le_antisymm
  · refine le_iInf₂ fun g hg ↦ ?_
    refine iInf₂_le_of_le (fun y ↦ c * g (c⁻¹ * y)) (by fun_prop) ?_
    rw [hrew (fun y ↦ c * g (c⁻¹ * y)) (by fun_prop)]
    refine le_of_eq (congr_arg _ (lintegral_congr fun p ↦ ?_))
    congr 2
    rw [inv_mul_cancel_left₀ hc, inv_mul_cancel_left₀ hc]
  · refine le_iInf₂ fun g hg ↦ ?_
    rw [hrew g hg]
    exact iInf₂_le (fun y ↦ c⁻¹ * g (c * y)) (by fun_prop)

/-- Scaling identity for Gaussian MMSE: for `c ≠ 0`,
`mmse(c * X; c² * v) = c² * mmse(X; v)`. -/
theorem gaussianMMSEWithVar_map_const_mul (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (v : ℝ≥0) {c : ℝ} (hc : c ≠ 0) :
    gaussianMMSEWithVar (μ.map (c * ·)) (.mk (c ^ 2) (sq_nonneg c) * v) =
      c ^ 2 * gaussianMMSEWithVar μ v := by
  rw [gaussianMMSEWithVar, gaussianEMMSEWithVar_map_const_mul μ v hc,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg c), gaussianMMSEWithVar]

/-- Explicit Gaussian MMSE formula: for `X ~ N(m, v)` and independent `V ~ N(0, 1)`,
`mmse(N(m, v)) = v / (v + 1)`. -/
theorem gaussianMMSE_gaussianReal (m : ℝ) (v : ℝ≥0) :
    gaussianMMSE (gaussianReal m v) = (v : ℝ) / ((v : ℝ) + 1) := by
  -- Reduce to m = 0 via shift invariance
  have hshift : gaussianMMSE (gaussianReal m v) = gaussianMMSE (gaussianReal 0 v) := by
    have hmap : (gaussianReal 0 v).map (· + m) = gaussianReal m v := by
      simp [gaussianReal_map_add_const]
    rw [← hmap, gaussianMMSE_map_add_const]
  rw [hshift, gaussianMMSE_eq_bayesEstimator (gaussianReal 0 v) (memLp_id_gaussianReal 2)]
  have hsimp : ∀ p : ℝ × ℝ,
      (p.1 - gaussianBayesEstimator (gaussianReal 0 v) (p.1 + p.2)) ^ 2 =
        (1 / ((v : ℝ) + 1)) ^ 2 * p.1 ^ 2 -
          2 * ((v : ℝ) / ((v : ℝ) + 1) ^ 2) * (p.1 * p.2) +
          ((v : ℝ) / ((v : ℝ) + 1)) ^ 2 * p.2 ^ 2 := by
    intro p
    rw [gaussianBayesEstimator_gaussianReal 0 v (p.1 + p.2)]
    have hv : (v : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  simp_rw [hsimp]
  set P := (gaussianReal 0 v).prod (gaussianReal 0 1)
  have hX2 : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 P :=
    (memLp_id_gaussianReal 2).comp_fst (gaussianReal 0 1)
  have hV2 : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 P :=
    (memLp_id_gaussianReal 2).comp_snd (gaussianReal 0 v)
  have hint1 : Integrable (fun p : ℝ × ℝ ↦ (1 / ((v : ℝ) + 1)) ^ 2 * p.1 ^ 2) P :=
    hX2.integrable_sq.const_mul _
  have hint2 : Integrable (fun p : ℝ × ℝ ↦ 2 * ((v : ℝ) / ((v : ℝ) + 1) ^ 2) * (p.1 * p.2)) P :=
    (memLp_one_iff_integrable.mp (hX2.mul hV2)).const_mul _
  have hint3 : Integrable (fun p : ℝ × ℝ ↦ ((v : ℝ) / ((v : ℝ) + 1)) ^ 2 * p.2 ^ 2) P :=
    hV2.integrable_sq.const_mul _
  have hint12 : Integrable (fun p : ℝ × ℝ ↦
      (1 / ((v : ℝ) + 1)) ^ 2 * p.1 ^ 2 -
        2 * ((v : ℝ) / ((v : ℝ) + 1) ^ 2) * (p.1 * p.2)) P := hint1.sub hint2
  rw [integral_add hint12 hint3, integral_sub hint1 hint2,
    integral_const_mul, integral_const_mul, integral_const_mul]
  have hEX2 : ∫ p : ℝ × ℝ, p.1 ^ 2 ∂P = (v : ℝ) := by
    rw [integral_prod _ hX2.integrable_sq]
    simp only [integral_const, probReal_univ, one_smul]
    have hvar := variance_id_gaussianReal (μ := 0) (v := v)
    rw [variance_eq_integral measurable_id.aemeasurable] at hvar
    simpa [integral_id_gaussianReal] using hvar
  have hEV2 : ∫ p : ℝ × ℝ, p.2 ^ 2 ∂P = 1 := by
    rw [integral_prod _ hV2.integrable_sq]
    simp only [integral_const, probReal_univ, one_smul]
    have hvar := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id.aemeasurable] at hvar
    simpa [integral_id_gaussianReal] using hvar
  have hEXV : ∫ p : ℝ × ℝ, p.1 * p.2 ∂P = 0 := by
    have h := integral_prod_mul (μ := gaussianReal 0 v) (ν := gaussianReal 0 1)
      (f := fun x : ℝ ↦ x) (g := fun y : ℝ ↦ y)
    simpa [P, integral_id_gaussianReal] using h
  rw [hEX2, hEV2, hEXV]
  have hv : (v : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- Explicit Gaussian MMSE for a scaled zero-mean Gaussian `N(0, a² σ²)`. -/
theorem gaussianMMSE_gaussianReal_scaled (a σ : ℝ) :
    gaussianMMSE (gaussianReal 0 (.mk (a ^ 2 * σ ^ 2) (by positivity))) =
      a ^ 2 * σ ^ 2 / (a ^ 2 * σ ^ 2 + 1) := by
  rw [gaussianMMSE_gaussianReal]
  rfl

/-! ### Gaussian Worst-Case MMSE, Brown's Identity, and Cramér–Rao Inequality -/

/-- **Gaussian worst-case MMSE (LMMSE upper bound):** among all `L²` distributions with a given
variance, the Gaussian distribution maximizes MMSE:
`mmse(μ) ≤ Var(μ) / (Var(μ) + 1)`. -/
theorem gaussianMMSE_le_variance_div_one_add (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) :
    gaussianMMSE μ ≤ Var[id; μ] / (Var[id; μ] + 1) := by
  set m := ∫ x, x ∂μ
  set v := Var[id; μ]
  have hv0 : 0 ≤ v := variance_nonneg id μ
  have hv1 : 0 < v + 1 := by linarith
  set g : ℝ → ℝ := fun y ↦ (v / (v + 1)) * (y - m) + m
  have hg_meas : Measurable g := by fun_prop
  set P := μ.prod (gaussianReal 0 1)
  have hX : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 P := hμ.comp_fst (gaussianReal 0 1)
  have hV : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 P :=
    (memLp_id_gaussianReal 2).comp_snd μ
  have hXm : MemLp (fun p : ℝ × ℝ ↦ p.1 - m) 2 P := hX.sub (memLp_const m)
  have hsimp : ∀ p : ℝ × ℝ,
      (p.1 - g (p.1 + p.2)) ^ 2 =
        (1 / (v + 1)) ^ 2 * (p.1 - m) ^ 2 -
          2 * (v / (v + 1) ^ 2) * ((p.1 - m) * p.2) +
          (v / (v + 1)) ^ 2 * p.2 ^ 2 := by
    intro p
    dsimp only [g]
    have hv1' : v + 1 ≠ 0 := hv1.ne'
    field_simp
    ring
  have hint1 : Integrable (fun p : ℝ × ℝ ↦ (1 / (v + 1)) ^ 2 * (p.1 - m) ^ 2) P :=
    hXm.integrable_sq.const_mul _
  have hint2 : Integrable (fun p : ℝ × ℝ ↦ 2 * (v / (v + 1) ^ 2) * ((p.1 - m) * p.2)) P :=
    (memLp_one_iff_integrable.mp (hXm.mul hV)).const_mul _
  have hint3 : Integrable (fun p : ℝ × ℝ ↦ (v / (v + 1)) ^ 2 * p.2 ^ 2) P :=
    hV.integrable_sq.const_mul _
  have hint12 : Integrable (fun p : ℝ × ℝ ↦
      (1 / (v + 1)) ^ 2 * (p.1 - m) ^ 2 -
        2 * (v / (v + 1) ^ 2) * ((p.1 - m) * p.2)) P := hint1.sub hint2
  have hint_sum : Integrable (fun p : ℝ × ℝ ↦
      (1 / (v + 1)) ^ 2 * (p.1 - m) ^ 2 -
        2 * (v / (v + 1) ^ 2) * ((p.1 - m) * p.2) +
        (v / (v + 1)) ^ 2 * p.2 ^ 2) P := hint12.add hint3
  have hint_all : Integrable (fun p : ℝ × ℝ ↦ (p.1 - g (p.1 + p.2)) ^ 2) P := by
    simpa only [hsimp] using hint_sum
  have heval : ∫ p, (p.1 - g (p.1 + p.2)) ^ 2 ∂P = v / (v + 1) := by
    simp_rw [hsimp]
    rw [integral_add hint12 hint3, integral_sub hint1 hint2,
      integral_const_mul, integral_const_mul, integral_const_mul]
    have hE1 : ∫ p : ℝ × ℝ, (p.1 - m) ^ 2 ∂P = v := by
      rw [show P = μ.prod (gaussianReal 0 1) from rfl, integral_prod _ hXm.integrable_sq]
      simp only [integral_const, probReal_univ, one_smul]
      dsimp only [v, m]
      rw [variance_eq_integral measurable_id.aemeasurable]
      rfl
    have hE2 : ∫ p : ℝ × ℝ, p.2 ^ 2 ∂P = 1 := by
      rw [show P = μ.prod (gaussianReal 0 1) from rfl, integral_prod _ hV.integrable_sq]
      simp only [integral_const, probReal_univ, one_smul]
      have hvar := variance_id_gaussianReal (μ := 0) (v := 1)
      rw [variance_eq_integral measurable_id.aemeasurable] at hvar
      simpa [integral_id_gaussianReal] using hvar
    have hE12 : ∫ p : ℝ × ℝ, (p.1 - m) * p.2 ∂P = 0 := by
      have h := integral_prod_mul (μ := μ) (ν := gaussianReal 0 1)
        (f := fun x : ℝ ↦ x - m) (g := fun y : ℝ ↦ y)
      simpa [P, integral_id_gaussianReal] using h
    rw [hE1, hE2, hE12]
    have hv1' : v + 1 ≠ 0 := hv1.ne'
    field_simp
    ring
  have hle := gaussianEMMSEWithVar_le μ 1 hg_meas
  rw [← ofReal_integral_eq_lintegral_ofReal hint_all (ae_of_all _ fun _ ↦ sq_nonneg _),
    heval] at hle
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  have hv_nonneg : 0 ≤ v / (v + 1) := by positivity
  simpa [gaussianMMSE, gaussianMMSEWithVar, ENNReal.toReal_ofReal hv_nonneg] using hreal

/-- Score function `s(y) = p_Y'(y) / p_Y(y)` of the Gaussian-smoothed density `p_Y` of
`Y = X + V` (`X ~ μ`, `V ~ N(0, 1)`). -/
noncomputable def gaussianScore (μ : Measure ℝ) (y : ℝ) : ℝ :=
  deriv (gaussianNoiseDensity μ) y / gaussianNoiseDensity μ y

/-- Fisher information `I(μ * N(0, 1)) = E[s(Y)²]` of the Gaussian-smoothed distribution
`Y = X + V` (`X ~ μ`, `V ~ N(0, 1)`). -/
noncomputable def gaussianFisherInfo (μ : Measure ℝ) : ℝ :=
  ∫ p, (gaussianScore μ (p.1 + p.2)) ^ 2 ∂(μ.prod (gaussianReal 0 1))

lemma gaussianFisherInfo_nonneg (μ : Measure ℝ) : 0 ≤ gaussianFisherInfo μ :=
  integral_nonneg fun _ ↦ sq_nonneg _

@[fun_prop]
lemma measurable_gaussianScore (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Measurable (gaussianScore μ) :=
  (measurable_deriv_gaussianNoiseDensity μ).div (measurable_gaussianNoiseDensity μ)

private lemma sq_gaussianScore_mul_density_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (y : ℝ) :
    (gaussianScore μ y) ^ 2 * gaussianNoiseDensity μ y ≤
      ∫ x, (y - x) ^ 2 * gaussianPDFReal 0 1 (y - x) ∂μ := by
  set s := gaussianScore μ y
  set p := gaussianNoiseDensity μ y
  have hp_pos : 0 < p := gaussianNoiseDensity_pos μ y
  have hderiv : ∫ x, (x - y) * gaussianPDFReal 0 1 (y - x) ∂μ = s * p := by
    rw [← (hasDerivAt_gaussianNoiseDensity μ y).deriv]
    dsimp only [s, p, gaussianScore]
    exact (div_mul_cancel₀ _ hp_pos.ne').symm
  have h1 : Integrable (fun x ↦ (y - x) ^ 2 * gaussianPDFReal 0 1 (y - x)) μ :=
    integrable_sq_sub_mul_gaussianPDFReal_sub μ y
  have h2 : Integrable (fun x ↦ (2 * s) * ((x - y) * gaussianPDFReal 0 1 (y - x))) μ := by
    have hint_sub : Integrable (fun x ↦ (x - y) * gaussianPDFReal 0 1 (y - x)) μ := by
      have heq : (fun x ↦ (x - y) * gaussianPDFReal 0 1 (y - x)) =
          fun x ↦ x * gaussianPDFReal 0 1 (y - x) - y * gaussianPDFReal 0 1 (y - x) := by
        ext x; ring
      rw [heq]
      exact (integrable_mul_gaussianPDFReal_sub μ y).sub
        ((integrable_gaussianPDFReal_sub μ y).const_mul y)
    exact hint_sub.const_mul (2 * s)
  have h3 : Integrable (fun x ↦ s ^ 2 * gaussianPDFReal 0 1 (y - x)) μ :=
    (integrable_gaussianPDFReal_sub μ y).const_mul (s ^ 2)
  have h12 : Integrable (fun x ↦ (y - x) ^ 2 * gaussianPDFReal 0 1 (y - x) -
      (2 * s) * ((x - y) * gaussianPDFReal 0 1 (y - x))) μ := h1.sub h2
  have hexp : (fun x ↦ ((x - y) - s) ^ 2 * gaussianPDFReal 0 1 (y - x)) =
      fun x ↦ (y - x) ^ 2 * gaussianPDFReal 0 1 (y - x) -
        (2 * s) * ((x - y) * gaussianPDFReal 0 1 (y - x)) +
        s ^ 2 * gaussianPDFReal 0 1 (y - x) := by
    ext x; ring
  have hnn : 0 ≤ ∫ x, ((x - y) - s) ^ 2 * gaussianPDFReal 0 1 (y - x) ∂μ :=
    integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (gaussianPDFReal_nonneg 0 1 _)
  rw [hexp, integral_add h12 h3, integral_sub h1 h2, integral_const_mul, integral_const_mul,
    hderiv] at hnn
  change 0 ≤ (∫ x, (y - x) ^ 2 * gaussianPDFReal 0 1 (y - x) ∂μ) - 2 * s * (s * p) +
    s ^ 2 * p at hnn
  linarith

private lemma lintegral_sq_sub_mul_gaussianPDFReal_eq_one (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∫⁻ y, ENNReal.ofReal (∫ x, (y - x) ^ 2 * gaussianPDFReal 0 1 (y - x) ∂μ) = 1 := by
  have hrew : ∀ y : ℝ,
      ENNReal.ofReal (∫ x, (y - x) ^ 2 * gaussianPDFReal 0 1 (y - x) ∂μ) =
        ∫⁻ x, ENNReal.ofReal ((y - x) ^ 2 * gaussianPDFReal 0 1 (y - x)) ∂μ := fun y ↦
    ofReal_integral_eq_lintegral_ofReal (integrable_sq_sub_mul_gaussianPDFReal_sub μ y)
      (ae_of_all _ fun _ ↦ mul_nonneg (sq_nonneg _) (gaussianPDFReal_nonneg 0 1 _))
  simp_rw [hrew]
  rw [lintegral_lintegral_swap (by fun_prop)]
  have hinner : ∀ x : ℝ,
      ∫⁻ y, ENNReal.ofReal ((y - x) ^ 2 * gaussianPDFReal 0 1 (y - x)) = 1 := by
    intro x
    have hshift :
        ∫⁻ y, ENNReal.ofReal ((y - x) ^ 2 * gaussianPDFReal 0 1 (y - x)) =
        ∫⁻ v, ENNReal.ofReal (v ^ 2 * gaussianPDFReal 0 1 v) :=
      lintegral_sub_right_eq_self (μ := volume)
        (fun v ↦ ENNReal.ofReal (v ^ 2 * gaussianPDFReal 0 1 v)) x
    rw [hshift]
    have hgauss :
        ∫⁻ v, ENNReal.ofReal (v ^ 2 * gaussianPDFReal 0 1 v) =
        ∫⁻ v, ENNReal.ofReal (v ^ 2) ∂(gaussianReal 0 1) := by
      rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
        lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) (by fun_prop)]
      refine lintegral_congr fun v ↦ ?_
      simp only [Pi.mul_apply, gaussianPDF]
      rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 v), mul_comm]
    rw [hgauss]
    have hsq : Integrable (fun v : ℝ ↦ v ^ 2) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal 2).integrable_sq
    rw [← ofReal_integral_eq_lintegral_ofReal hsq (ae_of_all _ fun _ ↦ sq_nonneg _)]
    have hvar := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id.aemeasurable] at hvar
    simpa [integral_id_gaussianReal] using congr_arg ENNReal.ofReal hvar
  simp_rw [hinner]
  simp

lemma lintegral_sq_gaussianScore_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∫⁻ p, ENNReal.ofReal ((gaussianScore μ (p.1 + p.2)) ^ 2)
      ∂(μ.prod (gaussianReal 0 1)) ≤ 1 := by
  have hpush :
      ∫⁻ p, ENNReal.ofReal ((gaussianScore μ (p.1 + p.2)) ^ 2)
        ∂(μ.prod (gaussianReal 0 1)) =
      ∫⁻ y, ENNReal.ofReal ((gaussianScore μ y) ^ 2 * gaussianNoiseDensity μ y) := by
    have h1 :
        ∫⁻ p, ENNReal.ofReal ((gaussianScore μ (p.1 + p.2)) ^ 2)
          ∂(μ.prod (gaussianReal 0 1)) =
        ∫⁻ y, ENNReal.ofReal ((gaussianScore μ y) ^ 2)
          ∂((μ.prod (gaussianReal 0 1)).map (fun p : ℝ × ℝ ↦ p.1 + p.2)) :=
      (lintegral_map (f := fun y ↦ ENNReal.ofReal ((gaussianScore μ y) ^ 2))
        (by fun_prop) (by fun_prop)).symm
    rw [h1, map_add_prod_gaussianReal_eq_withDensity μ,
      lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
    refine lintegral_congr fun y ↦ ?_
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (gaussianNoiseDensity_nonneg μ y), mul_comm]
  rw [hpush, ← lintegral_sq_sub_mul_gaussianPDFReal_eq_one μ]
  exact lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal (sq_gaussianScore_mul_density_le μ y)

/-- For every probability measure `μ` on `ℝ` (with no moment assumptions), the squared Gaussian
score `(s(X + V))²` is integrable with respect to `μ ⊗ N(0, 1)`. -/
theorem integrable_sq_gaussianScore (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Integrable (fun p : ℝ × ℝ ↦ (gaussianScore μ (p.1 + p.2)) ^ 2)
      (μ.prod (gaussianReal 0 1)) := by
  refine ⟨(by fun_prop : Measurable fun p : ℝ × ℝ ↦
    (gaussianScore μ (p.1 + p.2)) ^ 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have heq : (fun p : ℝ × ℝ ↦ ‖(gaussianScore μ (p.1 + p.2)) ^ 2‖ₑ) =
      fun p ↦ ENNReal.ofReal ((gaussianScore μ (p.1 + p.2)) ^ 2) := by
    ext p; rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
  rw [heq]
  exact lt_of_le_of_lt (lintegral_sq_gaussianScore_le_one μ) ENNReal.one_lt_top

/-- Universal Fisher-information upper bound: `I(μ * N(0, 1)) ≤ 1` for every probability measure
`μ` on `ℝ` (with no moment assumptions). -/
theorem gaussianFisherInfo_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    gaussianFisherInfo μ ≤ 1 := by
  rw [gaussianFisherInfo,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
      (integrable_sq_gaussianScore μ).aestronglyMeasurable]
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (lintegral_sq_gaussianScore_le_one μ)

lemma gaussianFisherInfo_eq_integral (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    gaussianFisherInfo μ =
      ∫ y, (deriv (gaussianNoiseDensity μ) y) ^ 2 / gaussianNoiseDensity μ y := by
  rw [gaussianFisherInfo]
  have h1 : ∫ p, (gaussianScore μ (p.1 + p.2)) ^ 2 ∂(μ.prod (gaussianReal 0 1)) =
      ∫ y, (gaussianScore μ y) ^ 2 ∂((μ.prod (gaussianReal 0 1)).map (fun p : ℝ × ℝ ↦ p.1 + p.2)) :=
    (integral_map (f := fun y ↦ (gaussianScore μ y) ^ 2) (by fun_prop) (by fun_prop)).symm
  rw [h1, map_add_prod_gaussianReal_eq_withDensity μ,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (gaussianNoiseDensity_nonneg μ y), smul_eq_mul, gaussianScore]
  have hpos : gaussianNoiseDensity μ y ≠ 0 := (gaussianNoiseDensity_pos μ y).ne'
  field_simp

/-- **Unconditional score conditional-expectation identity** (no moment assumptions): for every
Borel probability measure `μ` on `ℝ`, the Gaussian score `s(X + V)` is a.e. equal to
`E[-V | X + V]`. -/
lemma gaussianScore_ae_eq_condExp_neg_snd (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (fun p : ℝ × ℝ ↦ gaussianScore μ (p.1 + p.2)) =ᵐ[μ.prod (gaussianReal 0 1)]
      (μ.prod (gaussianReal 0 1))[fun p ↦ -p.2 |
        MeasurableSpace.comap (fun p : ℝ × ℝ ↦ p.1 + p.2) inferInstance] := by
  set P := μ.prod (gaussianReal 0 1)
  set Y : ℝ × ℝ → ℝ := fun p ↦ p.1 + p.2
  have hY : Measurable Y := by fun_prop
  have hV_int : Integrable (fun p : ℝ × ℝ ↦ -p.2) P :=
    (((memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_snd μ).neg).integrable one_le_two
  have hscore_L2 : MemLp (fun p : ℝ × ℝ ↦ gaussianScore μ (Y p)) 2 P :=
    (memLp_two_iff_integrable_sq ((measurable_gaussianScore μ).comp hY).aestronglyMeasurable).mpr
      (integrable_sq_gaussianScore μ)
  have hscore_int : Integrable (fun p : ℝ × ℝ ↦ gaussianScore μ (Y p)) P :=
    hscore_L2.integrable one_le_two
  refine ae_eq_condExp_of_forall_setIntegral_eq hY.comap_le hV_int
    (fun s _ _ ↦ hscore_int.integrableOn) ?_
    ((measurable_gaussianScore μ).comp (comap_measurable Y)).stronglyMeasurable.aestronglyMeasurable
  intro s hs _
  rcases hs with ⟨t, ht, rfl⟩
  have hLHS : ∫ p in Y ⁻¹' t, gaussianScore μ (Y p) ∂P =
      ∫ y in t, deriv (gaussianNoiseDensity μ) y := by
    have h1 : ∫ p in Y ⁻¹' t, gaussianScore μ (Y p) ∂P =
        ∫ y in t, gaussianScore μ y ∂(P.map Y) :=
      (setIntegral_map ht (measurable_gaussianScore μ).aestronglyMeasurable hY.aemeasurable).symm
    rw [h1, map_add_prod_gaussianReal_eq_withDensity μ, restrict_withDensity ht,
      integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine setIntegral_congr_fun ht fun y _ ↦ ?_
    simp only [ENNReal.toReal_ofReal (gaussianNoiseDensity_nonneg μ y), smul_eq_mul, gaussianScore]
    exact mul_div_cancel₀ _ (gaussianNoiseDensity_pos μ y).ne'
  have hRHS : ∫ p in Y ⁻¹' t, (-p.2) ∂P = ∫ y in t, deriv (gaussianNoiseDensity μ) y := by
    rw [← integral_indicator (hY ht)]
    have hint_ind : Integrable ((Y ⁻¹' t).indicator (fun p : ℝ × ℝ ↦ -p.2)) P :=
      hV_int.indicator (hY ht)
    rw [integral_prod _ hint_ind]
    have hinner : ∀ x : ℝ,
        ∫ v, (Y ⁻¹' t).indicator (fun p : ℝ × ℝ ↦ -p.2) (x, v) ∂(gaussianReal 0 1) =
          ∫ y, t.indicator (fun u ↦ (x - u) * gaussianPDFReal 0 1 (u - x)) y := by
      intro x
      rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
      have hshift := integral_add_left_eq_self (μ := volume)
        (fun y ↦ t.indicator (fun u ↦ (x - u) * gaussianPDFReal 0 1 (u - x)) y) x
      rw [← hshift]
      congr 1; ext v
      by_cases hv : x + v ∈ t
      · simp only [Y, Set.mem_preimage, hv, Set.indicator_of_mem, smul_eq_mul]
        have h1 : x - (x + v) = -v := by ring
        have h2 : x + v - x = v := by ring
        rw [h1, h2, mul_comm]
      · simp [Y, hv]
    simp_rw [hinner]
    have hv_int_vol : Integrable (fun v : ℝ ↦ v * gaussianPDFReal 0 1 v) volume := by
      have h1 : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) :=
        (memLp_id_gaussianReal 2).integrable one_le_two
      rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
        integrable_withDensity_iff (measurable_gaussianPDF 0 1)
          (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at h1
      simpa [id, toReal_gaussianPDF] using h1
    have hsm_swap : StronglyMeasurable
        (Function.uncurry fun x y ↦
          t.indicator (fun u ↦ (x - u) * gaussianPDFReal 0 1 (u - x)) y) := by
      have heq : (Function.uncurry fun x y ↦
            t.indicator (fun u ↦ (x - u) * gaussianPDFReal 0 1 (u - x)) y) =
          (Set.univ ×ˢ t).indicator
            (fun p : ℝ × ℝ ↦ (p.1 - p.2) * gaussianPDFReal 0 1 (p.2 - p.1)) := by
        ext ⟨x, y⟩
        by_cases hy : y ∈ t <;> simp [hy]
      rw [heq]
      exact (by fun_prop : StronglyMeasurable
        fun p : ℝ × ℝ ↦ (p.1 - p.2) * gaussianPDFReal 0 1 (p.2 - p.1)).indicator
        (MeasurableSet.univ.prod ht)
    have hswap_int : Integrable
        (Function.uncurry fun x y ↦
          t.indicator (fun u ↦ (x - u) * gaussianPDFReal 0 1 (u - x)) y)
        (μ.prod volume) := by
      rw [integrable_prod_iff hsm_swap.aestronglyMeasurable]
      refine ⟨ae_of_all _ fun x ↦ ?_, ?_⟩
      · have hneg : (fun y ↦ (x - y) * gaussianPDFReal 0 1 (y - x)) =
            fun y ↦ -((y - x) * gaussianPDFReal 0 1 (y - x)) := by ext y; ring
        have hcomp : Integrable (fun y ↦ (x - y) * gaussianPDFReal 0 1 (y - x)) volume := by
          rw [hneg]
          exact (hv_int_vol.comp_sub_right x).neg
        exact hcomp.indicator ht
      · set C := ∫ v : ℝ, |v * gaussianPDFReal 0 1 v|
        refine (integrable_const C).mono' (hsm_swap.norm.integral_prod_right').aestronglyMeasurable
          (ae_of_all _ fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        calc
          ∫ y, ‖t.indicator (fun u ↦ (x - u) * gaussianPDFReal 0 1 (u - x)) y‖
            ≤ ∫ y, |(y - x) * gaussianPDFReal 0 1 (y - x)| := by
              refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
                (hv_int_vol.abs.comp_sub_right x) (ae_of_all _ fun y ↦ ?_)
              by_cases hy : y ∈ t
              · simp only [Set.indicator_of_mem hy, Real.norm_eq_abs]
                rw [show (x - y) * gaussianPDFReal 0 1 (y - x) =
                  -((y - x) * gaussianPDFReal 0 1 (y - x)) by ring, abs_neg]
              · simp only [Set.indicator_of_notMem hy, norm_zero, abs_nonneg]
          _ = C := integral_sub_right_eq_self (fun v ↦ |v * gaussianPDFReal 0 1 v|) x
    rw [integral_integral_swap hswap_int, ← integral_indicator ht]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    by_cases hy : y ∈ t
    · simp only [Set.indicator_of_mem hy, (hasDerivAt_gaussianNoiseDensity μ y).deriv]
    · simp [hy]
  rw [hLHS, hRHS]

/-- **Unconditional Brown's Identity:** for EVERY Borel probability measure `μ` on `ℝ`
(with no moment assumptions), `mmse(μ) + I(μ * N(0, 1)) = 1`. -/
theorem gaussianMMSE_add_gaussianFisherInfo_eq_one (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    gaussianMMSE μ + gaussianFisherInfo μ = 1 := by
  set P := μ.prod (gaussianReal 0 1)
  set Y : ℝ × ℝ → ℝ := fun p ↦ p.1 + p.2
  have hY : Measurable Y := by fun_prop
  have hnegV : MemLp (fun p : ℝ × ℝ ↦ -p.2) 2 P :=
    ((memLp_id_gaussianReal 2).comp_snd μ).neg
  have hshift_emmse : gaussianEMMSE μ =
      ⨅ (h : ℝ → ℝ) (_ : Measurable h),
        ∫⁻ p, ENNReal.ofReal (((-p.2) - h (Y p)) ^ 2) ∂P := by
    apply le_antisymm
    · refine le_iInf₂ fun h hh ↦ ?_
      refine iInf₂_le_of_le (fun y ↦ h y + y) (by fun_prop) ?_
      refine le_of_eq (lintegral_congr fun p ↦ ?_)
      congr 2; dsimp only [Y]; ring
    · refine le_iInf₂ fun g hg ↦ ?_
      refine iInf₂_le_of_le (fun y ↦ g y - y) (by fun_prop) ?_
      refine le_of_eq (lintegral_congr fun p ↦ ?_)
      congr 2; dsimp only [Y]; ring
  have hmmse_eq : gaussianMMSE μ =
      ∫ p, (-p.2 - P[fun q : ℝ × ℝ ↦ -q.2 | MeasurableSpace.comap Y inferInstance] p) ^ 2 ∂P := by
    rw [gaussianMMSE, gaussianMMSEWithVar,
      show gaussianEMMSEWithVar μ 1 = gaussianEMMSE μ from rfl, hshift_emmse,
      iInf_lintegral_sq_sub_comp_eq_condExp hY hnegV,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]
  have hpyth := integral_sq_sub_eq_add_condExp hY.comap_le hnegV
    (MemLp.zero (p := 2) (μ := P)) aestronglyMeasurable_zero
  simp only [Pi.zero_apply] at hpyth
  have hLHS : ∫ p, (-p.2 - 0) ^ 2 ∂P = 1 := by
    have heq : (fun p : ℝ × ℝ ↦ (-p.2 - 0) ^ 2) = fun p ↦ p.2 ^ 2 := by ext p; ring
    have hint_v2 : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2) (μ.prod (gaussianReal 0 1)) :=
      ((memLp_id_gaussianReal 2).comp_snd μ).integrable_sq
    rw [heq, show P = μ.prod (gaussianReal 0 1) from rfl, integral_prod _ hint_v2]
    simp only [integral_const, probReal_univ, one_smul]
    have hvar := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id.aemeasurable] at hvar
    simpa [integral_id_gaussianReal] using hvar
  have hscore := gaussianScore_ae_eq_condExp_neg_snd μ
  have hterm2 :
      ∫ p, (P[fun q : ℝ × ℝ ↦ -q.2 | MeasurableSpace.comap Y inferInstance] p - 0) ^ 2 ∂P =
        gaussianFisherInfo μ := by
    rw [gaussianFisherInfo]
    refine integral_congr_ae ?_
    filter_upwards [hscore] with p hp
    rw [← hp, sub_zero]
  rw [hLHS, ← hmmse_eq, hterm2] at hpyth
  exact hpyth.symm

/-- **Unconditional Brown's Identity** (subtraction form): for EVERY Borel probability measure
`μ` on `ℝ` (with no moment assumptions), `mmse(μ) = 1 - I(μ * N(0, 1))`. -/
theorem gaussianMMSE_eq_one_sub_gaussianFisherInfo (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    gaussianMMSE μ = 1 - gaussianFisherInfo μ := by
  linarith [gaussianMMSE_add_gaussianFisherInfo_eq_one μ]

/-- **Cramér–Rao inequality for Gaussian-smoothed distributions:** for any `L²` probability
measure `μ` on `ℝ`, `1 / (Var(μ) + 1) ≤ I(μ * N(0, 1))`. -/
theorem inv_one_add_variance_le_gaussianFisherInfo (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) :
    (Var[id; μ] + 1)⁻¹ ≤ gaussianFisherInfo μ := by
  have hbrown := gaussianMMSE_add_gaussianFisherInfo_eq_one μ
  have hmax := gaussianMMSE_le_variance_div_one_add μ hμ
  have hv1 : Var[id; μ] + 1 ≠ 0 := by linarith [variance_nonneg id μ]
  have hident : 1 - Var[id; μ] / (Var[id; μ] + 1) = (Var[id; μ] + 1)⁻¹ := by
    field_simp
    ring
  linarith

/-! ### Weak Continuity of Gaussian Fisher Information and Gaussian MMSE -/

section WeakContinuity

private lemma lintegral_sq_deriv_div_density_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∫⁻ y, ENNReal.ofReal ((deriv (gaussianNoiseDensity μ) y) ^ 2 / gaussianNoiseDensity μ y) =
      ENNReal.ofReal (gaussianFisherInfo μ) := by
  rw [gaussianFisherInfo_eq_integral μ]
  have hint : Integrable (fun y : ℝ ↦
      (deriv (gaussianNoiseDensity μ) y) ^ 2 / gaussianNoiseDensity μ y) volume := by
    have h1 := integrable_sq_gaussianScore μ
    rw [show (fun p : ℝ × ℝ ↦ (gaussianScore μ (p.1 + p.2)) ^ 2) =
        (fun y ↦ (gaussianScore μ y) ^ 2) ∘ (fun p : ℝ × ℝ ↦ p.1 + p.2) from rfl,
      ← integrable_map_measure (by fun_prop) (by fun_prop),
      map_add_prod_gaussianReal_eq_withDensity μ,
      integrable_withDensity_iff (by fun_prop) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at h1
    refine h1.congr (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (gaussianNoiseDensity_nonneg μ y), gaussianScore]
    have hp : gaussianNoiseDensity μ y ≠ 0 := (gaussianNoiseDensity_pos μ y).ne'
    field_simp
  exact (ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun y ↦ div_nonneg (sq_nonneg _) (gaussianNoiseDensity_nonneg μ y))).symm

/-- Weak continuity of `μ ↦ gaussianNoiseDensity μ y` for every fixed `y : ℝ`. -/
theorem continuous_gaussianNoiseDensity_probabilityMeasure (y : ℝ) :
    Continuous (fun μ : ProbabilityMeasure ℝ ↦ gaussianNoiseDensity (μ : Measure ℝ) y) := by
  let f : BoundedContinuousFunction ℝ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x ↦ gaussianPDFReal 0 1 (y - x)) (by fun_prop) (√(2 * π))⁻¹ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 _)]
        exact gaussianPDFReal_zero_one_le (y - x)
  simpa [gaussianNoiseDensity, f] using
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction f

/-- Weak continuity of `μ ↦ deriv (gaussianNoiseDensity μ) y` for every fixed `y : ℝ`. -/
theorem continuous_deriv_gaussianNoiseDensity_probabilityMeasure (y : ℝ) :
    Continuous (fun μ : ProbabilityMeasure ℝ ↦ deriv (gaussianNoiseDensity (μ : Measure ℝ)) y) := by
  let f : BoundedContinuousFunction ℝ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x ↦ (x - y) * gaussianPDFReal 0 1 (y - x)) (by fun_prop) (√(2 * π))⁻¹ fun x ↦ by
        rw [Real.norm_eq_abs,
          show (x - y) * gaussianPDFReal 0 1 (y - x) =
            -((y - x) * gaussianPDFReal 0 1 (y - x)) by ring, abs_neg]
        exact abs_mul_gaussianPDFReal_zero_one_le (y - x)
  have heq : (fun μ : ProbabilityMeasure ℝ ↦ deriv (gaussianNoiseDensity (μ : Measure ℝ)) y) =
      fun μ : ProbabilityMeasure ℝ ↦ ∫ x, f x ∂(μ : Measure ℝ) := by
    ext μ
    exact (hasDerivAt_gaussianNoiseDensity (μ : Measure ℝ) y).deriv
  rw [heq]
  exact ProbabilityMeasure.continuous_integral_boundedContinuousFunction f

private lemma eventually_sub_lt_of_ofReal_le_liminf {x : ℕ → ℝ} {a : ℝ}
    (hx : ∀ n, 0 ≤ x n)
    (hlim : ENNReal.ofReal a ≤ liminf (fun n ↦ ENNReal.ofReal (x n)) atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, a - ε < x n := by
  by_cases h0 : a - ε < 0
  · exact Eventually.of_forall fun n ↦ lt_of_lt_of_le h0 (hx n)
  · have hnonneg : 0 ≤ a - ε := le_of_not_gt h0
    have hlt : ENNReal.ofReal (a - ε) < liminf (fun n ↦ ENNReal.ofReal (x n)) atTop :=
      lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)) hlim
    filter_upwards [Filter.eventually_lt_of_lt_liminf hlt] with n hn
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hnonneg
      ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hnonneg).mp hn))).mp hn

/-- Sequential weak continuity of Gaussian-smoothed Fisher information `I(μ * N(0, 1))`
(proved via two-sided Fatou / Pratt's lemma against the universal dominating kernel
`∫ (y - x)² φ(y - x) dμ`, with no moment assumptions). -/
private lemma tendsto_gaussianFisherInfo_seq {μs : ℕ → ProbabilityMeasure ℝ}
    {μ : ProbabilityMeasure ℝ} (hμ : Tendsto μs atTop (𝓝 μ)) :
    Tendsto (fun n ↦ gaussianFisherInfo (μs n : Measure ℝ)) atTop
      (𝓝 (gaussianFisherInfo (μ : Measure ℝ))) := by
  set a : ℕ → ℝ → ℝ := fun n y ↦
    (deriv (gaussianNoiseDensity (μs n : Measure ℝ)) y) ^ 2 /
      gaussianNoiseDensity (μs n : Measure ℝ) y
  set a₀ : ℝ → ℝ := fun y ↦
    (deriv (gaussianNoiseDensity (μ : Measure ℝ)) y) ^ 2 /
      gaussianNoiseDensity (μ : Measure ℝ) y
  set h : ℕ → ℝ → ℝ := fun n y ↦
    ∫ x, (y - x) ^ 2 * gaussianPDFReal 0 1 (y - x) ∂(μs n : Measure ℝ)
  set h₀ : ℝ → ℝ := fun y ↦
    ∫ x, (y - x) ^ 2 * gaussianPDFReal 0 1 (y - x) ∂(μ : Measure ℝ)
  have ha_le_h : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (y : ℝ),
      (deriv (gaussianNoiseDensity ν) y) ^ 2 / gaussianNoiseDensity ν y ≤
        ∫ x, (y - x) ^ 2 * gaussianPDFReal 0 1 (y - x) ∂ν := by
    intro ν _ y
    have hle := sq_gaussianScore_mul_density_le ν y
    have hp : gaussianNoiseDensity ν y ≠ 0 := (gaussianNoiseDensity_pos ν y).ne'
    have heq : (gaussianScore ν y) ^ 2 * gaussianNoiseDensity ν y =
        (deriv (gaussianNoiseDensity ν) y) ^ 2 / gaussianNoiseDensity ν y := by
      rw [gaussianScore]
      field_simp
    rwa [heq] at hle
  have ha_tendsto : ∀ y : ℝ, Tendsto (fun n ↦ a n y) atTop (𝓝 (a₀ y)) := by
    intro y
    have hp := ((continuous_gaussianNoiseDensity_probabilityMeasure y).tendsto μ).comp hμ
    have hp' := ((continuous_deriv_gaussianNoiseDensity_probabilityMeasure y).tendsto μ).comp hμ
    exact (hp'.pow 2).div hp (gaussianNoiseDensity_pos (μ : Measure ℝ) y).ne'
  have hh_tendsto : ∀ y : ℝ, Tendsto (fun n ↦ h n y) atTop (𝓝 (h₀ y)) := by
    intro y
    let g : BoundedContinuousFunction ℝ ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup
        (fun x ↦ (y - x) ^ 2 * gaussianPDFReal 0 1 (y - x)) (by fun_prop)
        (2 * (√(2 * π))⁻¹) fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg
            (mul_nonneg (sq_nonneg _) (gaussianPDFReal_nonneg 0 1 _))]
          exact sq_mul_gaussianPDFReal_zero_one_le (y - x)
    exact ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction g).tendsto μ).comp hμ
  have hmeas_h : ∀ n : ℕ, Measurable (h n) := by
    intro n
    have hsm : StronglyMeasurable
        (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2 * gaussianPDFReal 0 1 (p.1 - p.2)) := by fun_prop
    exact (StronglyMeasurable.integral_prod_right (ν := (μs n : Measure ℝ))
      (f := fun y x ↦ (y - x) ^ 2 * gaussianPDFReal 0 1 (y - x)) hsm).measurable
  -- Fatou 1: lower semicontinuity of Fisher information
  have hfatou1 : ENNReal.ofReal (gaussianFisherInfo (μ : Measure ℝ)) ≤
      liminf (fun n ↦ ENNReal.ofReal (gaussianFisherInfo (μs n : Measure ℝ))) atTop := by
    calc
      ENNReal.ofReal (gaussianFisherInfo (μ : Measure ℝ))
        = ∫⁻ y, ENNReal.ofReal (a₀ y) := (lintegral_sq_deriv_div_density_eq (μ : Measure ℝ)).symm
      _ = ∫⁻ y, liminf (fun n ↦ ENNReal.ofReal (a n y)) atTop := by
          refine lintegral_congr fun y ↦ ?_
          exact ((ENNReal.continuous_ofReal.tendsto (a₀ y)).comp (ha_tendsto y)).liminf_eq.symm
      _ ≤ liminf (fun n ↦ ∫⁻ y, ENNReal.ofReal (a n y)) atTop :=
          lintegral_liminf_le fun n ↦ by fun_prop
      _ = liminf (fun n ↦ ENNReal.ofReal (gaussianFisherInfo (μs n : Measure ℝ))) atTop := by
          dsimp only [a]
          simp_rw [lintegral_sq_deriv_div_density_eq]
  -- Integral identity for the nonnegative remainder h - a
  have hsub_lintegral : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
      ∫⁻ y, ENNReal.ofReal ((∫ x, (y - x) ^ 2 * gaussianPDFReal 0 1 (y - x) ∂ν) -
          (deriv (gaussianNoiseDensity ν) y) ^ 2 / gaussianNoiseDensity ν y) =
        ENNReal.ofReal (1 - gaussianFisherInfo ν) := by
    intro ν _
    have hadd_pt : ∀ y : ℝ,
        ENNReal.ofReal ((∫ x, (y - x) ^ 2 * gaussianPDFReal 0 1 (y - x) ∂ν) -
            (deriv (gaussianNoiseDensity ν) y) ^ 2 / gaussianNoiseDensity ν y) +
          ENNReal.ofReal ((deriv (gaussianNoiseDensity ν) y) ^ 2 / gaussianNoiseDensity ν y) =
        ENNReal.ofReal (∫ x, (y - x) ^ 2 * gaussianPDFReal 0 1 (y - x) ∂ν) := by
      intro y
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr (ha_le_h ν y))
        (div_nonneg (sq_nonneg _) (gaussianNoiseDensity_nonneg ν y)), sub_add_cancel]
    have hsum :
        (∫⁻ y, ENNReal.ofReal ((∫ x, (y - x) ^ 2 * gaussianPDFReal 0 1 (y - x) ∂ν) -
            (deriv (gaussianNoiseDensity ν) y) ^ 2 / gaussianNoiseDensity ν y)) +
          ENNReal.ofReal (gaussianFisherInfo ν) = 1 := by
      rw [← lintegral_sq_deriv_div_density_eq ν, ← lintegral_add_right _ (by fun_prop)]
      simp_rw [hadd_pt]
      exact lintegral_sq_sub_mul_gaussianPDFReal_eq_one ν
    have hsum' :
        ENNReal.ofReal (1 - gaussianFisherInfo ν) + ENNReal.ofReal (gaussianFisherInfo ν) = 1 := by
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr (gaussianFisherInfo_le_one ν))
        (gaussianFisherInfo_nonneg ν), sub_add_cancel, ENNReal.ofReal_one]
    exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).mp (hsum.trans hsum'.symm)
  -- Fatou 2: lower semicontinuity of 1 - Fisher information (hence upper semicontinuity of I)
  have hfatou2 : ENNReal.ofReal (1 - gaussianFisherInfo (μ : Measure ℝ)) ≤
      liminf (fun n ↦ ENNReal.ofReal (1 - gaussianFisherInfo (μs n : Measure ℝ))) atTop := by
    calc
      ENNReal.ofReal (1 - gaussianFisherInfo (μ : Measure ℝ))
        = ∫⁻ y, ENNReal.ofReal (h₀ y - a₀ y) := (hsub_lintegral (μ : Measure ℝ)).symm
      _ = ∫⁻ y, liminf (fun n ↦ ENNReal.ofReal (h n y - a n y)) atTop := by
          refine lintegral_congr fun y ↦ ?_
          exact ((ENNReal.continuous_ofReal.tendsto (h₀ y - a₀ y)).comp
            ((hh_tendsto y).sub (ha_tendsto y))).liminf_eq.symm
      _ ≤ liminf (fun n ↦ ∫⁻ y, ENNReal.ofReal (h n y - a n y)) atTop :=
          lintegral_liminf_le fun n ↦ ((hmeas_h n).sub (by fun_prop)).ennreal_ofReal
      _ = liminf (fun n ↦ ENNReal.ofReal (1 - gaussianFisherInfo (μs n : Measure ℝ))) atTop := by
          dsimp only [h, a]
          simp_rw [hsub_lintegral]
  -- Combine both one-sided Fatou inequalities into convergence
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev1 : ∀ᶠ n in atTop,
      gaussianFisherInfo (μ : Measure ℝ) - ε < gaussianFisherInfo (μs n : Measure ℝ) :=
    eventually_sub_lt_of_ofReal_le_liminf
      (fun n ↦ gaussianFisherInfo_nonneg (μs n : Measure ℝ)) hfatou1 hε
  have hev2 : ∀ᶠ n in atTop,
      (1 - gaussianFisherInfo (μ : Measure ℝ)) - ε < 1 - gaussianFisherInfo (μs n : Measure ℝ) :=
    eventually_sub_lt_of_ofReal_le_liminf
      (fun n ↦ sub_nonneg.mpr (gaussianFisherInfo_le_one (μs n : Measure ℝ))) hfatou2 hε
  rcases (hev1.and hev2).exists_forall_of_atTop with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  rcases hN n hn with ⟨h1, h2⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Weak continuity of Gaussian-smoothed Fisher information:** `μ ↦ I(μ * N(0, 1))` is
continuous on `ProbabilityMeasure ℝ` with the topology of weak convergence (no moment
assumptions). -/
theorem continuous_gaussianFisherInfo :
    Continuous (fun μ : ProbabilityMeasure ℝ ↦ gaussianFisherInfo (μ : Measure ℝ)) :=
  continuous_iff_seqContinuous.mpr fun _ _ hμ ↦ tendsto_gaussianFisherInfo_seq hμ

/-- Weak convergence of Gaussian-smoothed Fisher information along any filter (no moment
assumptions). -/
theorem tendsto_gaussianFisherInfo {ι : Type*} {L : Filter ι}
    {μs : ι → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ} (hμ : Tendsto μs L (𝓝 μ)) :
    Tendsto (fun i ↦ gaussianFisherInfo (μs i : Measure ℝ)) L
      (𝓝 (gaussianFisherInfo (μ : Measure ℝ))) :=
  (continuous_gaussianFisherInfo.tendsto μ).comp hμ

/-- **Weak continuity of Gaussian MMSE (Wu–Verdú 2012, Theorem 1):** `μ ↦ mmse(μ)` is
continuous on `ProbabilityMeasure ℝ` with the topology of weak convergence (no moment
assumptions). -/
theorem continuous_gaussianMMSE :
    Continuous (fun μ : ProbabilityMeasure ℝ ↦ gaussianMMSE (μ : Measure ℝ)) := by
  have heq : (fun μ : ProbabilityMeasure ℝ ↦ gaussianMMSE (μ : Measure ℝ)) =
      fun μ : ProbabilityMeasure ℝ ↦ 1 - gaussianFisherInfo (μ : Measure ℝ) :=
    funext fun μ ↦ gaussianMMSE_eq_one_sub_gaussianFisherInfo (μ : Measure ℝ)
  rw [heq]
  exact continuous_const.sub continuous_gaussianFisherInfo

/-- Weak convergence of Gaussian MMSE `μ ↦ mmse(μ)` along any filter (Wu–Verdú 2012, Theorem 1;
requires no moment assumptions). -/
theorem tendsto_gaussianMMSE {ι : Type*} {L : Filter ι}
    {μs : ι → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ} (hμ : Tendsto μs L (𝓝 μ)) :
    Tendsto (fun i ↦ gaussianMMSE (μs i : Measure ℝ)) L
      (𝓝 (gaussianMMSE (μ : Measure ℝ))) :=
  (continuous_gaussianMMSE.tendsto μ).comp hμ

/-- Weak continuity of extended Gaussian MMSE `μ ↦ emmse(μ)` on `ProbabilityMeasure ℝ`. -/
theorem continuous_gaussianEMMSE :
    Continuous (fun μ : ProbabilityMeasure ℝ ↦ gaussianEMMSE (μ : Measure ℝ)) := by
  have heq : (fun μ : ProbabilityMeasure ℝ ↦ gaussianEMMSE (μ : Measure ℝ)) =
      fun μ : ProbabilityMeasure ℝ ↦ ENNReal.ofReal (gaussianMMSE (μ : Measure ℝ)) :=
    funext fun μ ↦ (ofReal_gaussianMMSEWithVar (μ : Measure ℝ) 1).symm
  rw [heq]
  exact ENNReal.continuous_ofReal.comp continuous_gaussianMMSE

/-- Weak convergence of extended Gaussian MMSE `μ ↦ emmse(μ)` in `ℝ≥0∞` along any filter. -/
theorem tendsto_gaussianEMMSE {ι : Type*} {L : Filter ι}
    {μs : ι → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ} (hμ : Tendsto μs L (𝓝 μ)) :
    Tendsto (fun i ↦ gaussianEMMSE (μs i : Measure ℝ)) L
      (𝓝 (gaussianEMMSE (μ : Measure ℝ))) :=
  (continuous_gaussianEMMSE.tendsto μ).comp hμ

end WeakContinuity

/-! ### Part 5: Real-Analyticity, Posterior Variance, Growth Bounds & Conditional Risk -/

section RegularityAndCondRisk

private lemma re_neg_sq_div_two (z : ℂ) (x : ℝ) :
    (-(z - (x : ℂ)) ^ 2 / 2).re = (z.im ^ 2 - z.re ^ 2) / 2 + z.re * x - x ^ 2 / 2 := by
  have h1 : (z - (x : ℂ)).re = z.re - x := by simp
  have h2 : (z - (x : ℂ)).im = z.im := by simp
  have hsq : ((z - (x : ℂ)) ^ 2).re = (z.re - x) ^ 2 - z.im ^ 2 := by
    rw [sq, Complex.mul_re, h1, h2]
    ring
  have hdiv : (-(z - (x : ℂ)) ^ 2 / 2).re = -((z - (x : ℂ)) ^ 2).re / 2 := by
    rw [neg_div, Complex.neg_re, Complex.div_ofNat_re]
    ring
  rw [hdiv, hsq]
  ring

/-- Master real-analyticity theorem for Gaussian-kernel convolutions: for any Borel measure `ν` on
`ℝ` and measurable `h : ℝ → ℝ` with `|h(x)| exp(r |x| - x² / 2) ∈ L¹(ν)` for every `r ≥ 0`,
the function `y ↦ ∫ h(x) φ(y - x) dν(x)` extends to an entire holomorphic function on `ℂ` and is
therefore real-analytic (`AnalyticOnNhd ℝ _ Set.univ`) and `C^∞` on `ℝ`. -/
theorem analyticOnNhd_integral_mul_gaussianPDFReal (ν : Measure ℝ) {h : ℝ → ℝ}
    (hh : Measurable h)
    (hint : ∀ r : ℝ, 0 ≤ r → Integrable (fun x : ℝ ↦ |h x| * rexp (r * |x| - x ^ 2 / 2)) ν) :
    AnalyticOnNhd ℝ (fun y : ℝ ↦ ∫ x, h x * gaussianPDFReal 0 1 (y - x) ∂ν) Set.univ := by
  let c : ℂ := ((√(2 * π) : ℝ)⁻¹ : ℂ)
  let F : ℂ → ℝ → ℂ := fun z x ↦ (h x : ℂ) * (c * Complex.exp (-(z - (x : ℂ)) ^ 2 / 2))
  let F' : ℂ → ℝ → ℂ := fun z x ↦
    (h x : ℂ) * (c * (-(z - (x : ℂ)) * Complex.exp (-(z - (x : ℂ)) ^ 2 / 2)))
  let G : ℂ → ℂ := fun z ↦ ∫ x, F z x ∂ν
  have hc_norm : ‖c‖ = (√(2 * π))⁻¹ := by
    rw [show c = (((√(2 * π))⁻¹ : ℝ) : ℂ) by simp [c], Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
  have hG_diff : Differentiable ℂ G := by
    intro z₀
    set R : ℝ := ‖z₀‖ + 1
    have hR_nonneg : 0 ≤ R := by positivity
    have hnorm_F : ∀ (z : ℂ), z ∈ Metric.ball z₀ 1 → ∀ x : ℝ,
        ‖F z x‖ ≤ ((√(2 * π))⁻¹ * rexp (R ^ 2 / 2)) *
          (|h x| * rexp (R * |x| - x ^ 2 / 2)) := by
      intro z hz x
      have hz_le : ‖z‖ ≤ R := by
        have hdist : ‖z - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        calc
          ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
          _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
          _ ≤ 1 + ‖z₀‖ := by linarith
          _ = R := by ring
      have hre : |z.re| ≤ R := (Complex.abs_re_le_norm z).trans hz_le
      have him : |z.im| ≤ R := (Complex.abs_im_le_norm z).trans hz_le
      have hexp_arg : (-(z - (x : ℂ)) ^ 2 / 2).re ≤ R ^ 2 / 2 + (R * |x| - x ^ 2 / 2) := by
        rw [re_neg_sq_div_two]
        have h1 : z.im ^ 2 ≤ R ^ 2 := by nlinarith [sq_abs z.im, abs_nonneg z.im]
        have h2 : z.re * x ≤ R * |x| := by
          calc
            z.re * x ≤ |z.re * x| := le_abs_self _
            _ = |z.re| * |x| := abs_mul _ _
            _ ≤ R * |x| := mul_le_mul_of_nonneg_right hre (abs_nonneg x)
        nlinarith [sq_nonneg z.re]
      have hexp_le : ‖Complex.exp (-(z - (x : ℂ)) ^ 2 / 2)‖ ≤
          rexp (R ^ 2 / 2) * rexp (R * |x| - x ^ 2 / 2) := by
        rw [Complex.norm_exp, ← Real.exp_add]
        exact Real.exp_le_exp.mpr hexp_arg
      calc
        ‖F z x‖ = |h x| * ((√(2 * π))⁻¹ * ‖Complex.exp (-(z - (x : ℂ)) ^ 2 / 2)‖) := by
          simp [F, hc_norm]
        _ ≤ |h x| * ((√(2 * π))⁻¹ * (rexp (R ^ 2 / 2) * rexp (R * |x| - x ^ 2 / 2))) := by
          gcongr
        _ = ((√(2 * π))⁻¹ * rexp (R ^ 2 / 2)) * (|h x| * rexp (R * |x| - x ^ 2 / 2)) := by ring
    have hnorm_F' : ∀ (z : ℂ), z ∈ Metric.ball z₀ 1 → ∀ x : ℝ,
        ‖F' z x‖ ≤ ((√(2 * π))⁻¹ * (R + 1) * rexp (R ^ 2 / 2)) *
          (|h x| * rexp ((R + 1) * |x| - x ^ 2 / 2)) := by
      intro z hz x
      have hz_le : ‖z‖ ≤ R := by
        have hdist : ‖z - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        calc
          ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
          _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
          _ ≤ 1 + ‖z₀‖ := by linarith
          _ = R := by ring
      have hre : |z.re| ≤ R := (Complex.abs_re_le_norm z).trans hz_le
      have him : |z.im| ≤ R := (Complex.abs_im_le_norm z).trans hz_le
      have hexp_arg : (-(z - (x : ℂ)) ^ 2 / 2).re ≤ R ^ 2 / 2 + (R * |x| - x ^ 2 / 2) := by
        rw [re_neg_sq_div_two]
        have h1 : z.im ^ 2 ≤ R ^ 2 := by nlinarith [sq_abs z.im, abs_nonneg z.im]
        have h2 : z.re * x ≤ R * |x| := by
          calc
            z.re * x ≤ |z.re * x| := le_abs_self _
            _ = |z.re| * |x| := abs_mul _ _
            _ ≤ R * |x| := mul_le_mul_of_nonneg_right hre (abs_nonneg x)
        nlinarith [sq_nonneg z.re]
      have hzx : ‖z - (x : ℂ)‖ ≤ (R + 1) * rexp |x| := by
        have h1 : ‖z - (x : ℂ)‖ ≤ R + |x| := by
          calc
            ‖z - (x : ℂ)‖ ≤ ‖z‖ + ‖(x : ℂ)‖ := norm_sub_le _ _
            _ = ‖z‖ + |x| := by simp
            _ ≤ R + |x| := by linarith
        have h2 : R + |x| ≤ (R + 1) * (1 + |x|) := by nlinarith [abs_nonneg x]
        have h3 : 1 + |x| ≤ rexp |x| := by linarith [Real.add_one_le_exp |x|]
        exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
      have hexp_le : ‖Complex.exp (-(z - (x : ℂ)) ^ 2 / 2)‖ ≤
          rexp (R ^ 2 / 2) * rexp (R * |x| - x ^ 2 / 2) := by
        rw [Complex.norm_exp, ← Real.exp_add]
        exact Real.exp_le_exp.mpr hexp_arg
      calc
        ‖F' z x‖ = |h x| * ((√(2 * π))⁻¹ *
            (‖z - (x : ℂ)‖ * ‖Complex.exp (-(z - (x : ℂ)) ^ 2 / 2)‖)) := by
          simp only [F', norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, hc_norm]
        _ ≤ |h x| * ((√(2 * π))⁻¹ *
            (((R + 1) * rexp |x|) * (rexp (R ^ 2 / 2) * rexp (R * |x| - x ^ 2 / 2)))) := by
          gcongr
        _ = ((√(2 * π))⁻¹ * (R + 1) * rexp (R ^ 2 / 2)) *
            (|h x| * (rexp |x| * rexp (R * |x| - x ^ 2 / 2))) := by ring
        _ = ((√(2 * π))⁻¹ * (R + 1) * rexp (R ^ 2 / 2)) *
            (|h x| * rexp ((R + 1) * |x| - x ^ 2 / 2)) := by
          rw [← Real.exp_add]
          congr 3
          ring
    have hF_meas : ∀ z : ℂ, AEStronglyMeasurable (F z) ν := fun z ↦
      ((Complex.continuous_ofReal.measurable.comp hh).mul
        (measurable_const.mul (Complex.continuous_exp.measurable.comp
          ((((measurable_const.sub Complex.continuous_ofReal.measurable).pow_const 2).neg).div_const
            2)))).aestronglyMeasurable
    have hF'_meas : AEStronglyMeasurable (F' z₀) ν := by
      have hm1 : Measurable fun x : ℝ ↦ (h x : ℂ) := Complex.continuous_ofReal.measurable.comp hh
      have hm2 : Measurable fun x : ℝ ↦ z₀ - (x : ℂ) :=
        measurable_const.sub Complex.continuous_ofReal.measurable
      have hm3 : Measurable fun x : ℝ ↦ Complex.exp (-(z₀ - (x : ℂ)) ^ 2 / 2) :=
        Complex.continuous_exp.measurable.comp (((hm2.pow_const 2).neg).div_const 2)
      exact (hm1.mul (measurable_const.mul (hm2.neg.mul hm3))).aestronglyMeasurable
    have hF_int : Integrable (F z₀) ν :=
      ((hint R hR_nonneg).const_mul ((√(2 * π))⁻¹ * rexp (R ^ 2 / 2))).mono' (hF_meas z₀)
        (ae_of_all _ (hnorm_F z₀ (Metric.mem_ball_self zero_lt_one)))
    have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds z₀ zero_lt_one)
      (Eventually.of_forall hF_meas)
      hF_int
      hF'_meas
      (ae_of_all _ fun x z hz ↦ hnorm_F' z hz x)
      ((hint (R + 1) (by positivity)).const_mul ((√(2 * π))⁻¹ * (R + 1) * rexp (R ^ 2 / 2)))
      (ae_of_all _ fun x z _ ↦ by
        have h1 : HasDerivAt (fun w : ℂ ↦ -(w - (x : ℂ)) ^ 2 / 2) (-(z - (x : ℂ))) z := by
          have hp : HasDerivAt (fun w : ℂ ↦ (w - (x : ℂ)) ^ 2) (2 * (z - (x : ℂ))) z := by
            simpa [Pi.pow_def] using ((hasDerivAt_id z).sub_const (x : ℂ)).pow 2
          convert (hp.neg.div_const (2 : ℂ)) using 1
          ring
        have h2 := ((h1.cexp).const_mul c).const_mul (h x : ℂ)
        convert h2 using 1
        simp only [F']
        ring)
    exact hres.2.differentiableAt
  intro y _
  have hreal_eq : (fun t : ℝ ↦ (G (t : ℂ)).re) =
      fun t : ℝ ↦ ∫ x, h x * gaussianPDFReal 0 1 (t - x) ∂ν := by
    ext t
    have hF_int_t : Integrable (F (t : ℂ)) ν := by
      set R : ℝ := ‖(t : ℂ)‖ + 1
      have hmeas : AEStronglyMeasurable (F (t : ℂ)) ν := by
        have hm1 : Measurable fun x : ℝ ↦ (h x : ℂ) := Complex.continuous_ofReal.measurable.comp hh
        have hm2 : Measurable fun x : ℝ ↦ (t : ℂ) - (x : ℂ) :=
          measurable_const.sub Complex.continuous_ofReal.measurable
        have hm3 : Measurable fun x : ℝ ↦ Complex.exp (-((t : ℂ) - (x : ℂ)) ^ 2 / 2) :=
          Complex.continuous_exp.measurable.comp (((hm2.pow_const 2).neg).div_const 2)
        exact (hm1.mul (measurable_const.mul hm3)).aestronglyMeasurable
      refine ((hint R (by positivity)).const_mul ((√(2 * π))⁻¹ * rexp (R ^ 2 / 2))).mono' hmeas
        (ae_of_all _ fun x ↦ ?_)
      have hre : |((t : ℂ)).re| ≤ R := by simp [R]
      have him : ((t : ℂ)).im = 0 := by simp
      have hexp_arg : (-((t : ℂ) - (x : ℂ)) ^ 2 / 2).re ≤ R ^ 2 / 2 + (R * |x| - x ^ 2 / 2) := by
        rw [re_neg_sq_div_two, him]
        have h2 : ((t : ℂ)).re * x ≤ R * |x| := by
          calc
            ((t : ℂ)).re * x ≤ |((t : ℂ)).re * x| := le_abs_self _
            _ = |((t : ℂ)).re| * |x| := abs_mul _ _
            _ ≤ R * |x| := mul_le_mul_of_nonneg_right hre (abs_nonneg x)
        nlinarith [sq_nonneg ((t : ℂ)).re, sq_nonneg R]
      have hexp_le : ‖Complex.exp (-((t : ℂ) - (x : ℂ)) ^ 2 / 2)‖ ≤
          rexp (R ^ 2 / 2) * rexp (R * |x| - x ^ 2 / 2) := by
        rw [Complex.norm_exp, ← Real.exp_add]
        exact Real.exp_le_exp.mpr hexp_arg
      calc
        ‖F (t : ℂ) x‖ = |h x| * ((√(2 * π))⁻¹ * ‖Complex.exp (-((t : ℂ) - (x : ℂ)) ^ 2 / 2)‖) := by
          simp [F, hc_norm]
        _ ≤ |h x| * ((√(2 * π))⁻¹ * (rexp (R ^ 2 / 2) * rexp (R * |x| - x ^ 2 / 2))) := by
          gcongr
        _ = ((√(2 * π))⁻¹ * rexp (R ^ 2 / 2)) * (|h x| * rexp (R * |x| - x ^ 2 / 2)) := by ring
    change RCLike.re (∫ x, F (t : ℂ) x ∂ν) = _
    rw [← integral_re hF_int_t]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have heq : F (t : ℂ) x = ((h x * gaussianPDFReal 0 1 (t - x) : ℝ) : ℂ) := by
      simp only [F, c, gaussianPDFReal_zero_one_eq]
      push_cast
      rfl
    dsimp only
    rw [heq]
    simp
  rw [← hreal_eq]
  exact (hG_diff.analyticAt (y : ℂ)).re_ofReal

/-- For any finite Borel measure `μ` on `ℝ`, the Gaussian-smoothed density
`gaussianNoiseDensity μ` is real-analytic on `ℝ`. -/
theorem analyticOnNhd_gaussianNoiseDensity (μ : Measure ℝ) [IsFiniteMeasure μ] :
    AnalyticOnNhd ℝ (gaussianNoiseDensity μ) Set.univ := by
  have heq : gaussianNoiseDensity μ = fun y ↦ ∫ x, (1 : ℝ) * gaussianPDFReal 0 1 (y - x) ∂μ := by
    ext y; simp [gaussianNoiseDensity]
  rw [heq]
  refine analyticOnNhd_integral_mul_gaussianPDFReal μ measurable_const fun r _ ↦ ?_
  refine (integrable_const (rexp (r ^ 2 / 2))).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_one, one_mul]
  exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (|x| - r), sq_abs x])

/-- For any finite Borel measure `μ` on `ℝ`, `gaussianNoiseDensity μ` is smooth (`C^∞`). -/
theorem contDiff_gaussianNoiseDensity (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ContDiff ℝ ⊤ (gaussianNoiseDensity μ) :=
  (analyticOnNhd_gaussianNoiseDensity μ).contDiff

/-- Absolute continuity `volume ≪ (μ ⊗ N(0, 1)).map (p ↦ p.1 + p.2)` for every probability
measure `μ` on `ℝ`, since the convolved density `gaussianNoiseDensity μ` is strictly positive
everywhere on `ℝ`. -/
theorem volume_absolutelyContinuous_map_add_gaussianReal (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    volume ≪ (μ.prod (gaussianReal 0 1)).map (fun p : ℝ × ℝ ↦ p.1 + p.2) := by
  rw [map_add_prod_gaussianReal_eq_withDensity μ]
  intro s hs
  set ν := volume.withDensity (fun y ↦ ENNReal.ofReal (gaussianNoiseDensity μ y))
  set u := toMeasurable ν s
  have hu_meas : MeasurableSet u := measurableSet_toMeasurable ν s
  have hsu : s ⊆ u := subset_toMeasurable ν s
  have hu_zero : ν u = 0 := by rwa [measure_toMeasurable]
  rw [show ν u = ∫⁻ y in u, ENNReal.ofReal (gaussianNoiseDensity μ y) from
    withDensity_apply _ hu_meas] at hu_zero
  have hae : (fun y ↦ ENNReal.ofReal (gaussianNoiseDensity μ y)) =ᵐ[volume.restrict u] 0 :=
    (lintegral_eq_zero_iff (by fun_prop)).mp hu_zero
  have hu_vol : volume u = 0 := by
    have hempty : ∀ᵐ y ∂(volume.restrict u), False := by
      filter_upwards [hae] with y hy
      exact (ENNReal.ofReal_pos.mpr (gaussianNoiseDensity_pos μ y)).ne' hy
    rw [ae_iff] at hempty
    simpa [Measure.restrict_apply_univ] using hempty
  exact measure_mono_null hsu hu_vol

/-- **Lebesgue-a.e. Uniqueness of the Gaussian Bayes Estimator:** if `μ` is an `L²` probability
measure on `ℝ` and measurable `g : ℝ → ℝ` attains `gaussianEMMSE μ` on `μ ⊗ N(0, 1)`, then `g`
agrees Lebesgue-a.e. with `gaussianBayesEstimator μ`. -/
theorem ae_eq_gaussianBayesEstimator_of_eq_gaussianEMMSE (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) {g : ℝ → ℝ} (hg : Measurable g)
    (hopt : ∫⁻ p, ENNReal.ofReal ((p.1 - g (p.1 + p.2)) ^ 2) ∂(μ.prod (gaussianReal 0 1)) =
      gaussianEMMSE μ) :
    g =ᵐ[volume] gaussianBayesEstimator μ := by
  set P := μ.prod (gaussianReal 0 1)
  set Y : ℝ × ℝ → ℝ := fun p ↦ p.1 + p.2
  have hY : Measurable Y := by fun_prop
  have hfst_L2 : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 P := hμ.comp_fst (gaussianReal 0 1)
  have hgY_L2 : MemLp (fun p : ℝ × ℝ ↦ g (Y p)) 2 P := by
    have h2fin : ∫⁻ p, ENNReal.ofReal ((p.1 - g (Y p)) ^ 2) ∂P < ⊤ :=
      hopt.trans_lt (gaussianEMMSEWithVar_lt_top μ 1)
    have hsub_int : Integrable (fun p : ℝ × ℝ ↦ (p.1 - g (Y p)) ^ 2) P := by
      refine ⟨(by fun_prop : Measurable fun p : ℝ × ℝ ↦
        (p.1 - g (Y p)) ^ 2).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      have heq : (fun p : ℝ × ℝ ↦ ‖(p.1 - g (Y p)) ^ 2‖ₑ) =
          fun p ↦ ENNReal.ofReal ((p.1 - g (Y p)) ^ 2) := by
        ext p; rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
      rwa [heq]
    have hsub_L2 : MemLp (fun p : ℝ × ℝ ↦ p.1 - g (Y p)) 2 P :=
      (memLp_two_iff_integrable_sq (by fun_prop)).mpr hsub_int
    have heq : (fun p : ℝ × ℝ ↦ g (Y p)) = (fun p ↦ p.1) - (fun p ↦ p.1 - g (Y p)) := by
      ext p; simp
    rw [heq]
    exact hfst_L2.sub hsub_L2
  have hstage2_P : ∫ p, (p.1 - g (Y p)) ^ 2 ∂P = gaussianMMSE μ := by
    have hint : Integrable (fun p : ℝ × ℝ ↦ (p.1 - g (Y p)) ^ 2) P :=
      (hfst_L2.sub hgY_L2).integrable_sq
    rw [gaussianMMSE, gaussianMMSEWithVar,
      show gaussianEMMSEWithVar μ 1 = gaussianEMMSE μ from rfl, ← hopt,
      ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
        hint.aestronglyMeasurable]
  have hpyth := integral_sq_sub_eq_add_condExp (μ := P) hY.comap_le hfst_L2 hgY_L2
    ((hg.comp (comap_measurable Y)).stronglyMeasurable.aestronglyMeasurable)
  have hcond_eq : ∫ p, (p.1 - (P[Prod.fst | MeasurableSpace.comap Y inferInstance]) p) ^ 2 ∂P =
      gaussianMMSE μ :=
    (gaussianMMSEWithVar_eq_condExp μ 1 hμ).symm
  have hzero : ∫ p, ((P[Prod.fst | MeasurableSpace.comap Y inferInstance]) p - g (Y p)) ^ 2 ∂P =
      0 := by
    change ∫ p, (p.1 - g (Y p)) ^ 2 ∂P =
      (∫ p, (p.1 - (P[Prod.fst | MeasurableSpace.comap Y inferInstance]) p) ^ 2 ∂P) +
        ∫ p, ((P[Prod.fst | MeasurableSpace.comap Y inferInstance]) p - g (Y p)) ^ 2 ∂P at hpyth
    linarith [hstage2_P, hpyth, hcond_eq]
  have hae_cond := gaussianBayesEstimator_ae_eq_condExp μ (hμ.integrable one_le_two)
  have hzero_g : ∫ p, (gaussianBayesEstimator μ (Y p) - g (Y p)) ^ 2 ∂P = 0 := by
    rw [← hzero]
    refine integral_congr_ae ?_
    filter_upwards [hae_cond] with p hp
    rw [hp]
  have hint_diff : Integrable (fun p : ℝ × ℝ ↦ (gaussianBayesEstimator μ (Y p) - g (Y p)) ^ 2) P :=
    ((memLp_gaussianBayesEstimator_comp_add μ hμ).sub hgY_L2).integrable_sq
  have hae_sq : (fun p : ℝ × ℝ ↦ (gaussianBayesEstimator μ (Y p) - g (Y p)) ^ 2) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_diff).mp hzero_g
  have hae_P : (fun p : ℝ × ℝ ↦ g (Y p)) =ᵐ[P] (fun p ↦ gaussianBayesEstimator μ (Y p)) := by
    filter_upwards [hae_sq] with p hp
    have h0 : gaussianBayesEstimator μ (Y p) - g (Y p) = 0 := sq_eq_zero_iff.mp hp
    linarith
  have hae_map : g =ᵐ[P.map Y] gaussianBayesEstimator μ := by
    have hms : MeasurableSet {y : ℝ | g y = gaussianBayesEstimator μ y} :=
      measurableSet_eq_fun hg (measurable_gaussianBayesEstimator μ)
    rw [Filter.EventuallyEq, ae_iff]
    change (P.map Y) ({y : ℝ | g y = gaussianBayesEstimator μ y}ᶜ) = 0
    rw [Measure.map_apply hY hms.compl]
    exact ae_iff.mp hae_P
  exact (volume_absolutelyContinuous_map_add_gaussianReal μ) hae_map

/-- For any finite Borel measure `μ` on `ℝ`, the posterior numerator `gaussianBayesNumer μ` is
real-analytic on `ℝ`. -/
theorem analyticOnNhd_gaussianBayesNumer (μ : Measure ℝ) [IsFiniteMeasure μ] :
    AnalyticOnNhd ℝ (gaussianBayesNumer μ) Set.univ := by
  refine analyticOnNhd_integral_mul_gaussianPDFReal μ measurable_id fun r hr ↦ ?_
  refine (integrable_const (rexp ((r + 1) ^ 2 / 2))).mono' (by fun_prop)
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h1 : |x| ≤ rexp |x| := by linarith [Real.add_one_le_exp |x|]
  calc
    |x| * rexp (r * |x| - x ^ 2 / 2)
      ≤ rexp |x| * rexp (r * |x| - x ^ 2 / 2) := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
    _ = rexp ((r + 1) * |x| - x ^ 2 / 2) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ rexp ((r + 1) ^ 2 / 2) := by
        refine Real.exp_le_exp.mpr ?_
        nlinarith [sq_nonneg (|x| - (r + 1)), sq_abs x, abs_nonneg x]

/-- For any Borel probability measure `μ` on `ℝ`, the Gaussian Bayes estimator
`gaussianBayesEstimator μ` is real-analytic everywhere on `ℝ`. -/
theorem analyticOnNhd_gaussianBayesEstimator (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    AnalyticOnNhd ℝ (gaussianBayesEstimator μ) Set.univ := fun y _ ↦
  (analyticOnNhd_gaussianBayesNumer μ y (Set.mem_univ y)).div
    (analyticOnNhd_gaussianNoiseDensity μ y (Set.mem_univ y))
    (gaussianNoiseDensity_pos μ y).ne'

/-- For any Borel probability measure `μ` on `ℝ`, `gaussianBayesEstimator μ` is smooth (`C^∞`). -/
theorem contDiff_gaussianBayesEstimator (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ContDiff ℝ ⊤ (gaussianBayesEstimator μ) :=
  (analyticOnNhd_gaussianBayesEstimator μ).contDiff

lemma differentiable_gaussianBayesEstimator (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Differentiable ℝ (gaussianBayesEstimator μ) :=
  (contDiff_gaussianBayesEstimator μ).differentiable (by simp)

lemma continuous_gaussianBayesEstimator (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Continuous (gaussianBayesEstimator μ) :=
  (differentiable_gaussianBayesEstimator μ).continuous

/-! #### Derivative of the Gaussian Bayes Estimator (Posterior Variance Identity) -/

lemma integrable_sq_mul_gaussianPDFReal_sub (μ : Measure ℝ) [IsFiniteMeasure μ] (y : ℝ) :
    Integrable (fun x ↦ x ^ 2 * gaussianPDFReal 0 1 (y - x)) μ := by
  refine (integrable_const ((4 + 2 * y ^ 2) * (√(2 * π))⁻¹)).mono' (by fun_prop)
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg x) (gaussianPDFReal_nonneg 0 1 _))]
  have hsq : x ^ 2 ≤ 2 * (y - x) ^ 2 + 2 * y ^ 2 := by nlinarith [sq_nonneg (x - 2 * y)]
  calc
    x ^ 2 * gaussianPDFReal 0 1 (y - x)
      ≤ (2 * (y - x) ^ 2 + 2 * y ^ 2) * gaussianPDFReal 0 1 (y - x) :=
        mul_le_mul_of_nonneg_right hsq (gaussianPDFReal_nonneg 0 1 _)
    _ = 2 * ((y - x) ^ 2 * gaussianPDFReal 0 1 (y - x)) +
          2 * y ^ 2 * gaussianPDFReal 0 1 (y - x) := by ring
    _ ≤ 2 * (2 * (√(2 * π))⁻¹) + 2 * y ^ 2 * (√(2 * π))⁻¹ :=
        add_le_add
          (mul_le_mul_of_nonneg_left (sq_mul_gaussianPDFReal_zero_one_le (y - x)) (by norm_num))
          (mul_le_mul_of_nonneg_left (gaussianPDFReal_zero_one_le (y - x)) (by positivity))
    _ = (4 + 2 * y ^ 2) * (√(2 * π))⁻¹ := by ring

lemma hasDerivAt_gaussianBayesNumer (μ : Measure ℝ) [IsFiniteMeasure μ] (y : ℝ) :
    HasDerivAt (gaussianBayesNumer μ)
      (∫ x, x * (x - y) * gaussianPDFReal 0 1 (y - x) ∂μ) y := by
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ)
    (F := fun t x ↦ x * gaussianPDFReal 0 1 (t - x))
    (F' := fun t x ↦ x * (x - t) * gaussianPDFReal 0 1 (t - x))
    (bound := fun _ ↦ (2 + (|y| + 1)) * (√(2 * π))⁻¹)
    (s := Metric.ball y 1) (x₀ := y)
    (Metric.ball_mem_nhds y zero_lt_one)
    (Eventually.of_forall fun t ↦ by fun_prop)
    (integrable_mul_gaussianPDFReal_sub μ y)
    (by fun_prop)
    (ae_of_all _ fun x t ht ↦ by
      have ht_le : |t| ≤ |y| + 1 := by
        have hdist : |t - y| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
        linarith [abs_sub_abs_le_abs_sub t y]
      have hsplit : x * (x - t) * gaussianPDFReal 0 1 (t - x) =
          (t - x) ^ 2 * gaussianPDFReal 0 1 (t - x) -
            t * ((t - x) * gaussianPDFReal 0 1 (t - x)) := by ring
      rw [Real.norm_eq_abs, hsplit]
      calc
        |(t - x) ^ 2 * gaussianPDFReal 0 1 (t - x) -
            t * ((t - x) * gaussianPDFReal 0 1 (t - x))|
          ≤ |(t - x) ^ 2 * gaussianPDFReal 0 1 (t - x)| +
              |t * ((t - x) * gaussianPDFReal 0 1 (t - x))| := abs_sub _ _
        _ = (t - x) ^ 2 * gaussianPDFReal 0 1 (t - x) +
              |t| * |(t - x) * gaussianPDFReal 0 1 (t - x)| := by
            rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (gaussianPDFReal_nonneg 0 1 _)), abs_mul]
        _ ≤ 2 * (√(2 * π))⁻¹ + (|y| + 1) * (√(2 * π))⁻¹ :=
            add_le_add (sq_mul_gaussianPDFReal_zero_one_le (t - x))
              (mul_le_mul ht_le (abs_mul_gaussianPDFReal_zero_one_le (t - x))
                (abs_nonneg _) (by positivity))
        _ = (2 + (|y| + 1)) * (√(2 * π))⁻¹ := by ring)
    (integrable_const _)
    (ae_of_all _ fun x t _ ↦ by
      have h1 := ((hasDerivAt_gaussianPDFReal_zero_one (t - x)).comp t
        ((hasDerivAt_id' t).sub_const x)).const_mul x
      have h2 : (fun s : ℝ ↦ x * gaussianPDFReal 0 1 (s - x)) =
          fun s ↦ x * (gaussianPDFReal 0 1 ∘ fun u ↦ u - x) s := rfl
      rw [h2]
      convert h1 using 1
      ring)
  exact h.2

/-- **Posterior variance identity (Hatsell–Nolte / Esposito identity):** for any Borel probability
measure `μ` on `ℝ`, the derivative of the Gaussian Bayes estimator equals the conditional posterior
variance `Var[X | X + V = y]`:
`(g*)'(y) = (∫ (x - g*(y))² φ(y - x) dμ(x)) / p_Y(y)`. -/
theorem hasDerivAt_gaussianBayesEstimator (μ : Measure ℝ) [IsProbabilityMeasure μ] (y : ℝ) :
    HasDerivAt (gaussianBayesEstimator μ)
      ((∫ x, (x - gaussianBayesEstimator μ y) ^ 2 * gaussianPDFReal 0 1 (y - x) ∂μ) /
        gaussianNoiseDensity μ y) y := by
  have hD := hasDerivAt_gaussianNoiseDensity μ y
  have hN := hasDerivAt_gaussianBayesNumer μ y
  have hp_pos : gaussianNoiseDensity μ y ≠ 0 := (gaussianNoiseDensity_pos μ y).ne'
  have hdiv := hN.div hD hp_pos
  have hfun : gaussianBayesEstimator μ = gaussianBayesNumer μ / gaussianNoiseDensity μ := rfl
  rw [hfun]
  convert hdiv using 1
  set g := gaussianBayesEstimator μ y
  set D := gaussianNoiseDensity μ y
  set N := gaussianBayesNumer μ y
  have hN_eq : N = g * D := (div_mul_cancel₀ N hp_pos).symm
  have h1 : Integrable (fun x ↦ x ^ 2 * gaussianPDFReal 0 1 (y - x)) μ :=
    integrable_sq_mul_gaussianPDFReal_sub μ y
  have h2 : Integrable (fun x ↦ x * gaussianPDFReal 0 1 (y - x)) μ :=
    integrable_mul_gaussianPDFReal_sub μ y
  have h3 : Integrable (fun x ↦ gaussianPDFReal 0 1 (y - x)) μ :=
    integrable_gaussianPDFReal_sub μ y
  have hN' : ∫ x, x * (x - y) * gaussianPDFReal 0 1 (y - x) ∂μ =
      (∫ x, x ^ 2 * gaussianPDFReal 0 1 (y - x) ∂μ) - y * N := by
    have heq : (fun x ↦ x * (x - y) * gaussianPDFReal 0 1 (y - x)) =
        fun x ↦ x ^ 2 * gaussianPDFReal 0 1 (y - x) - y * (x * gaussianPDFReal 0 1 (y - x)) := by
      ext x; ring
    rw [heq, integral_sub h1 (h2.const_mul y), integral_const_mul]
    rfl
  have hD' : ∫ x, (x - y) * gaussianPDFReal 0 1 (y - x) ∂μ = N - y * D := by
    rw [← hD.deriv, deriv_gaussianNoiseDensity_eq μ y]
  have h12 : Integrable (fun x ↦ x ^ 2 * gaussianPDFReal 0 1 (y - x) -
      (2 * g) * (x * gaussianPDFReal 0 1 (y - x))) μ := h1.sub (h2.const_mul (2 * g))
  have hvar : ∫ x, (x - g) ^ 2 * gaussianPDFReal 0 1 (y - x) ∂μ =
      (∫ x, x ^ 2 * gaussianPDFReal 0 1 (y - x) ∂μ) - 2 * g * N + g ^ 2 * D := by
    have heq : (fun x ↦ (x - g) ^ 2 * gaussianPDFReal 0 1 (y - x)) =
        fun x ↦ x ^ 2 * gaussianPDFReal 0 1 (y - x) -
          (2 * g) * (x * gaussianPDFReal 0 1 (y - x)) +
          g ^ 2 * gaussianPDFReal 0 1 (y - x) := by
      ext x; ring
    rw [heq, integral_add h12 (h3.const_mul (g ^ 2)), integral_sub h1 (h2.const_mul (2 * g)),
      integral_const_mul, integral_const_mul]
    rfl
  rw [hN', hD']
  change (∫ x, (x - g) ^ 2 * gaussianPDFReal 0 1 (y - x) ∂μ) / D = _
  rw [hvar]
  rw [hN_eq]
  field_simp
  ring

theorem deriv_gaussianBayesEstimator_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] (y : ℝ) :
    deriv (gaussianBayesEstimator μ) y =
      (∫ x, (x - gaussianBayesEstimator μ y) ^ 2 * gaussianPDFReal 0 1 (y - x) ∂μ) /
        gaussianNoiseDensity μ y :=
  (hasDerivAt_gaussianBayesEstimator μ y).deriv

lemma deriv_gaussianBayesEstimator_nonneg (μ : Measure ℝ) [IsProbabilityMeasure μ] (y : ℝ) :
    0 ≤ deriv (gaussianBayesEstimator μ) y := by
  rw [deriv_gaussianBayesEstimator_eq]
  exact div_nonneg
    (integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (gaussianPDFReal_nonneg 0 1 _))
    (gaussianNoiseDensity_nonneg μ y)

/-- For every Borel probability measure `μ` on `ℝ`, the Gaussian Bayes estimator
`gaussianBayesEstimator μ` is globally nondecreasing (`Monotone`). -/
theorem monotone_gaussianBayesEstimator (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Monotone (gaussianBayesEstimator μ) :=
  monotone_of_deriv_nonneg (differentiable_gaussianBayesEstimator μ)
    (deriv_gaussianBayesEstimator_nonneg μ)

/-- The derivative of `gaussianBayesEstimator μ` vanishes at `y` if and only if `μ` is a point mass
at `gaussianBayesEstimator μ y`. -/
theorem deriv_gaussianBayesEstimator_eq_zero_iff (μ : Measure ℝ) [IsProbabilityMeasure μ] (y : ℝ) :
    deriv (gaussianBayesEstimator μ) y = 0 ↔
      μ = Measure.dirac (gaussianBayesEstimator μ y) := by
  set c := gaussianBayesEstimator μ y
  have hp_pos : 0 < gaussianNoiseDensity μ y := gaussianNoiseDensity_pos μ y
  have hint : Integrable (fun x ↦ (x - c) ^ 2 * gaussianPDFReal 0 1 (y - x)) μ := by
    have heq : (fun x ↦ (x - c) ^ 2 * gaussianPDFReal 0 1 (y - x)) =
        fun x ↦ x ^ 2 * gaussianPDFReal 0 1 (y - x) -
          (2 * c) * (x * gaussianPDFReal 0 1 (y - x)) +
          c ^ 2 * gaussianPDFReal 0 1 (y - x) := by ext x; ring
    rw [heq]
    exact ((integrable_sq_mul_gaussianPDFReal_sub μ y).sub
      ((integrable_mul_gaussianPDFReal_sub μ y).const_mul _)).add
      ((integrable_gaussianPDFReal_sub μ y).const_mul _)
  rw [deriv_gaussianBayesEstimator_eq, div_eq_zero_iff,
    or_iff_left hp_pos.ne',
    integral_eq_zero_iff_of_nonneg
      (fun x ↦ mul_nonneg (sq_nonneg _) (gaussianPDFReal_nonneg 0 1 _)) hint]
  constructor
  · intro hae
    have hae_eq : ∀ᵐ x ∂μ, x = c := by
      filter_upwards [hae] with x hx
      have hpdf : gaussianPDFReal 0 1 (y - x) ≠ 0 :=
        (gaussianPDFReal_pos 0 1 (y - x) one_ne_zero).ne'
      have hsq : (x - c) ^ 2 = 0 := (mul_eq_zero.mp hx).resolve_right hpdf
      linarith [sq_eq_zero_iff.mp hsq]
    have hcompl : μ ({c}ᶜ) = 0 := by
      rw [ae_iff] at hae_eq
      exact hae_eq
    have hsing : μ {c} = 1 := by
      have hsum : μ {c} + μ ({c}ᶜ) = 1 := by
        rw [measure_add_measure_compl (measurableSet_singleton c), measure_univ]
      rw [hcompl, add_zero] at hsum
      exact hsum
    ext s hs
    by_cases hcs : c ∈ s
    · rw [Measure.dirac_apply' _ hs, Set.indicator_of_mem hcs, Pi.one_apply]
      refine le_antisymm (prob_le_one) ?_
      rw [← hsing]
      exact measure_mono (Set.singleton_subset_iff.mpr hcs)
    · rw [Measure.dirac_apply' _ hs, Set.indicator_of_notMem hcs]
      refine le_antisymm ?_ zero_le
      rw [← hcompl]
      exact measure_mono fun x hx hxc ↦ hcs (hxc ▸ hx)
  · intro hdirac
    rw [hdirac]
    have hms : MeasurableSet {x : ℝ | (x - c) ^ 2 * gaussianPDFReal 0 1 (y - x) = (0 : ℝ → ℝ) x} :=
      measurableSet_eq_fun (by fun_prop) measurable_const
    exact (ae_dirac_iff hms).mpr (by simp)

/-- For any non-Dirac probability measure `μ` on `ℝ`, `(gaussianBayesEstimator μ)'(y) > 0` for
every `y : ℝ`. -/
theorem deriv_gaussianBayesEstimator_pos_of_ne_dirac (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ c : ℝ, μ ≠ Measure.dirac c) (y : ℝ) :
    0 < deriv (gaussianBayesEstimator μ) y :=
  lt_of_le_of_ne (deriv_gaussianBayesEstimator_nonneg μ y)
    (fun h0 ↦ hμ _ ((deriv_gaussianBayesEstimator_eq_zero_iff μ y).mp h0.symm))

/-- For any non-Dirac probability measure `μ` on `ℝ`, `gaussianBayesEstimator μ` is strictly
increasing (`StrictMono`). -/
theorem strictMono_gaussianBayesEstimator_of_ne_dirac (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ c : ℝ, μ ≠ Measure.dirac c) :
    StrictMono (gaussianBayesEstimator μ) :=
  strictMono_of_deriv_pos (deriv_gaussianBayesEstimator_pos_of_ne_dirac μ hμ)

/-- For any atomless (`NullSingletonClass`) probability measure `μ` on `ℝ`,
`gaussianBayesEstimator μ` is strictly increasing (`StrictMono`). -/
theorem strictMono_gaussianBayesEstimator_of_nullSingletonClass (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    StrictMono (gaussianBayesEstimator μ) :=
  strictMono_gaussianBayesEstimator_of_ne_dirac μ fun c hc ↦ by
    have h1 : μ {c} = 1 := by rw [hc]; simp
    have h0 : μ {c} = 0 := measure_singleton c
    exact zero_ne_one (h0.symm.trans h1)

/-! #### Universal Growth Bounds on `gaussianBayesEstimator` and Its Derivative -/

/-- Lower bound on `gaussianNoiseDensity μ y` from mass inside `[-R, R]`. -/
lemma gaussianNoiseDensity_ge_of_measure_Icc (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {R c : ℝ} (hc : 0 ≤ c) (hμR : ENNReal.ofReal c ≤ μ (Set.Icc (-R) R)) (y : ℝ) :
    c * (√(2 * π))⁻¹ * rexp (-(|y| + R) ^ 2 / 2) ≤ gaussianNoiseDensity μ y := by
  have hc_le : c ≤ (μ (Set.Icc (-R) R)).toReal := by
    have h := ENNReal.toReal_mono (measure_ne_top μ _) hμR
    rwa [ENNReal.toReal_ofReal hc] at h
  have hlow : ∀ x ∈ Set.Icc (-R) R,
      (√(2 * π))⁻¹ * rexp (-(|y| + R) ^ 2 / 2) ≤ gaussianPDFReal 0 1 (y - x) := by
    intro x hx
    rw [gaussianPDFReal_zero_one_eq]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hxabs : |x| ≤ R := abs_le.mpr hx
    have hsub : |y - x| ≤ |y| + R := (abs_sub y x).trans (by linarith)
    have hsq : (y - x) ^ 2 ≤ (|y| + R) ^ 2 := by
      have : |y - x| ^ 2 ≤ (|y| + R) ^ 2 := by nlinarith [abs_nonneg (y - x), abs_nonneg y]
      simpa [sq_abs] using this
    linarith
  have hset : (μ (Set.Icc (-R) R)).toReal * ((√(2 * π))⁻¹ * rexp (-(|y| + R) ^ 2 / 2)) ≤
      ∫ x in Set.Icc (-R) R, gaussianPDFReal 0 1 (y - x) ∂μ := by
    calc
      (μ (Set.Icc (-R) R)).toReal * ((√(2 * π))⁻¹ * rexp (-(|y| + R) ^ 2 / 2))
        = ∫ _ in Set.Icc (-R) R, ((√(2 * π))⁻¹ * rexp (-(|y| + R) ^ 2 / 2)) ∂μ := by
          simp [Measure.real]
      _ ≤ ∫ x in Set.Icc (-R) R, gaussianPDFReal 0 1 (y - x) ∂μ := by
          refine setIntegral_mono_on (integrableOn_const (measure_ne_top μ _))
            (integrable_gaussianPDFReal_sub μ y).integrableOn measurableSet_Icc hlow
  have htotal : ∫ x in Set.Icc (-R) R, gaussianPDFReal 0 1 (y - x) ∂μ ≤
      gaussianNoiseDensity μ y :=
    setIntegral_le_integral (integrable_gaussianPDFReal_sub μ y)
      (ae_of_all _ fun _ ↦ gaussianPDFReal_nonneg 0 1 _)
  calc
    c * (√(2 * π))⁻¹ * rexp (-(|y| + R) ^ 2 / 2)
      = c * ((√(2 * π))⁻¹ * rexp (-(|y| + R) ^ 2 / 2)) := by ring
    _ ≤ (μ (Set.Icc (-R) R)).toReal * ((√(2 * π))⁻¹ * rexp (-(|y| + R) ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_right hc_le (by positivity)
    _ ≤ gaussianNoiseDensity μ y := hset.trans htotal

/-- **Unconditional linear growth of the Gaussian Bayes estimator** (no moment assumptions):
if `μ (Icc (-R) R) ≥ c > 0`, then for every `y : ℝ`,
`|gaussianBayesEstimator μ y| ≤ (2 + 2 / c) * |y| + (R + (R + 1) / c)`. -/
theorem abs_gaussianBayesEstimator_le_of_measure_Icc_pos (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {R c : ℝ} (hR : 0 ≤ R) (hc : 0 < c) (hμR : ENNReal.ofReal c ≤ μ (Set.Icc (-R) R)) (y : ℝ) :
    |gaussianBayesEstimator μ y| ≤ (2 + 2 / c) * |y| + (R + (R + 1) / c) := by
  set p := gaussianNoiseDensity μ y
  have hp_pos : 0 < p := gaussianNoiseDensity_pos μ y
  have hp_low : c * (√(2 * π))⁻¹ * rexp (-(|y| + R) ^ 2 / 2) ≤ p :=
    gaussianNoiseDensity_ge_of_measure_Icc μ hc.le hμR y
  set M : ℝ := 2 * |y| + R
  have hM_nonneg : 0 ≤ M := by positivity
  have hpt : ∀ x : ℝ, |x| * gaussianPDFReal 0 1 (y - x) ≤
      M * gaussianPDFReal 0 1 (y - x) + ((M + 1) / c) * p := by
    intro x
    by_cases hx : |x| ≤ M
    · have h1 : |x| * gaussianPDFReal 0 1 (y - x) ≤ M * gaussianPDFReal 0 1 (y - x) :=
        mul_le_mul_of_nonneg_right hx (gaussianPDFReal_nonneg 0 1 _)
      have h2 : 0 ≤ ((M + 1) / c) * p := by positivity
      linarith
    · push Not at hx
      set t : ℝ := |x| - M
      have ht_pos : 0 < t := by linarith
      have hsub : |y| + R + t ≤ |y - x| := by
        have := abs_sub_abs_le_abs_sub x y
        rw [abs_sub_comm] at this
        linarith
      have hsq : (|y| + R) ^ 2 + t ^ 2 ≤ (y - x) ^ 2 := by
        have hsq1 : (|y| + R + t) ^ 2 ≤ |y - x| ^ 2 := by
          nlinarith [abs_nonneg y, abs_nonneg (y - x)]
        rw [sq_abs] at hsq1
        nlinarith [abs_nonneg y]
      have hpdf_le : gaussianPDFReal 0 1 (y - x) ≤ (p / c) * rexp (-t ^ 2 / 2) := by
        rw [gaussianPDFReal_zero_one_eq]
        have hexp : rexp (-(y - x) ^ 2 / 2) ≤ rexp (-(|y| + R) ^ 2 / 2) * rexp (-t ^ 2 / 2) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith)
        have hpc : (√(2 * π))⁻¹ * rexp (-(|y| + R) ^ 2 / 2) ≤ p / c := by
          rw [le_div_iff₀ hc]
          linarith
        calc
          (√(2 * π))⁻¹ * rexp (-(y - x) ^ 2 / 2)
            ≤ (√(2 * π))⁻¹ * (rexp (-(|y| + R) ^ 2 / 2) * rexp (-t ^ 2 / 2)) :=
              mul_le_mul_of_nonneg_left hexp (by positivity)
          _ = ((√(2 * π))⁻¹ * rexp (-(|y| + R) ^ 2 / 2)) * rexp (-t ^ 2 / 2) := by ring
          _ ≤ (p / c) * rexp (-t ^ 2 / 2) := mul_le_mul_of_nonneg_right hpc (Real.exp_nonneg _)
      have hte : t * rexp (-t ^ 2 / 2) ≤ 1 := by
        have h1 : t ≤ rexp (t ^ 2 / 2) := by
          have : t ≤ t ^ 2 / 2 + 1 := by nlinarith [sq_nonneg (t - 1)]
          exact this.trans (Real.add_one_le_exp (t ^ 2 / 2))
        calc
          t * rexp (-t ^ 2 / 2) ≤ rexp (t ^ 2 / 2) * rexp (-t ^ 2 / 2) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
          _ = rexp (t ^ 2 / 2 + -t ^ 2 / 2) := (Real.exp_add _ _).symm
          _ = 1 := by simp [show t ^ 2 / 2 + -t ^ 2 / 2 = 0 by ring]
      have he1 : rexp (-t ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hx_eq : |x| = M + t := by linarith
      have hbound2 : |x| * gaussianPDFReal 0 1 (y - x) ≤ ((M + 1) / c) * p := by
        calc
          |x| * gaussianPDFReal 0 1 (y - x)
            ≤ (M + t) * ((p / c) * rexp (-t ^ 2 / 2)) := by
              rw [hx_eq]
              exact mul_le_mul_of_nonneg_left hpdf_le (by positivity)
          _ = (p / c) * (M * rexp (-t ^ 2 / 2) + t * rexp (-t ^ 2 / 2)) := by ring
          _ ≤ (p / c) * (M * 1 + 1) :=
              mul_le_mul_of_nonneg_left
                (add_le_add (mul_le_mul_of_nonneg_left he1 hM_nonneg) hte) (by positivity)
          _ = ((M + 1) / c) * p := by ring
      have h1 : 0 ≤ M * gaussianPDFReal 0 1 (y - x) :=
        mul_nonneg hM_nonneg (gaussianPDFReal_nonneg 0 1 _)
      linarith
  have hint_abs : Integrable (fun x ↦ |x| * gaussianPDFReal 0 1 (y - x)) μ := by
    simpa [abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 _)] using
      (integrable_mul_gaussianPDFReal_sub μ y).abs
  have hint_rhs : Integrable (fun x ↦ M * gaussianPDFReal 0 1 (y - x) + ((M + 1) / c) * p) μ :=
    ((integrable_gaussianPDFReal_sub μ y).const_mul M).add (integrable_const _)
  have hnum_le : |gaussianBayesNumer μ y| ≤ (M + (M + 1) / c) * p := by
    calc
      |gaussianBayesNumer μ y|
        ≤ ∫ x, |x * gaussianPDFReal 0 1 (y - x)| ∂μ := abs_integral_le_integral_abs
      _ = ∫ x, |x| * gaussianPDFReal 0 1 (y - x) ∂μ := by
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          dsimp only
          rw [abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 _)]
      _ ≤ ∫ x, (M * gaussianPDFReal 0 1 (y - x) + ((M + 1) / c) * p) ∂μ :=
          integral_mono hint_abs hint_rhs hpt
      _ = M * p + ((M + 1) / c) * p := by
          rw [integral_add ((integrable_gaussianPDFReal_sub μ y).const_mul M) (integrable_const _),
            integral_const_mul, integral_const, probReal_univ, one_smul]
          rfl
      _ = (M + (M + 1) / c) * p := by ring
  rw [gaussianBayesEstimator, abs_div, abs_of_pos hp_pos, div_le_iff₀ hp_pos]
  calc
    |gaussianBayesNumer μ y| ≤ (M + (M + 1) / c) * p := hnum_le
    _ = ((2 + 2 / c) * |y| + (R + (R + 1) / c)) * p := by
        dsimp only [M]
        field_simp
        ring

/-- Every Borel probability measure `μ` on `ℝ` puts mass at least `1 / 2` in some compact symmetric
interval `[-R, R]`. -/
lemma exists_measure_Icc_ge_half (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∃ R : ℝ, 0 ≤ R ∧ ENNReal.ofReal (1 / 2) ≤ μ (Set.Icc (-R) R) := by
  have hunion : (⋃ n : ℕ, Set.Icc (-(n : ℝ)) (n : ℝ)) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_Icc, Set.mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_ge |x|
    exact ⟨n, by linarith [neg_abs_le x], (le_abs_self x).trans hn⟩
  have hmono : Monotone fun n : ℕ ↦ Set.Icc (-(n : ℝ)) (n : ℝ) := fun a b hab x hx ↦
    ⟨by linarith [hx.1, (Nat.cast_le (α := ℝ)).mpr hab],
      hx.2.trans ((Nat.cast_le (α := ℝ)).mpr hab)⟩
  have htend : Tendsto (fun n : ℕ ↦ μ (Set.Icc (-(n : ℝ)) (n : ℝ))) atTop (𝓝 1) := by
    have h := tendsto_measure_iUnion_atTop (μ := μ) hmono
    rwa [hunion, measure_univ] at h
  have hlt : ENNReal.ofReal (1 / 2) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
  obtain ⟨n, hn⟩ := (htend.eventually (Ioi_mem_nhds hlt)).exists
  exact ⟨(n : ℝ), Nat.cast_nonneg n, hn.le⟩

/-- **Unconditional linear growth of `gaussianBayesEstimator μ`:** for EVERY Borel probability
measure `μ` on `ℝ` (with no moment assumptions), there exist `A, B ≥ 0` such that
`|gaussianBayesEstimator μ y| ≤ A * |y| + B` for all `y : ℝ`. -/
theorem exists_linear_bound_gaussianBayesEstimator (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ y : ℝ, |gaussianBayesEstimator μ y| ≤ A * |y| + B := by
  obtain ⟨R, hR, hμR⟩ := exists_measure_Icc_ge_half μ
  refine ⟨6, 3 * R + 2, by norm_num, by positivity, fun y ↦ ?_⟩
  have h := abs_gaussianBayesEstimator_le_of_measure_Icc_pos μ hR (by norm_num : (0 : ℝ) < 1 / 2)
    hμR y
  linarith

/-- **Unconditional quadratic growth of `(gaussianBayesEstimator μ)'`** (no moment assumptions):
if `μ (Icc (-R) R) ≥ c > 0`, then for every `y : ℝ`,
`deriv (gaussianBayesEstimator μ) y ≤ (1 + 2 / c) * (2 * |y| + R) ^ 2 + 4 / c`. -/
theorem deriv_gaussianBayesEstimator_le_of_measure_Icc_pos (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {R c : ℝ} (hR : 0 ≤ R) (hc : 0 < c) (hμR : ENNReal.ofReal c ≤ μ (Set.Icc (-R) R)) (y : ℝ) :
    deriv (gaussianBayesEstimator μ) y ≤ (1 + 2 / c) * (2 * |y| + R) ^ 2 + 4 / c := by
  set p := gaussianNoiseDensity μ y
  have hp_pos : 0 < p := gaussianNoiseDensity_pos μ y
  have hp_low : c * (√(2 * π))⁻¹ * rexp (-(|y| + R) ^ 2 / 2) ≤ p :=
    gaussianNoiseDensity_ge_of_measure_Icc μ hc.le hμR y
  set M : ℝ := 2 * |y| + R
  have hM_nonneg : 0 ≤ M := by positivity
  -- First, bound `deriv g y ≤ (∫ x² φ(y - x) ∂μ) / p`
  have hderiv_le_m2 : deriv (gaussianBayesEstimator μ) y ≤
      (∫ x, x ^ 2 * gaussianPDFReal 0 1 (y - x) ∂μ) / p := by
    rw [deriv_gaussianBayesEstimator_eq]
    refine div_le_div_of_nonneg_right ?_ hp_pos.le
    set g := gaussianBayesEstimator μ y
    have h1 := integrable_sq_mul_gaussianPDFReal_sub μ y
    have h2 := integrable_mul_gaussianPDFReal_sub μ y
    have h3 := integrable_gaussianPDFReal_sub μ y
    have h12 : Integrable (fun x ↦ x ^ 2 * gaussianPDFReal 0 1 (y - x) -
        (2 * g) * (x * gaussianPDFReal 0 1 (y - x))) μ := h1.sub (h2.const_mul (2 * g))
    have heq : (fun x ↦ (x - g) ^ 2 * gaussianPDFReal 0 1 (y - x)) =
        fun x ↦ x ^ 2 * gaussianPDFReal 0 1 (y - x) -
          (2 * g) * (x * gaussianPDFReal 0 1 (y - x)) +
          g ^ 2 * gaussianPDFReal 0 1 (y - x) := by ext x; ring
    rw [heq, integral_add h12 (h3.const_mul (g ^ 2)), integral_sub h1 (h2.const_mul (2 * g)),
      integral_const_mul, integral_const_mul]
    have hN : ∫ x, x * gaussianPDFReal 0 1 (y - x) ∂μ = g * p :=
      (div_mul_cancel₀ (gaussianBayesNumer μ y) hp_pos.ne').symm
    have hD : ∫ x, gaussianPDFReal 0 1 (y - x) ∂μ = p := rfl
    rw [hN, hD]
    nlinarith [sq_nonneg g]
  have hpt : ∀ x : ℝ, x ^ 2 * gaussianPDFReal 0 1 (y - x) ≤
      M ^ 2 * gaussianPDFReal 0 1 (y - x) + ((2 * M ^ 2 + 4) / c) * p := by
    intro x
    by_cases hx : |x| ≤ M
    · have hsq : x ^ 2 ≤ M ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
      have h1 : x ^ 2 * gaussianPDFReal 0 1 (y - x) ≤ M ^ 2 * gaussianPDFReal 0 1 (y - x) :=
        mul_le_mul_of_nonneg_right hsq (gaussianPDFReal_nonneg 0 1 _)
      have h2 : 0 ≤ ((2 * M ^ 2 + 4) / c) * p := by positivity
      linarith
    · push Not at hx
      set t : ℝ := |x| - M
      have ht_pos : 0 < t := by linarith
      have hsub : |y| + R + t ≤ |y - x| := by
        have := abs_sub_abs_le_abs_sub x y
        rw [abs_sub_comm] at this
        linarith
      have hsq : (|y| + R) ^ 2 + t ^ 2 ≤ (y - x) ^ 2 := by
        have hsq1 : (|y| + R + t) ^ 2 ≤ |y - x| ^ 2 := by
          nlinarith [abs_nonneg y, abs_nonneg (y - x)]
        rw [sq_abs] at hsq1
        nlinarith [abs_nonneg y]
      have hpdf_le : gaussianPDFReal 0 1 (y - x) ≤ (p / c) * rexp (-t ^ 2 / 2) := by
        rw [gaussianPDFReal_zero_one_eq]
        have hexp : rexp (-(y - x) ^ 2 / 2) ≤ rexp (-(|y| + R) ^ 2 / 2) * rexp (-t ^ 2 / 2) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith)
        have hpc : (√(2 * π))⁻¹ * rexp (-(|y| + R) ^ 2 / 2) ≤ p / c := by
          rw [le_div_iff₀ hc]
          linarith
        calc
          (√(2 * π))⁻¹ * rexp (-(y - x) ^ 2 / 2)
            ≤ (√(2 * π))⁻¹ * (rexp (-(|y| + R) ^ 2 / 2) * rexp (-t ^ 2 / 2)) :=
              mul_le_mul_of_nonneg_left hexp (by positivity)
          _ = ((√(2 * π))⁻¹ * rexp (-(|y| + R) ^ 2 / 2)) * rexp (-t ^ 2 / 2) := by ring
          _ ≤ (p / c) * rexp (-t ^ 2 / 2) := mul_le_mul_of_nonneg_right hpc (Real.exp_nonneg _)
      have ht2e : t ^ 2 * rexp (-t ^ 2 / 2) ≤ 2 := by
        have h1 : t ^ 2 / 2 ≤ rexp (t ^ 2 / 2) := by linarith [Real.add_one_le_exp (t ^ 2 / 2)]
        have h2 : (t ^ 2 / 2) * rexp (-t ^ 2 / 2) ≤ 1 := by
          calc
            (t ^ 2 / 2) * rexp (-t ^ 2 / 2) ≤ rexp (t ^ 2 / 2) * rexp (-t ^ 2 / 2) :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
            _ = rexp (t ^ 2 / 2 + -t ^ 2 / 2) := (Real.exp_add _ _).symm
            _ = 1 := by simp [show t ^ 2 / 2 + -t ^ 2 / 2 = 0 by ring]
        linarith
      have he1 : rexp (-t ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hx2_le : x ^ 2 ≤ 2 * M ^ 2 + 2 * t ^ 2 := by
        have : |x| = M + t := by linarith
        nlinarith [sq_abs x, sq_nonneg (M - t)]
      have hbound2 : x ^ 2 * gaussianPDFReal 0 1 (y - x) ≤ ((2 * M ^ 2 + 4) / c) * p := by
        calc
          x ^ 2 * gaussianPDFReal 0 1 (y - x)
            ≤ (2 * M ^ 2 + 2 * t ^ 2) * ((p / c) * rexp (-t ^ 2 / 2)) :=
              mul_le_mul hx2_le hpdf_le (gaussianPDFReal_nonneg 0 1 _) (by positivity)
          _ = (p / c) * (2 * M ^ 2 * rexp (-t ^ 2 / 2) + 2 * (t ^ 2 * rexp (-t ^ 2 / 2))) := by ring
          _ ≤ (p / c) * (2 * M ^ 2 * 1 + 2 * 2) :=
              mul_le_mul_of_nonneg_left
                (add_le_add (mul_le_mul_of_nonneg_left he1 (by positivity))
                  (mul_le_mul_of_nonneg_left ht2e (by norm_num))) (by positivity)
          _ = ((2 * M ^ 2 + 4) / c) * p := by ring
      have h1 : 0 ≤ M ^ 2 * gaussianPDFReal 0 1 (y - x) :=
        mul_nonneg (sq_nonneg M) (gaussianPDFReal_nonneg 0 1 _)
      linarith
  have hm2_le : ∫ x, x ^ 2 * gaussianPDFReal 0 1 (y - x) ∂μ ≤
      (M ^ 2 + (2 * M ^ 2 + 4) / c) * p := by
    calc
      ∫ x, x ^ 2 * gaussianPDFReal 0 1 (y - x) ∂μ
        ≤ ∫ x, (M ^ 2 * gaussianPDFReal 0 1 (y - x) + ((2 * M ^ 2 + 4) / c) * p) ∂μ :=
          integral_mono (integrable_sq_mul_gaussianPDFReal_sub μ y)
            (((integrable_gaussianPDFReal_sub μ y).const_mul (M ^ 2)).add (integrable_const _)) hpt
      _ = M ^ 2 * p + ((2 * M ^ 2 + 4) / c) * p := by
          rw [integral_add ((integrable_gaussianPDFReal_sub μ y).const_mul (M ^ 2))
            (integrable_const _), integral_const_mul, integral_const, probReal_univ, one_smul]
          rfl
      _ = (M ^ 2 + (2 * M ^ 2 + 4) / c) * p := by ring
  refine hderiv_le_m2.trans ?_
  rw [div_le_iff₀ hp_pos]
  calc
    ∫ x, x ^ 2 * gaussianPDFReal 0 1 (y - x) ∂μ ≤ (M ^ 2 + (2 * M ^ 2 + 4) / c) * p := hm2_le
    _ = ((1 + 2 / c) * M ^ 2 + 4 / c) * p := by field_simp; ring

/-- **Unconditional quadratic growth of `(gaussianBayesEstimator μ)'`:** for EVERY Borel
probability measure `μ` on `ℝ`, there exist `A, B ≥ 0` such that
`deriv (gaussianBayesEstimator μ) y ≤ A * y ^ 2 + B` for all `y : ℝ`. -/
theorem exists_quadratic_bound_deriv_gaussianBayesEstimator (μ : Measure ℝ)
    [IsProbabilityMeasure μ] :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ y : ℝ, deriv (gaussianBayesEstimator μ) y ≤ A * y ^ 2 + B := by
  obtain ⟨R, hR, hμR⟩ := exists_measure_Icc_ge_half μ
  refine ⟨40, 10 * R ^ 2 + 8, by norm_num, by positivity, fun y ↦ ?_⟩
  have h := deriv_gaussianBayesEstimator_le_of_measure_Icc_pos μ hR
    (by norm_num : (0 : ℝ) < 1 / 2) hμR y
  have hsq : (2 * |y| + R) ^ 2 ≤ 8 * y ^ 2 + 2 * R ^ 2 := by
    nlinarith [sq_nonneg (2 * |y| - R), sq_abs y]
  linarith

/-! #### Gaussian Conditional Risk `ψ_g(u) = E[(u - g(u + V))²]` -/

/-- Extended conditional estimation risk `E[(u - g(u + V))²]` in `ℝ≥0∞` under standard Gaussian
noise `V ~ N(0, 1)`. -/
noncomputable def gaussianECondRisk (g : ℝ → ℝ) (u : ℝ) : ℝ≥0∞ :=
  ∫⁻ v, ENNReal.ofReal ((u - g (u + v)) ^ 2) ∂(gaussianReal 0 1)

/-- Real-valued conditional estimation risk `ψ_g(u) = E[(u - g(u + V))²]` under standard Gaussian
noise `V ~ N(0, 1)`. -/
noncomputable def gaussianCondRisk (g : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ v, (u - g (u + v)) ^ 2 ∂(gaussianReal 0 1)

lemma gaussianCondRisk_nonneg (g : ℝ → ℝ) (u : ℝ) : 0 ≤ gaussianCondRisk g u :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Exact conditional Gaussian risk of an affine estimator `g(y) = c * y + d`:
`E[(u - (c * (u + V) + d))²] = ((1 - c) * u - d)² + c²`. -/
theorem gaussianCondRisk_affine (c d u : ℝ) :
    gaussianCondRisk (fun y ↦ c * y + d) u = ((1 - c) * u - d) ^ 2 + c ^ 2 := by
  unfold gaussianCondRisk
  have hV : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have h1 : Integrable (fun _ : ℝ ↦ ((1 - c) * u - d) ^ 2) (gaussianReal 0 1) :=
    integrable_const _
  have h2 : Integrable (fun v : ℝ ↦ (-2 * c * ((1 - c) * u - d)) * v) (gaussianReal 0 1) :=
    (hV.integrable one_le_two).const_mul _
  have h3 : Integrable (fun v : ℝ ↦ c ^ 2 * v ^ 2) (gaussianReal 0 1) :=
    hV.integrable_sq.const_mul _
  have h12 : Integrable
      (fun v : ℝ ↦ ((1 - c) * u - d) ^ 2 + (-2 * c * ((1 - c) * u - d)) * v) (gaussianReal 0 1) :=
    h1.add h2
  have hexp : (fun v : ℝ ↦ (u - (c * (u + v) + d)) ^ 2) =
      fun v ↦ (((1 - c) * u - d) ^ 2 + (-2 * c * ((1 - c) * u - d)) * v) + c ^ 2 * v ^ 2 := by
    ext v; ring
  have hEv : ∫ v : ℝ, v ∂(gaussianReal 0 1) = 0 := by simp
  have hEv2 : ∫ v : ℝ, v ^ 2 ∂(gaussianReal 0 1) = 1 := by
    have hvar : Var[id; gaussianReal 0 1] = 1 := by simp
    rw [variance_eq_integral measurable_id.aemeasurable] at hvar
    simpa [hEv] using hvar
  rw [hexp, integral_add h12 h3, integral_add h1 h2, integral_const, integral_const_mul,
    integral_const_mul, hEv, hEv2]
  simp

/-- For every measurable `g : ℝ → ℝ` and every `u : ℝ`, `gaussianCondRisk g u` equals
`(gaussianECondRisk g u).toReal`. -/
lemma gaussianCondRisk_eq_toReal_gaussianECondRisk {g : ℝ → ℝ} (hg : Measurable g) (u : ℝ) :
    gaussianCondRisk g u = (gaussianECondRisk g u).toReal :=
  integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
    ((measurable_const.sub (hg.comp (measurable_const.add measurable_id))).pow_const
      2).aestronglyMeasurable

private lemma ae_add_left_gaussianReal_of_ae_volume {P : ℝ → Prop} (h : ∀ᵐ y ∂volume, P y) (u : ℝ) :
    ∀ᵐ v ∂(gaussianReal 0 1), P (u + v) :=
  (gaussianReal_absolutelyContinuous 0 one_ne_zero)
    ((measurePreserving_add_left volume u).quasiMeasurePreserving.ae h)

/-- `gaussianECondRisk g` depends on `g` only up to Lebesgue-a.e. equality. -/
theorem gaussianECondRisk_congr_ae {g₁ g₂ : ℝ → ℝ} (h : g₁ =ᵐ[volume] g₂) (u : ℝ) :
    gaussianECondRisk g₁ u = gaussianECondRisk g₂ u := by
  refine lintegral_congr_ae ?_
  filter_upwards [ae_add_left_gaussianReal_of_ae_volume h u] with v hv
  simp [hv]

/-- `gaussianCondRisk g` depends on `g` only up to Lebesgue-a.e. equality. -/
theorem gaussianCondRisk_congr_ae {g₁ g₂ : ℝ → ℝ} (h : g₁ =ᵐ[volume] g₂) (u : ℝ) :
    gaussianCondRisk g₁ u = gaussianCondRisk g₂ u := by
  refine integral_congr_ae ?_
  filter_upwards [ae_add_left_gaussianReal_of_ae_volume h u] with v hv
  simp [hv]

private lemma nonneg_of_ae_linear_bound {g : ℝ → ℝ} {A B : ℝ} (hA : 0 ≤ A)
    (hbound : ∀ᵐ y ∂volume, |g y| ≤ A * |y| + B) : 0 ≤ B := by
  by_contra hneg
  push Not at hneg
  set ε : ℝ := (-B) / (A + 1)
  have hε_pos : 0 < ε := div_pos (neg_pos.mpr hneg) (by linarith)
  have hvol : volume (Set.Ioo (-ε) ε) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hnot : ¬ volume (Set.Ioo (-ε) ε ∩ {y : ℝ | |g y| ≤ A * |y| + B}) = 0 := by
    intro h0
    have hsub : Set.Ioo (-ε) ε ⊆
        (Set.Ioo (-ε) ε ∩ {y : ℝ | |g y| ≤ A * |y| + B}) ∪ {y : ℝ | ¬ |g y| ≤ A * |y| + B} := by
      intro y hy
      by_cases h : |g y| ≤ A * |y| + B
      · exact Or.inl ⟨hy, h⟩
      · exact Or.inr h
    have hle : volume (Set.Ioo (-ε) ε) ≤ 0 := by
      calc
        volume (Set.Ioo (-ε) ε)
          ≤ volume (Set.Ioo (-ε) ε ∩ {y : ℝ | |g y| ≤ A * |y| + B}) +
              volume {y : ℝ | ¬ |g y| ≤ A * |y| + B} :=
            (measure_mono hsub).trans (measure_union_le _ _)
        _ = 0 + 0 := by rw [h0, ae_iff.mp hbound]
        _ = 0 := add_zero 0
    exact hvol (le_antisymm hle zero_le)
  obtain ⟨y, hy_mem, hy_bd⟩ := nonempty_of_measure_ne_zero hnot
  change |g y| ≤ A * |y| + B at hy_bd
  have hy_abs : |y| < ε := abs_lt.mpr hy_mem
  have hlt : A * |y| + B < 0 := by
    have h1 : A * |y| ≤ A * ε := mul_le_mul_of_nonneg_left hy_abs.le hA
    have h2 : A * ε + B = B / (A + 1) := by
      dsimp only [ε]
      have hA1 : A + 1 ≠ 0 := by linarith
      field_simp
      ring
    have h3 : B / (A + 1) < 0 := div_neg_of_neg_of_pos hneg (by linarith)
    linarith
  linarith [abs_nonneg (g y)]

lemma integrable_sq_sub_comp_add_of_ae_linear_bound {g : ℝ → ℝ} (hg : Measurable g)
    {A B : ℝ} (hA : 0 ≤ A) (hbound : ∀ᵐ y ∂volume, |g y| ≤ A * |y| + B) (u : ℝ) :
    Integrable (fun v : ℝ ↦ (u - g (u + v)) ^ 2) (gaussianReal 0 1) := by
  have hV2 : Integrable (fun v : ℝ ↦ v ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have hdom : Integrable (fun v : ℝ ↦
      2 * (A + 1) ^ 2 * u ^ 2 + 4 * A ^ 2 * v ^ 2 + 4 * B ^ 2) (gaussianReal 0 1) :=
    ((integrable_const _).add (hV2.const_mul _)).add (integrable_const _)
  have hmeas : AEStronglyMeasurable (fun v : ℝ ↦ (u - g (u + v)) ^ 2) (gaussianReal 0 1) :=
    ((measurable_const.sub (hg.comp (measurable_const.add measurable_id))).pow_const
      2).aestronglyMeasurable
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_add_left_gaussianReal_of_ae_volume hbound u] with v hv
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h1 : |u - g (u + v)| ≤ (A + 1) * |u| + (A * |v| + B) := by
    calc
      |u - g (u + v)| ≤ |u| + |g (u + v)| := abs_sub _ _
      _ ≤ |u| + (A * |u + v| + B) := by linarith
      _ ≤ |u| + (A * (|u| + |v|) + B) := by
          gcongr
          exact abs_add_le u v
      _ = (A + 1) * |u| + (A * |v| + B) := by ring
  have h2 : (u - g (u + v)) ^ 2 ≤ 2 * ((A + 1) * |u|) ^ 2 + 2 * (A * |v| + B) ^ 2 := by
    have hsq : (u - g (u + v)) ^ 2 ≤ ((A + 1) * |u| + (A * |v| + B)) ^ 2 := by
      have : |u - g (u + v)| ^ 2 ≤ ((A + 1) * |u| + (A * |v| + B)) ^ 2 := by
        nlinarith [abs_nonneg (u - g (u + v)), abs_nonneg u, abs_nonneg v]
      simpa [sq_abs] using this
    nlinarith [sq_nonneg ((A + 1) * |u| - (A * |v| + B))]
  have h3 : (A * |v| + B) ^ 2 ≤ 2 * A ^ 2 * v ^ 2 + 2 * B ^ 2 := by
    nlinarith [sq_nonneg (A * |v| - B), sq_abs v]
  have h4 : ((A + 1) * |u|) ^ 2 = (A + 1) ^ 2 * u ^ 2 := by rw [mul_pow, sq_abs]
  linarith

lemma integrable_sq_sub_comp_add_of_linear_bound {g : ℝ → ℝ} (hg : Measurable g)
    {A B : ℝ} (hA : 0 ≤ A) (hbound : ∀ y : ℝ, |g y| ≤ A * |y| + B) (u : ℝ) :
    Integrable (fun v : ℝ ↦ (u - g (u + v)) ^ 2) (gaussianReal 0 1) :=
  integrable_sq_sub_comp_add_of_ae_linear_bound hg hA (ae_of_all _ hbound) u

lemma gaussianECondRisk_eq_ofReal_of_ae_linear_bound {g : ℝ → ℝ} (hg : Measurable g)
    {A B : ℝ} (hA : 0 ≤ A) (hbound : ∀ᵐ y ∂volume, |g y| ≤ A * |y| + B) (u : ℝ) :
    gaussianECondRisk g u = ENNReal.ofReal (gaussianCondRisk g u) :=
  (ofReal_integral_eq_lintegral_ofReal
    (integrable_sq_sub_comp_add_of_ae_linear_bound hg hA hbound u)
    (ae_of_all _ fun _ ↦ sq_nonneg _)).symm

lemma gaussianECondRisk_eq_ofReal_of_linear_bound {g : ℝ → ℝ} (hg : Measurable g)
    {A B : ℝ} (hA : 0 ≤ A) (hbound : ∀ y : ℝ, |g y| ≤ A * |y| + B) (u : ℝ) :
    gaussianECondRisk g u = ENNReal.ofReal (gaussianCondRisk g u) :=
  gaussianECondRisk_eq_ofReal_of_ae_linear_bound hg hA (ae_of_all _ hbound) u

/-- Quadratic upper bound on `gaussianCondRisk g u` for any Lebesgue-a.e. linearly bounded `g`. -/
theorem gaussianCondRisk_le_of_ae_linear_bound {g : ℝ → ℝ} (hg : Measurable g)
    {A B : ℝ} (hA : 0 ≤ A) (hbound : ∀ᵐ y ∂volume, |g y| ≤ A * |y| + B) (u : ℝ) :
    gaussianCondRisk g u ≤ 2 * (A + 1) ^ 2 * u ^ 2 + 4 * A ^ 2 + 4 * B ^ 2 := by
  have hV2 : Integrable (fun v : ℝ ↦ v ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have hdom : Integrable (fun v : ℝ ↦
      2 * (A + 1) ^ 2 * u ^ 2 + 4 * A ^ 2 * v ^ 2 + 4 * B ^ 2) (gaussianReal 0 1) :=
    ((integrable_const _).add (hV2.const_mul _)).add (integrable_const _)
  have hEV2 : ∫ v : ℝ, v ^ 2 ∂(gaussianReal 0 1) = 1 := by
    have hvar := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id.aemeasurable] at hvar
    simpa [integral_id_gaussianReal] using hvar
  calc
    gaussianCondRisk g u
      ≤ ∫ v : ℝ, (2 * (A + 1) ^ 2 * u ^ 2 + 4 * A ^ 2 * v ^ 2 + 4 * B ^ 2) ∂(gaussianReal 0 1) := by
        refine integral_mono_ae (integrable_sq_sub_comp_add_of_ae_linear_bound hg hA hbound u) hdom
          ?_
        filter_upwards [ae_add_left_gaussianReal_of_ae_volume hbound u] with v hv
        have h1 : |u - g (u + v)| ≤ (A + 1) * |u| + (A * |v| + B) := by
          calc
            |u - g (u + v)| ≤ |u| + |g (u + v)| := abs_sub _ _
            _ ≤ |u| + (A * |u + v| + B) := by linarith
            _ ≤ |u| + (A * (|u| + |v|) + B) := by
                gcongr
                exact abs_add_le u v
            _ = (A + 1) * |u| + (A * |v| + B) := by ring
        have h2 : (u - g (u + v)) ^ 2 ≤ 2 * ((A + 1) * |u|) ^ 2 + 2 * (A * |v| + B) ^ 2 := by
          have hsq : (u - g (u + v)) ^ 2 ≤ ((A + 1) * |u| + (A * |v| + B)) ^ 2 := by
            have : |u - g (u + v)| ^ 2 ≤ ((A + 1) * |u| + (A * |v| + B)) ^ 2 := by
              nlinarith [abs_nonneg (u - g (u + v)), abs_nonneg u, abs_nonneg v]
            simpa [sq_abs] using this
          nlinarith [sq_nonneg ((A + 1) * |u| - (A * |v| + B))]
        have h3 : (A * |v| + B) ^ 2 ≤ 2 * A ^ 2 * v ^ 2 + 2 * B ^ 2 := by
          nlinarith [sq_nonneg (A * |v| - B), sq_abs v]
        have h4 : ((A + 1) * |u|) ^ 2 = (A + 1) ^ 2 * u ^ 2 := by rw [mul_pow, sq_abs]
        linarith
    _ = 2 * (A + 1) ^ 2 * u ^ 2 + 4 * A ^ 2 + 4 * B ^ 2 := by
        have h12 : Integrable (fun v : ℝ ↦ 2 * (A + 1) ^ 2 * u ^ 2 + 4 * A ^ 2 * v ^ 2)
            (gaussianReal 0 1) := (integrable_const _).add (hV2.const_mul _)
        rw [integral_add h12 (integrable_const _),
          integral_add (integrable_const _) (hV2.const_mul _),
          integral_const, integral_const, integral_const_mul, hEV2]
        simp

/-- Quadratic upper bound on `gaussianCondRisk g u` for any linearly bounded `g`. -/
theorem gaussianCondRisk_le_of_linear_bound {g : ℝ → ℝ} (hg : Measurable g)
    {A B : ℝ} (hA : 0 ≤ A) (hbound : ∀ y : ℝ, |g y| ≤ A * |y| + B) (u : ℝ) :
    gaussianCondRisk g u ≤ 2 * (A + 1) ^ 2 * u ^ 2 + 4 * A ^ 2 + 4 * B ^ 2 :=
  gaussianCondRisk_le_of_ae_linear_bound hg hA (ae_of_all _ hbound) u

private lemma integrable_quad_mul_exp_sub_sq_div_two (C₀ C₂ : ℝ) (hC₀ : 0 ≤ C₀) (hC₂ : 0 ≤ C₂)
    (r : ℝ) :
    Integrable (fun y : ℝ ↦ (C₀ + C₂ * y ^ 2) * rexp (r * |y| - y ^ 2 / 2)) volume := by
  have hgauss : Integrable (fun y : ℝ ↦ rexp (-(1 / 8 : ℝ) * y ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num)
  refine (hgauss.const_mul ((C₀ + 8 * C₂) * rexp (r ^ 2))).mono' (by fun_prop)
    (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hcomp : r * |y| - y ^ 2 / 4 ≤ r ^ 2 := by
    nlinarith [sq_nonneg (|y| / 2 - r), sq_abs y]
  have hy2 : y ^ 2 * rexp (-y ^ 2 / 8) ≤ 8 := by
    have h1 : y ^ 2 / 8 ≤ rexp (y ^ 2 / 8) := by linarith [Real.add_one_le_exp (y ^ 2 / 8)]
    have h2 : (y ^ 2 / 8) * rexp (-y ^ 2 / 8) ≤ 1 := by
      calc
        (y ^ 2 / 8) * rexp (-y ^ 2 / 8) ≤ rexp (y ^ 2 / 8) * rexp (-y ^ 2 / 8) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
        _ = rexp (y ^ 2 / 8 + -y ^ 2 / 8) := (Real.exp_add _ _).symm
        _ = 1 := by simp [show y ^ 2 / 8 + -y ^ 2 / 8 = 0 by ring]
    linarith
  have he1 : rexp (-y ^ 2 / 8) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hsplit : rexp (r * |y| - y ^ 2 / 2) =
      rexp (r * |y| - y ^ 2 / 4) * rexp (-y ^ 2 / 8) * rexp (-(1 / 8 : ℝ) * y ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  rw [hsplit]
  calc
    (C₀ + C₂ * y ^ 2) * (rexp (r * |y| - y ^ 2 / 4) * rexp (-y ^ 2 / 8) *
        rexp (-(1 / 8 : ℝ) * y ^ 2))
      = rexp (r * |y| - y ^ 2 / 4) *
          (C₀ * rexp (-y ^ 2 / 8) + C₂ * (y ^ 2 * rexp (-y ^ 2 / 8))) *
          rexp (-(1 / 8 : ℝ) * y ^ 2) := by ring
    _ ≤ rexp (r ^ 2) * (C₀ * 1 + C₂ * 8) * rexp (-(1 / 8 : ℝ) * y ^ 2) := by
        gcongr
    _ = ((C₀ + 8 * C₂) * rexp (r ^ 2)) * rexp (-(1 / 8 : ℝ) * y ^ 2) := by ring

/-- Expanded Gaussian-convolution formula for `gaussianCondRisk g u` when `g` has Lebesgue-a.e.
linear growth. -/
theorem gaussianCondRisk_eq_expand_of_ae_linear_bound {g : ℝ → ℝ} (hg : Measurable g)
    {A B : ℝ} (hA : 0 ≤ A) (hbound : ∀ᵐ y ∂volume, |g y| ≤ A * |y| + B) (u : ℝ) :
    gaussianCondRisk g u =
      u ^ 2 - 2 * u * (∫ y, g y * gaussianPDFReal 0 1 (y - u)) +
        ∫ y, (g y) ^ 2 * gaussianPDFReal 0 1 (y - u) := by
  have hB : 0 ≤ B := nonneg_of_ae_linear_bound hA hbound
  have hint0 : Integrable (fun y : ℝ ↦ gaussianPDFReal 0 1 (y - u)) volume :=
    (integrable_gaussianPDFReal 0 1).comp_sub_right u
  have hint_g : Integrable (fun y : ℝ ↦ g y * gaussianPDFReal 0 1 (y - u)) volume := by
    have hdom := (integrable_quad_mul_exp_sub_sq_div_two (A + B) A (by positivity) hA |u|).const_mul
      ((√(2 * π))⁻¹ * rexp (-u ^ 2 / 2))
    refine hdom.mono' (hg.mul ((continuous_gaussianPDFReal_zero_one.measurable).comp
      (measurable_id.sub measurable_const))).aestronglyMeasurable ?_
    filter_upwards [hbound] with y hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 _),
      gaussianPDFReal_zero_one_eq]
    have hgy : |g y| ≤ (A + B) + A * y ^ 2 := by
      have : |y| ≤ 1 + y ^ 2 := by nlinarith [sq_nonneg (|y| - 1), sq_abs y]
      linarith [hy, mul_le_mul_of_nonneg_left this hA]
    have hexp : rexp (-(y - u) ^ 2 / 2) ≤ rexp (-u ^ 2 / 2) * rexp (|u| * |y| - y ^ 2 / 2) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have huy : u * y ≤ |u| * |y| := by
        calc u * y ≤ |u * y| := le_abs_self _
          _ = |u| * |y| := abs_mul u y
      linarith
    calc
      |g y| * ((√(2 * π))⁻¹ * rexp (-(y - u) ^ 2 / 2))
        ≤ ((A + B) + A * y ^ 2) * ((√(2 * π))⁻¹ *
            (rexp (-u ^ 2 / 2) * rexp (|u| * |y| - y ^ 2 / 2))) := by
          gcongr
      _ = ((√(2 * π))⁻¹ * rexp (-u ^ 2 / 2)) *
            (((A + B) + A * y ^ 2) * rexp (|u| * |y| - y ^ 2 / 2)) := by ring
  have hint_g2 : Integrable (fun y : ℝ ↦ (g y) ^ 2 * gaussianPDFReal 0 1 (y - u)) volume := by
    have hdom := (integrable_quad_mul_exp_sub_sq_div_two (2 * B ^ 2) (2 * A ^ 2)
      (by positivity) (by positivity) |u|).const_mul ((√(2 * π))⁻¹ * rexp (-u ^ 2 / 2))
    refine hdom.mono' ((hg.pow_const 2).mul ((continuous_gaussianPDFReal_zero_one.measurable).comp
      (measurable_id.sub measurable_const))).aestronglyMeasurable ?_
    filter_upwards [hbound] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (gaussianPDFReal_nonneg 0 1 _)),
      gaussianPDFReal_zero_one_eq]
    have hg2 : (g y) ^ 2 ≤ 2 * B ^ 2 + 2 * A ^ 2 * y ^ 2 := by
      have h1 : (g y) ^ 2 ≤ (A * |y| + B) ^ 2 := by
        nlinarith [sq_abs (g y), abs_nonneg (g y), abs_nonneg y]
      nlinarith [sq_nonneg (A * |y| - B), sq_abs y]
    have hexp : rexp (-(y - u) ^ 2 / 2) ≤ rexp (-u ^ 2 / 2) * rexp (|u| * |y| - y ^ 2 / 2) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have huy : u * y ≤ |u| * |y| := by
        calc u * y ≤ |u * y| := le_abs_self _
          _ = |u| * |y| := abs_mul u y
      linarith
    calc
      (g y) ^ 2 * ((√(2 * π))⁻¹ * rexp (-(y - u) ^ 2 / 2))
        ≤ (2 * B ^ 2 + 2 * A ^ 2 * y ^ 2) * ((√(2 * π))⁻¹ *
            (rexp (-u ^ 2 / 2) * rexp (|u| * |y| - y ^ 2 / 2))) := by
          gcongr
      _ = ((√(2 * π))⁻¹ * rexp (-u ^ 2 / 2)) *
            ((2 * B ^ 2 + 2 * A ^ 2 * y ^ 2) * rexp (|u| * |y| - y ^ 2 / 2)) := by ring
  rw [gaussianCondRisk, integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hshift := integral_add_left_eq_self (μ := volume)
    (fun y ↦ gaussianPDFReal 0 1 (y - u) * (u - g y) ^ 2) u
  have hshift' : ∫ v, gaussianPDFReal 0 1 v • (u - g (u + v)) ^ 2 =
      ∫ y, (u - g y) ^ 2 * gaussianPDFReal 0 1 (y - u) := by
    simpa [smul_eq_mul, add_sub_cancel_left, mul_comm] using hshift
  rw [hshift']
  have h12 : Integrable (fun y ↦ u ^ 2 * gaussianPDFReal 0 1 (y - u) -
      (2 * u) * (g y * gaussianPDFReal 0 1 (y - u))) volume :=
    (hint0.const_mul (u ^ 2)).sub (hint_g.const_mul (2 * u))
  have hexp : (fun y ↦ (u - g y) ^ 2 * gaussianPDFReal 0 1 (y - u)) =
      fun y ↦ u ^ 2 * gaussianPDFReal 0 1 (y - u) -
        (2 * u) * (g y * gaussianPDFReal 0 1 (y - u)) +
        (g y) ^ 2 * gaussianPDFReal 0 1 (y - u) := by ext y; ring
  rw [hexp, integral_add h12 hint_g2, integral_sub (hint0.const_mul (u ^ 2))
    (hint_g.const_mul (2 * u)),
    integral_const_mul, integral_const_mul,
    integral_sub_right_eq_self (gaussianPDFReal 0 1) u,
    integral_gaussianPDFReal_eq_one 0 one_ne_zero, mul_one]

/-- Expanded Gaussian-convolution formula for `gaussianCondRisk g u` when `g` has linear growth. -/
theorem gaussianCondRisk_eq_expand {g : ℝ → ℝ} (hg : Measurable g)
    {A B : ℝ} (hA : 0 ≤ A) (hbound : ∀ y : ℝ, |g y| ≤ A * |y| + B) (u : ℝ) :
    gaussianCondRisk g u =
      u ^ 2 - 2 * u * (∫ y, g y * gaussianPDFReal 0 1 (y - u)) +
        ∫ y, (g y) ^ 2 * gaussianPDFReal 0 1 (y - u) :=
  gaussianCondRisk_eq_expand_of_ae_linear_bound hg hA (ae_of_all _ hbound) u

/-- **Real-analyticity of the Gaussian conditional risk:** for any measurable `g : ℝ → ℝ` with
Lebesgue-a.e. linear growth `|g y| ≤ A * |y| + B`, `gaussianCondRisk g` is real-analytic
(`AnalyticOnNhd`) and `C^∞` on `ℝ`. -/
theorem analyticOnNhd_gaussianCondRisk_of_ae_linear_bound {g : ℝ → ℝ} (hg : Measurable g)
    {A B : ℝ} (hA : 0 ≤ A) (hbound : ∀ᵐ y ∂volume, |g y| ≤ A * |y| + B) :
    AnalyticOnNhd ℝ (gaussianCondRisk g) Set.univ := by
  have hB : 0 ≤ B := nonneg_of_ae_linear_bound hA hbound
  have heven : ∀ a b : ℝ, gaussianPDFReal 0 1 (b - a) = gaussianPDFReal 0 1 (a - b) := by
    intro a b
    rw [gaussianPDFReal_zero_one_eq, gaussianPDFReal_zero_one_eq]
    congr 2; ring
  have heq : gaussianCondRisk g = fun u ↦
      u ^ 2 - 2 * u * (∫ y, g y * gaussianPDFReal 0 1 (u - y)) +
        ∫ y, (g y) ^ 2 * gaussianPDFReal 0 1 (u - y) := by
    ext u
    rw [gaussianCondRisk_eq_expand_of_ae_linear_bound hg hA hbound u]
    simp_rw [heven u]
  rw [heq]
  have ha1 : AnalyticOnNhd ℝ (fun u ↦ ∫ y, g y * gaussianPDFReal 0 1 (u - y)) Set.univ := by
    refine analyticOnNhd_integral_mul_gaussianPDFReal volume hg fun r _ ↦ ?_
    refine (integrable_quad_mul_exp_sub_sq_div_two (A + B) A (by positivity) hA r).mono'
      ((continuous_abs.measurable.comp hg).mul (by fun_prop)).aestronglyMeasurable ?_
    filter_upwards [hbound] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hgy : |g y| ≤ (A + B) + A * y ^ 2 := by
      have : |y| ≤ 1 + y ^ 2 := by nlinarith [sq_nonneg (|y| - 1), sq_abs y]
      linarith [hy, mul_le_mul_of_nonneg_left this hA]
    exact mul_le_mul_of_nonneg_right hgy (Real.exp_nonneg _)
  have ha2 : AnalyticOnNhd ℝ (fun u ↦ ∫ y, (g y) ^ 2 * gaussianPDFReal 0 1 (u - y)) Set.univ := by
    refine analyticOnNhd_integral_mul_gaussianPDFReal volume (hg.pow_const 2) fun r _ ↦ ?_
    refine (integrable_quad_mul_exp_sub_sq_div_two (2 * B ^ 2) (2 * A ^ 2)
      (by positivity) (by positivity) r).mono'
      ((continuous_abs.measurable.comp (hg.pow_const 2)).mul (by fun_prop)).aestronglyMeasurable ?_
    filter_upwards [hbound] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg (sq_nonneg _)]
    have hg2 : (g y) ^ 2 ≤ 2 * B ^ 2 + 2 * A ^ 2 * y ^ 2 := by
      have h1 : (g y) ^ 2 ≤ (A * |y| + B) ^ 2 := by
        nlinarith [sq_abs (g y), abs_nonneg (g y), abs_nonneg y]
      nlinarith [sq_nonneg (A * |y| - B), sq_abs y]
    exact mul_le_mul_of_nonneg_right hg2 (Real.exp_nonneg _)
  intro u hu
  exact (((analyticAt_id.pow 2).sub
    ((analyticAt_const.mul analyticAt_id).mul (ha1 u hu))).add (ha2 u hu))

/-- **Real-analyticity of the Gaussian conditional risk:** for any measurable `g : ℝ → ℝ` with
linear growth `|g y| ≤ A * |y| + B`, `gaussianCondRisk g` is real-analytic (`AnalyticOnNhd`) and
`C^∞` on `ℝ`. -/
theorem analyticOnNhd_gaussianCondRisk_of_linear_bound {g : ℝ → ℝ} (hg : Measurable g)
    {A B : ℝ} (hA : 0 ≤ A) (hbound : ∀ y : ℝ, |g y| ≤ A * |y| + B) :
    AnalyticOnNhd ℝ (gaussianCondRisk g) Set.univ :=
  analyticOnNhd_gaussianCondRisk_of_ae_linear_bound hg hA (ae_of_all _ hbound)

/-- For EVERY Borel probability measure `μ` on `ℝ`, the conditional risk
`u ↦ gaussianCondRisk (gaussianBayesEstimator μ) u` is real-analytic everywhere on `ℝ`. -/
theorem analyticOnNhd_gaussianCondRisk_bayesEstimator (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    AnalyticOnNhd ℝ (gaussianCondRisk (gaussianBayesEstimator μ)) Set.univ := by
  obtain ⟨A, B, hA, _, hbound⟩ := exists_linear_bound_gaussianBayesEstimator μ
  exact analyticOnNhd_gaussianCondRisk_of_linear_bound (measurable_gaussianBayesEstimator μ)
    hA hbound

/-- For EVERY Borel probability measure `μ` on `ℝ`, `gaussianCondRisk (gaussianBayesEstimator μ)`
is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_gaussianCondRisk_bayesEstimator (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ContDiff ℝ ⊤ (gaussianCondRisk (gaussianBayesEstimator μ)) :=
  (analyticOnNhd_gaussianCondRisk_bayesEstimator μ).contDiff

/-- Explicit derivative of `gaussianCondRisk g` when `g` is differentiable with linear growth and
quadratically bounded derivative:
`(ψ_g)'(u) = 2 * E[(u - g(u + V)) * (1 - g'(u + V))]`. -/
theorem hasDerivAt_gaussianCondRisk_of_differentiable {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    {A B A' B' : ℝ} (hA : 0 ≤ A) (hA' : 0 ≤ A')
    (hbound : ∀ y : ℝ, |g y| ≤ A * |y| + B)
    (hbound' : ∀ y : ℝ, |deriv g y| ≤ A' * y ^ 2 + B') (u : ℝ) :
    HasDerivAt (gaussianCondRisk g)
      (2 * ∫ v, (u - g (u + v)) * (1 - deriv g (u + v)) ∂(gaussianReal 0 1)) u := by
  have hB : 0 ≤ B := by simpa using (abs_nonneg (g 0)).trans (hbound 0)
  have hB' : 0 ≤ B' := by simpa using (abs_nonneg (deriv g 0)).trans (hbound' 0)
  set U : ℝ := |u| + 1
  have hU : 0 ≤ U := by positivity
  set C₁ : ℝ := (A + 1) * U + B + A
  set C₂ : ℝ := 1 + B' + 2 * A' * U ^ 2 + 2 * A'
  have hC₁ : 0 ≤ C₁ := by positivity
  have hC₂ : 0 ≤ C₂ := by positivity
  have hV4 : Integrable (fun v : ℝ ↦ v ^ 4) (gaussianReal 0 1) := by
    have h4 : MemLp (id : ℝ → ℝ) (4 : ℝ≥0) (gaussianReal 0 1) := memLp_id_gaussianReal 4
    have h := h4.integrable_norm_rpow (by norm_num) (by norm_num)
    refine h.congr (ae_of_all _ fun v ↦ ?_)
    change ‖v‖ ^ ((4 : ℝ≥0∞).toReal) = v ^ 4
    rw [show (4 : ℝ≥0∞).toReal = (4 : ℕ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs,
      show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := gaussianReal 0 1)
    (F := fun t v ↦ (t - g (t + v)) ^ 2)
    (F' := fun t v ↦ 2 * ((t - g (t + v)) * (1 - deriv g (t + v))))
    (bound := fun v ↦ (8 * C₁ * C₂) * (1 + v ^ 4))
    (s := Metric.ball u 1) (x₀ := u)
    (Metric.ball_mem_nhds u zero_lt_one)
    (Eventually.of_forall fun t ↦ (hg.continuous.measurable.comp (measurable_const.add
      measurable_id) |> fun hm ↦ ((measurable_const.sub hm).pow_const 2)).aestronglyMeasurable)
    (integrable_sq_sub_comp_add_of_linear_bound hg.continuous.measurable hA hbound u)
    (by
      have hm1 : Measurable fun v : ℝ ↦ u - g (u + v) :=
        measurable_const.sub (hg.continuous.measurable.comp (measurable_const.add measurable_id))
      have hm2 : Measurable fun v : ℝ ↦ 1 - deriv g (u + v) :=
        measurable_const.sub ((measurable_deriv g).comp (measurable_const.add measurable_id))
      exact (measurable_const.mul (hm1.mul hm2)).aestronglyMeasurable)
    (ae_of_all _ fun v t ht ↦ by
      have ht_le : |t| ≤ U := by
        have hdist : |t - u| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
        linarith [abs_sub_abs_le_abs_sub t u]
      have hf1 : |t - g (t + v)| ≤ C₁ * (1 + |v|) := by
        have h1 : |t - g (t + v)| ≤ |t| + (A * (|t| + |v|) + B) := by
          have hg1 : |g (t + v)| ≤ A * (|t| + |v|) + B :=
            (hbound (t + v)).trans (by gcongr; exact abs_add_le t v)
          exact (abs_sub _ _).trans (by linarith)
        have h2 : |t| + (A * (|t| + |v|) + B) ≤ ((A + 1) * U + B) + A * |v| := by
          nlinarith [abs_nonneg v]
        have h3 : ((A + 1) * U + B) + A * |v| ≤ C₁ * (1 + |v|) := by
          dsimp only [C₁]
          have hnn : 0 ≤ (A + 1) * U + B := by positivity
          nlinarith [abs_nonneg v]
        exact h1.trans (h2.trans h3)
      have hf2 : |1 - deriv g (t + v)| ≤ C₂ * (1 + v ^ 2) := by
        have hsq : (t + v) ^ 2 ≤ 2 * U ^ 2 + 2 * v ^ 2 := by
          have : t ^ 2 ≤ U ^ 2 := by nlinarith [sq_abs t, abs_nonneg t]
          nlinarith [sq_nonneg (t - v)]
        have h1 : |1 - deriv g (t + v)| ≤ 1 + (A' * (t + v) ^ 2 + B') := by
          have hsub := abs_sub (1 : ℝ) (deriv g (t + v))
          rw [abs_one] at hsub
          linarith [hbound' (t + v)]
        have h2 : 1 + (A' * (t + v) ^ 2 + B') ≤ (1 + B' + 2 * A' * U ^ 2) + 2 * A' * v ^ 2 := by
          nlinarith
        have h3 : (1 + B' + 2 * A' * U ^ 2) + 2 * A' * v ^ 2 ≤ C₂ * (1 + v ^ 2) := by
          dsimp only [C₂]
          have hnn : 0 ≤ 1 + B' + 2 * A' * U ^ 2 := by positivity
          nlinarith [sq_nonneg v]
        exact h1.trans (h2.trans h3)
      have hpoly : (1 + |v|) * (1 + v ^ 2) ≤ 4 * (1 + v ^ 4) := by
        have h1 : |v| ≤ 1 + v ^ 4 := by
          rcases le_or_gt |v| 1 with hv | hv
          · linarith [pow_nonneg (sq_nonneg v) 2]
          · have h2 : 1 ≤ |v| ^ 2 := by nlinarith
            have h3 : |v| ≤ |v| ^ 4 := by nlinarith
            have hv4 : |v| ^ 4 = v ^ 4 := by
              rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
            linarith
        have h2 : v ^ 2 ≤ 1 + v ^ 4 := by nlinarith [sq_nonneg (v ^ 2 - 1)]
        have h3 : |v| * v ^ 2 ≤ 1 + v ^ 4 := by
          rcases le_or_gt |v| 1 with hv | hv
          · nlinarith [sq_nonneg v, sq_abs v]
          · have h2' : 0 ≤ |v| ^ 3 := by positivity
            have hlt : |v| ^ 3 ≤ |v| ^ 4 := by
              have : |v| ^ 3 * 1 ≤ |v| ^ 3 * |v| := mul_le_mul_of_nonneg_left hv.le h2'
              simpa [pow_succ] using this
            have hv3 : |v| * v ^ 2 = |v| ^ 3 := by rw [← sq_abs v]; ring
            have hv4 : |v| ^ 4 = v ^ 4 := by
              rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
            linarith
        have hexp : (1 + |v|) * (1 + v ^ 2) = 1 + |v| + v ^ 2 + |v| * v ^ 2 := by ring
        have hv4_nn : 0 ≤ v ^ 4 := by positivity
        linarith
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      calc
        2 * (|t - g (t + v)| * |1 - deriv g (t + v)|)
          ≤ 2 * ((C₁ * (1 + |v|)) * (C₂ * (1 + v ^ 2))) := by gcongr
        _ = 2 * C₁ * C₂ * ((1 + |v|) * (1 + v ^ 2)) := by ring
        _ ≤ 2 * C₁ * C₂ * (4 * (1 + v ^ 4)) := by gcongr
        _ = (8 * C₁ * C₂) * (1 + v ^ 4) := by ring)
    (((integrable_const (1 : ℝ)).add hV4).const_mul (8 * C₁ * C₂))
    (ae_of_all _ fun v t _ ↦ by
      have hg_comp : HasDerivAt (fun s : ℝ ↦ g (s + v)) (deriv g (t + v)) t := by
        have h1 := (hg (t + v)).hasDerivAt.comp t ((hasDerivAt_id t).add_const v)
        simpa [Function.comp_def] using h1
      have hsub : HasDerivAt (fun s : ℝ ↦ s - g (s + v)) (1 - deriv g (t + v)) t :=
        (hasDerivAt_id t).sub hg_comp
      have hpow := hsub.pow 2
      convert hpow using 1
      ring)
  have hfun : gaussianCondRisk g = fun n ↦ ∫ v, (n - g (n + v)) ^ 2 ∂(gaussianReal 0 1) := rfl
  rw [hfun, ← integral_const_mul]
  exact hres.2

/-- Explicit Witsenhausen derivative formula for the conditional risk of a Gaussian Bayes
estimator:
`(ψ_{g*})'(u) = 2 * E[(u - g*(u + V)) * (1 - (g*)'(u + V))]`. -/
theorem hasDerivAt_gaussianCondRisk_bayesEstimator (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (u : ℝ) :
    HasDerivAt (gaussianCondRisk (gaussianBayesEstimator μ))
      (2 * ∫ v, (u - gaussianBayesEstimator μ (u + v)) *
        (1 - deriv (gaussianBayesEstimator μ) (u + v)) ∂(gaussianReal 0 1)) u := by
  obtain ⟨A, B, hA, _, hbound⟩ := exists_linear_bound_gaussianBayesEstimator μ
  obtain ⟨A', B', hA', _, hbound'⟩ := exists_quadratic_bound_deriv_gaussianBayesEstimator μ
  exact hasDerivAt_gaussianCondRisk_of_differentiable (differentiable_gaussianBayesEstimator μ)
    hA hA' hbound
    (fun y ↦ by
      rw [abs_of_nonneg (deriv_gaussianBayesEstimator_nonneg μ y)]
      exact hbound' y) u

/-- Extended Gaussian MMSE expressed as the expectation of the conditional risk of the Bayes
estimator. -/
theorem gaussianEMMSE_eq_lintegral_gaussianECondRisk (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) :
    gaussianEMMSE μ =
      ∫⁻ u, gaussianECondRisk (gaussianBayesEstimator μ) u ∂μ := by
  rw [gaussianEMMSE_eq_bayesEstimator μ hμ, lintegral_prod _ (by fun_prop)]
  rfl

/-- Real-valued Gaussian MMSE expressed as `∫ ψ_{g*}(u) dμ(u)` for `μ ∈ L²`. -/
theorem gaussianMMSE_eq_integral_gaussianCondRisk (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) :
    gaussianMMSE μ =
      ∫ u, gaussianCondRisk (gaussianBayesEstimator μ) u ∂μ := by
  obtain ⟨A, B, hA, _, hbound⟩ := exists_linear_bound_gaussianBayesEstimator μ
  have hmeas_g : Measurable (gaussianBayesEstimator μ) := measurable_gaussianBayesEstimator μ
  have hmeas_psi : Measurable (gaussianCondRisk (gaussianBayesEstimator μ)) :=
    (contDiff_gaussianCondRisk_bayesEstimator μ).continuous.measurable
  rw [gaussianMMSE, gaussianMMSEWithVar,
    show gaussianEMMSEWithVar μ 1 = gaussianEMMSE μ from rfl,
    gaussianEMMSE_eq_lintegral_gaussianECondRisk μ hμ]
  simp_rw [gaussianECondRisk_eq_ofReal_of_linear_bound hmeas_g hA hbound]
  rw [← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun u ↦ gaussianCondRisk_nonneg _ u)
    hmeas_psi.aestronglyMeasurable]

end RegularityAndCondRisk

/-! ### Part 6: Symmetric Two-Point Gaussian MMSE & Elementary Lower Bound -/

section TwoPointGaussianMMSE

/-- Symmetric two-point probability measure `(1/2) δ_d + (1/2) δ_{-d}` on `ℝ`. -/
noncomputable def symTwoPointMeasure (d : ℝ) : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac d + (1 / 2 : ℝ≥0∞) • Measure.dirac (-d)

instance instIsProbabilityMeasureSymTwoPointMeasure (d : ℝ) :
    IsProbabilityMeasure (symTwoPointMeasure d) := by
  refine ⟨?_⟩
  simp [symTwoPointMeasure, ENNReal.inv_two_add_inv_two]

@[simp]
lemma symTwoPointMeasure_neg (d : ℝ) : symTwoPointMeasure (-d) = symTwoPointMeasure d := by
  simp [symTwoPointMeasure, add_comm]

@[simp]
lemma symTwoPointMeasure_abs (d : ℝ) : symTwoPointMeasure |d| = symTwoPointMeasure d := by
  rcases le_or_gt 0 d with hd | hd
  · rw [abs_of_nonneg hd]
  · rw [abs_of_neg hd, symTwoPointMeasure_neg]

@[simp]
lemma symTwoPointMeasure_zero : symTwoPointMeasure 0 = Measure.dirac 0 := by
  ext s hs
  simp [symTwoPointMeasure, ← add_mul, ENNReal.inv_two_add_inv_two]

lemma memLp_id_symTwoPointMeasure (d : ℝ) (p : ℝ≥0∞) :
    MemLp (id : ℝ → ℝ) p (symTwoPointMeasure d) := by
  refine (memLp_top_of_bound measurable_id.aestronglyMeasurable |d| ?_).mono_exponent le_top
  rw [ae_iff, symTwoPointMeasure]
  simp

lemma map_add_const_symTwoPointMeasure (m d : ℝ) :
    (symTwoPointMeasure d).map (· + m) =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (d + m) + (1 / 2 : ℝ≥0∞) • Measure.dirac (-d + m) := by
  have hm : Measurable (fun x : ℝ ↦ x + m) := by fun_prop
  ext s hs
  rw [Measure.map_apply hm hs, symTwoPointMeasure, add_apply, add_apply,
    smul_apply, smul_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ (hm hs), Measure.dirac_apply' _ (hm hs),
    Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs]
  simp [Set.indicator]
  rfl

/-- **Unconditional two-point Gaussian conditional-risk lower bound (`ℝ≥0∞`):**
for EVERY measurable estimator `g : ℝ → ℝ` (no integrability assumption needed) and every
`u₁, u₂ : ℝ`, the average conditional risk `(1/2)(ψ_g(u₁) + ψ_g(u₂))` is bounded below by the
exact Gaussian MMSE of the symmetric two-point distribution `ν_{(u₂ - u₁) / 2}`. -/
theorem gaussianEMMSE_symTwoPointMeasure_le_avg_gaussianECondRisk {g : ℝ → ℝ} (hg : Measurable g)
    (u₁ u₂ : ℝ) :
    gaussianEMMSE (symTwoPointMeasure ((u₂ - u₁) / 2)) ≤
      (1 / 2 : ℝ≥0∞) * (gaussianECondRisk g u₁ + gaussianECondRisk g u₂) := by
  set m : ℝ := (u₁ + u₂) / 2
  set d : ℝ := (u₂ - u₁) / 2
  have h1 : d + m = u₂ := by dsimp only [m, d]; ring
  have h2 : -d + m = u₁ := by dsimp only [m, d]; ring
  have hmap : (symTwoPointMeasure d).map (· + m) =
      (1 / 2 : ℝ≥0∞) • Measure.dirac u₂ + (1 / 2 : ℝ≥0∞) • Measure.dirac u₁ := by
    rw [map_add_const_symTwoPointMeasure, h1, h2]
  rw [gaussianEMMSE, ← gaussianEMMSEWithVar_map_add_const (symTwoPointMeasure d) 1 m]
  refine (gaussianEMMSEWithVar_le _ 1 hg).trans_eq ?_
  rw [lintegral_prod _ (by fun_prop), hmap, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_dirac, lintegral_dirac]
  simp only [smul_eq_mul]
  change (1 / 2 : ℝ≥0∞) * gaussianECondRisk g u₂ + (1 / 2 : ℝ≥0∞) * gaussianECondRisk g u₁ = _
  rw [add_comm, mul_add]

/-- Absolute-value variant of `gaussianEMMSE_symTwoPointMeasure_le_avg_gaussianECondRisk`. -/
theorem gaussianEMMSE_symTwoPointMeasure_abs_le_avg_gaussianECondRisk {g : ℝ → ℝ}
    (hg : Measurable g) (u₁ u₂ : ℝ) :
    gaussianEMMSE (symTwoPointMeasure (|u₂ - u₁| / 2)) ≤
      (1 / 2 : ℝ≥0∞) * (gaussianECondRisk g u₁ + gaussianECondRisk g u₂) := by
  have habs : |u₂ - u₁| / 2 = |(u₂ - u₁) / 2| := by
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  rw [habs, symTwoPointMeasure_abs]
  exact gaussianEMMSE_symTwoPointMeasure_le_avg_gaussianECondRisk hg u₁ u₂

/-- Real-valued two-point Gaussian conditional-risk lower bound whenever both conditional risks are
finite. -/
theorem gaussianMMSE_symTwoPointMeasure_le_avg_gaussianCondRisk {g : ℝ → ℝ} (hg : Measurable g)
    {u₁ u₂ : ℝ} (h₁ : gaussianECondRisk g u₁ ≠ ⊤) (h₂ : gaussianECondRisk g u₂ ≠ ⊤) :
    gaussianMMSE (symTwoPointMeasure ((u₂ - u₁) / 2)) ≤
      (gaussianCondRisk g u₁ + gaussianCondRisk g u₂) / 2 := by
  have hle := gaussianEMMSE_symTwoPointMeasure_le_avg_gaussianECondRisk hg u₁ u₂
  have hfin : (1 / 2 : ℝ≥0∞) * (gaussianECondRisk g u₁ + gaussianECondRisk g u₂) ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.mpr ⟨h₁, h₂⟩)
  have hto := ENNReal.toReal_mono hfin hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_add h₁ h₂,
    ← gaussianCondRisk_eq_toReal_gaussianECondRisk hg u₁,
    ← gaussianCondRisk_eq_toReal_gaussianECondRisk hg u₂] at hto
  have hhalf : (1 / 2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) := by simp
  rw [hhalf] at hto
  change (gaussianEMMSE (symTwoPointMeasure ((u₂ - u₁) / 2))).toReal ≤ _
  linarith

/-- Exact Bayes estimator for the symmetric two-point prior `(1/2) δ_d + (1/2) δ_{-d}`:
`g*(y) = d * tanh (d * y)`. -/
theorem gaussianBayesEstimator_symTwoPointMeasure (d y : ℝ) :
    gaussianBayesEstimator (symTwoPointMeasure d) y = d * Real.tanh (d * y) := by
  rw [gaussianBayesEstimator, gaussianBayesNumer, gaussianNoiseDensity, symTwoPointMeasure]
  have hint_num : ∀ a : ℝ,
      Integrable (fun x : ℝ ↦ x * gaussianPDFReal 0 1 (y - x))
        ((1 / 2 : ℝ≥0∞) • Measure.dirac a) := fun a ↦
    (integrable_dirac (by exact eNorm_lt_top)).smul_measure (by simp)
  have hint_den : ∀ a : ℝ,
      Integrable (fun x : ℝ ↦ gaussianPDFReal 0 1 (y - x))
        ((1 / 2 : ℝ≥0∞) • Measure.dirac a) := fun a ↦
    (integrable_dirac (by exact eNorm_lt_top)).smul_measure (by simp)
  rw [integral_add_measure (hint_num d) (hint_num (-d)),
    integral_add_measure (hint_den d) (hint_den (-d)),
    integral_smul_measure, integral_smul_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul,
    gaussianPDFReal_zero_one_eq, sub_neg_eq_add]
  have hfact1 : rexp (-(y - d) ^ 2 / 2) = rexp (-(y ^ 2 + d ^ 2) / 2) * rexp (d * y) := by
    rw [← Real.exp_add]; congr 1; ring
  have hfact2 : rexp (-(y + d) ^ 2 / 2) = rexp (-(y ^ 2 + d ^ 2) / 2) * rexp (-(d * y)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hfact1, hfact2, Real.tanh_eq]
  have hpos1 : (√(2 * π))⁻¹ ≠ 0 := by positivity
  have hpos2 : rexp (-(y ^ 2 + d ^ 2) / 2) ≠ 0 := (Real.exp_pos _).ne'
  have hpos3 : rexp (d * y) + rexp (-(d * y)) ≠ 0 := by positivity
  field_simp
  ring

@[simp]
lemma gaussianMMSE_symTwoPointMeasure_zero : gaussianMMSE (symTwoPointMeasure 0) = 0 := by
  simp [symTwoPointMeasure_zero]

@[simp]
lemma gaussianMMSE_symTwoPointMeasure_neg (d : ℝ) :
    gaussianMMSE (symTwoPointMeasure (-d)) = gaussianMMSE (symTwoPointMeasure d) := by
  rw [symTwoPointMeasure_neg]

@[simp]
lemma gaussianMMSE_symTwoPointMeasure_abs (d : ℝ) :
    gaussianMMSE (symTwoPointMeasure |d|) = gaussianMMSE (symTwoPointMeasure d) := by
  rw [symTwoPointMeasure_abs]

/-- **Exact integral representation of the symmetric two-point Gaussian MMSE:**
`mmse((1/2) δ_d + (1/2) δ_{-d}) = d² exp (-d² / 2) ∫ (cosh (d * y))⁻¹ dN(0, 1)(y)`. -/
theorem gaussianMMSE_symTwoPointMeasure_eq_integral (d : ℝ) :
    gaussianMMSE (symTwoPointMeasure d) =
      d ^ 2 * rexp (-d ^ 2 / 2) * ∫ y, (Real.cosh (d * y))⁻¹ ∂(gaussianReal 0 1) := by
  rw [gaussianMMSE_eq_bayesEstimator (symTwoPointMeasure d) (memLp_id_symTwoPointMeasure d 2)]
  have hg_eq : gaussianBayesEstimator (symTwoPointMeasure d) = fun y ↦ d * Real.tanh (d * y) :=
    funext (gaussianBayesEstimator_symTwoPointMeasure d)
  rw [hg_eq]
  have htanh_le : ∀ t : ℝ, |Real.tanh t| ≤ 1 := fun t ↦ by
    rw [Real.tanh_eq, abs_div, abs_of_pos (by positivity : 0 < rexp t + rexp (-t)),
      div_le_one (by positivity)]
    have h1 := Real.exp_pos t
    have h2 := Real.exp_pos (-t)
    rw [abs_le]
    constructor <;> linarith
  have hsq_bd : ∀ a y : ℝ, (a - d * Real.tanh (d * y)) ^ 2 ≤ (|a| + |d|) ^ 2 := fun a y ↦ by
    have h1 : |a - d * Real.tanh (d * y)| ≤ |a| + |d| := by
      calc
        |a - d * Real.tanh (d * y)| ≤ |a| + |d * Real.tanh (d * y)| := abs_sub _ _
        _ = |a| + |d| * |Real.tanh (d * y)| := by rw [abs_mul]
        _ ≤ |a| + |d| * 1 := by gcongr; exact htanh_le _
        _ = |a| + |d| := by ring
    have h2 : |a - d * Real.tanh (d * y)| ^ 2 ≤ (|a| + |d|) ^ 2 := by
      nlinarith [abs_nonneg (a - d * Real.tanh (d * y)), abs_nonneg a, abs_nonneg d]
    simpa [sq_abs] using h2
  have hmeas_prod : Measurable (fun p : ℝ × ℝ ↦ (p.1 - d * Real.tanh (d * (p.1 + p.2))) ^ 2) := by
    have htanh_m : Measurable Real.tanh := by
      have : Real.tanh = fun t ↦ (rexp t - rexp (-t)) / (rexp t + rexp (-t)) :=
        funext Real.tanh_eq
      rw [this]; fun_prop
    exact (measurable_fst.sub
      (measurable_const.mul (htanh_m.comp (measurable_const.mul
        (measurable_fst.add measurable_snd))))).pow_const 2
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦ (p.1 - d * Real.tanh (d * (p.1 + p.2))) ^ 2)
      ((symTwoPointMeasure d).prod (gaussianReal 0 1)) := by
    refine (integrable_const ((2 * |d|) ^ 2)).mono' hmeas_prod.aestronglyMeasurable ?_
    have hae_x : ∀ᵐ x ∂(symTwoPointMeasure d), |x| = |d| := by
      rw [ae_iff, symTwoPointMeasure]
      have hmeas : MeasurableSet {x : ℝ | ¬ |x| = |d|} :=
        (measurableSet_eq_fun continuous_abs.measurable measurable_const).compl
      simp [Measure.dirac_apply' _ hmeas]
    have hae_p : ∀ᵐ p : ℝ × ℝ ∂((symTwoPointMeasure d).prod (gaussianReal 0 1)), |p.1| = |d| :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hae_x
    filter_upwards [hae_p] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h := hsq_bd p.1 (p.1 + p.2)
    rw [hp] at h
    linarith [h]
  rw [integral_prod _ hint_prod, symTwoPointMeasure]
  have hint_dirac : ∀ a : ℝ,
      Integrable (fun x : ℝ ↦ ∫ v, (x - d * Real.tanh (d * (x + v))) ^ 2 ∂(gaussianReal 0 1))
        ((1 / 2 : ℝ≥0∞) • Measure.dirac a) := fun a ↦
    (integrable_dirac (by exact eNorm_lt_top)).smul_measure (by simp)
  rw [integral_add_measure (hint_dirac d) (hint_dirac (-d)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]
  have hshift : ∀ a : ℝ,
      ∫ v, (a - d * Real.tanh (d * (a + v))) ^ 2 ∂(gaussianReal 0 1) =
        ∫ y, (a - d * Real.tanh (d * y)) ^ 2 * gaussianPDFReal 0 1 (y - a) := by
    intro a
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    have hs := integral_add_left_eq_self (μ := volume)
      (fun y : ℝ ↦ gaussianPDFReal 0 1 (y - a) * (a - d * Real.tanh (d * y)) ^ 2) a
    simpa [smul_eq_mul, add_sub_cancel_left, mul_comm] using hs
  rw [hshift d, hshift (-d), ← integral_const_mul, ← integral_const_mul]
  have hint_branch : ∀ a : ℝ,
      Integrable (fun y : ℝ ↦
        (1 / 2 : ℝ) * ((a - d * Real.tanh (d * y)) ^ 2 * gaussianPDFReal 0 1 (y - a))) volume := by
    intro a
    have hm : Measurable (fun y : ℝ ↦
        (1 / 2 : ℝ) * ((a - d * Real.tanh (d * y)) ^ 2 * gaussianPDFReal 0 1 (y - a))) := by
      have htanh_m : Measurable Real.tanh := by
        have : Real.tanh = fun t ↦ (rexp t - rexp (-t)) / (rexp t + rexp (-t)) :=
          funext Real.tanh_eq
        rw [this]; fun_prop
      exact measurable_const.mul
        (((measurable_const.sub (measurable_const.mul
          (htanh_m.comp (measurable_const.mul measurable_id)))).pow_const 2).mul
          ((continuous_gaussianPDFReal_zero_one.measurable).comp
            (measurable_id.sub measurable_const)))
    refine (((integrable_gaussianPDFReal 0 1).comp_sub_right a).const_mul
      ((1 / 2 : ℝ) * (|a| + |d|) ^ 2)).mono' hm.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    have hpdf := gaussianPDFReal_nonneg 0 1 (y - a)
    have hnn : 0 ≤ (1 / 2 : ℝ) * ((a - d * Real.tanh (d * y)) ^ 2 * gaussianPDFReal 0 1 (y - a)) :=
      mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) hpdf)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hbd := hsq_bd a y
    nlinarith
  rw [← integral_add (hint_branch d) (hint_branch (-d))]
  have hpointwise : ∀ y : ℝ,
      (1 / 2 : ℝ) * ((d - d * Real.tanh (d * y)) ^ 2 * gaussianPDFReal 0 1 (y - d)) +
        (1 / 2 : ℝ) * ((-d - d * Real.tanh (d * y)) ^ 2 * gaussianPDFReal 0 1 (y - -d)) =
      (d ^ 2 * rexp (-d ^ 2 / 2)) * (gaussianPDFReal 0 1 y * (Real.cosh (d * y))⁻¹) := by
    intro y
    simp only [sub_neg_eq_add, gaussianPDFReal_zero_one_eq, Real.tanh_eq, Real.cosh_eq]
    have h1 : rexp (-(y - d) ^ 2 / 2) = rexp (-y ^ 2 / 2) * rexp (-d ^ 2 / 2) * rexp (d * y) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have h2 : rexp (-(y + d) ^ 2 / 2) =
        rexp (-y ^ 2 / 2) * rexp (-d ^ 2 / 2) * rexp (-(d * y)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [h1, h2]
    have hden : rexp (d * y) + rexp (-(d * y)) ≠ 0 := by positivity
    have he1 : rexp (d * y) * rexp (-(d * y)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    field_simp
    have hpoly :
        d ^ 2 * (rexp (d * y) *
            (rexp (d * y) + rexp (-(d * y)) - (rexp (d * y) - rexp (-(d * y)))) ^ 2 +
          rexp (-(d * y)) *
            (-(rexp (d * y) + rexp (-(d * y))) - (rexp (d * y) - rexp (-(d * y)))) ^ 2) =
        4 * d ^ 2 * (rexp (d * y) * rexp (-(d * y))) * (rexp (d * y) + rexp (-(d * y))) := by
      ring
    rw [hpoly, he1]
    ring
  simp_rw [hpointwise]
  rw [integral_const_mul, integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [smul_eq_mul]

/-- Elementary Gaussian upper bound on hyperbolic cosine: `cosh t ≤ exp (t² / 2)` for all
`t : ℝ`. -/
lemma cosh_le_exp_sq_div_two (t : ℝ) : Real.cosh t ≤ rexp (t ^ 2 / 2) := by
  have hnonneg : ∀ x : ℝ, 0 ≤ x → Real.cosh x ≤ rexp (x ^ 2 / 2) := by
    intro x hx
    have hsinh_le : ∀ u : ℝ, 0 ≤ u → Real.sinh u ≤ u * Real.cosh u := by
      intro u hu
      have hmono : MonotoneOn (fun z : ℝ ↦ z * Real.cosh z - Real.sinh z) (Set.Ici 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
        · exact ((continuous_id.mul Real.continuous_cosh).sub Real.continuous_sinh).continuousOn
        · exact (((differentiable_id.mul Real.differentiable_cosh).sub
            Real.differentiable_sinh)).differentiableOn
        · intro z hz
          rw [interior_Ici] at hz
          have hdz : HasDerivAt (fun w : ℝ ↦ w * Real.cosh w - Real.sinh w)
              (z * Real.sinh z) z := by
            have h1 := (hasDerivAt_id z).mul (Real.hasDerivAt_cosh z)
            have h2 := h1.sub (Real.hasDerivAt_sinh z)
            have hfn : (id * Real.cosh - Real.sinh) =
                fun w : ℝ ↦ w * Real.cosh w - Real.sinh w := rfl
            rw [hfn] at h2
            convert h2 using 1
            simp only [id_eq]
            ring
          rw [hdz.deriv]
          have hz_nn : 0 ≤ z := le_of_lt hz
          have hsinh_nn : 0 ≤ Real.sinh z := by
            rw [Real.sinh_eq]
            have : rexp (-z) ≤ rexp z := Real.exp_le_exp.mpr (by linarith)
            linarith
          exact mul_nonneg hz_nn hsinh_nn
      have h0 : (0 : ℝ) * Real.cosh 0 - Real.sinh 0 ≤ u * Real.cosh u - Real.sinh u :=
        hmono Set.self_mem_Ici hu hu
      simp only [zero_mul, Real.sinh_zero, sub_self] at h0
      linarith
    have hanti : AntitoneOn (fun z : ℝ ↦ rexp (-z ^ 2 / 2) * Real.cosh z) (Set.Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
      · exact ((Real.continuous_exp.comp (by fun_prop)).mul Real.continuous_cosh).continuousOn
      · refine Differentiable.differentiableOn ?_
        exact ((Real.differentiable_exp.comp
          (((differentiable_id.pow 2).neg).div_const 2)).mul Real.differentiable_cosh)
      · intro z hz
        rw [interior_Ici] at hz
        have hdz : HasDerivAt (fun w : ℝ ↦ rexp (-w ^ 2 / 2) * Real.cosh w)
            (rexp (-z ^ 2 / 2) * (Real.sinh z - z * Real.cosh z)) z := by
          have hexp : HasDerivAt (fun w : ℝ ↦ rexp (-w ^ 2 / 2)) (-z * rexp (-z ^ 2 / 2)) z := by
            have hpoly : HasDerivAt (fun w : ℝ ↦ -w ^ 2 / 2) (-z) z := by
              convert ((hasDerivAt_pow 2 z).neg).div_const 2 using 1
              ring
            convert hpoly.exp using 1
            ring
          convert hexp.mul (Real.hasDerivAt_cosh z) using 1
          ring
        rw [hdz.deriv]
        have hz_nn : 0 ≤ z := le_of_lt hz
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (by linarith [hsinh_le z hz_nn])
    have hle1 : rexp (-x ^ 2 / 2) * Real.cosh x ≤ rexp (-(0 : ℝ) ^ 2 / 2) * Real.cosh 0 :=
      hanti Set.self_mem_Ici hx hx
    simp only [zero_pow two_ne_zero, neg_zero, zero_div, Real.exp_zero, Real.cosh_zero,
      mul_one] at hle1
    have hmul := mul_le_mul_of_nonneg_left hle1 (Real.exp_nonneg (x ^ 2 / 2))
    rw [← mul_assoc, ← Real.exp_add, show x ^ 2 / 2 + -x ^ 2 / 2 = 0 by ring, Real.exp_zero,
      one_mul, mul_one] at hmul
    exact hmul
  have h := hnonneg |t| (abs_nonneg t)
  rwa [Real.cosh_abs, sq_abs] at h

/-- Elementary closed-form lower bound on the symmetric two-point Gaussian MMSE:
`M₂_elem(d) = d² / √(1 + d²) * exp (-d² / 2)`. -/
noncomputable def twoPointMMSELower (d : ℝ) : ℝ :=
  d ^ 2 / √(1 + d ^ 2) * rexp (-d ^ 2 / 2)

/-- Exact first derivative of `twoPointMMSELower`:
`M₂_elem'(d) = d * (2 - d⁴) / ((1 + d²) * √(1 + d²)) * exp (-d² / 2)`. -/
noncomputable def twoPointMMSELowerDeriv (d : ℝ) : ℝ :=
  d * (2 - d ^ 4) / ((1 + d ^ 2) * √(1 + d ^ 2)) * rexp (-d ^ 2 / 2)

lemma twoPointMMSELower_nonneg (d : ℝ) : 0 ≤ twoPointMMSELower d := by
  unfold twoPointMMSELower
  positivity

@[simp]
lemma twoPointMMSELower_zero : twoPointMMSELower 0 = 0 := by
  simp [twoPointMMSELower]

@[simp]
lemma twoPointMMSELower_neg (d : ℝ) : twoPointMMSELower (-d) = twoPointMMSELower d := by
  simp [twoPointMMSELower]

@[simp]
lemma twoPointMMSELower_abs (d : ℝ) : twoPointMMSELower |d| = twoPointMMSELower d := by
  simp [twoPointMMSELower, sq_abs]

/-- **Elementary two-point Gaussian MMSE lower bound:** for every `d : ℝ`,
`d² / √(1 + d²) * exp (-d² / 2) ≤ mmse((1/2) δ_d + (1/2) δ_{-d})`. -/
theorem twoPointMMSELower_le_gaussianMMSE_symTwoPointMeasure (d : ℝ) :
    twoPointMMSELower d ≤ gaussianMMSE (symTwoPointMeasure d) := by
  rw [gaussianMMSE_symTwoPointMeasure_eq_integral, twoPointMMSELower, div_eq_mul_inv]
  have hmul_eq : d ^ 2 * (√(1 + d ^ 2))⁻¹ * rexp (-d ^ 2 / 2) =
      d ^ 2 * rexp (-d ^ 2 / 2) * (√(1 + d ^ 2))⁻¹ := by ring
  rw [hmul_eq]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [smul_eq_mul]
  have hgauss_int : Integrable (fun y : ℝ ↦ gaussianPDFReal 0 1 y * rexp (-(d * y) ^ 2 / 2))
      volume := by
    have hb : 0 < (1 + d ^ 2) / 2 := by positivity
    have heq : (fun y : ℝ ↦ gaussianPDFReal 0 1 y * rexp (-(d * y) ^ 2 / 2)) =
        fun y ↦ (√(2 * π))⁻¹ * rexp (-((1 + d ^ 2) / 2) * y ^ 2) := by
      ext y
      rw [gaussianPDFReal_zero_one_eq, mul_assoc, ← Real.exp_add]
      congr 2; ring
    rw [heq]
    exact (integrable_exp_neg_mul_sq hb).const_mul _
  have hcosh_int : Integrable (fun y : ℝ ↦ gaussianPDFReal 0 1 y * (Real.cosh (d * y))⁻¹)
      volume := by
    refine (integrable_gaussianPDFReal 0 1).mono'
      (((continuous_gaussianPDFReal_zero_one.mul
        ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).inv₀
          fun y ↦ (Real.cosh_pos (d * y)).ne'))).measurable.aestronglyMeasurable)
      (ae_of_all _ fun y ↦ ?_)
    have hge1 : 1 ≤ Real.cosh (d * y) := by
      rw [Real.cosh_eq]
      have hmul : rexp (d * y) * rexp (-(d * y)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      nlinarith [sq_nonneg (rexp (d * y) - rexp (-(d * y))), Real.exp_pos (d * y),
        Real.exp_pos (-(d * y))]
    have hinv_le : (Real.cosh (d * y))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg 0 1 y)
      (inv_nonneg.mpr (Real.cosh_pos _).le))]
    exact mul_le_of_le_one_right (gaussianPDFReal_nonneg 0 1 y) hinv_le
  have hle : ∫ y, gaussianPDFReal 0 1 y * rexp (-(d * y) ^ 2 / 2) ≤
      ∫ y, gaussianPDFReal 0 1 y * (Real.cosh (d * y))⁻¹ := by
    refine integral_mono hgauss_int hcosh_int fun y ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (gaussianPDFReal_nonneg 0 1 y)
    have hc : Real.cosh (d * y) ≤ rexp ((d * y) ^ 2 / 2) := cosh_le_exp_sq_div_two (d * y)
    rw [show -(d * y) ^ 2 / 2 = -((d * y) ^ 2 / 2) by ring, Real.exp_neg]
    exact inv_anti₀ (Real.cosh_pos _) hc
  refine le_trans ?_ hle
  have heq : (fun y : ℝ ↦ gaussianPDFReal 0 1 y * rexp (-(d * y) ^ 2 / 2)) =
      fun y ↦ (√(2 * π))⁻¹ * rexp (-((1 + d ^ 2) / 2) * y ^ 2) := by
    ext y
    rw [gaussianPDFReal_zero_one_eq, mul_assoc, ← Real.exp_add]
    congr 2; ring
  rw [heq, integral_const_mul, integral_gaussian]
  have hpi : 0 < π := Real.pi_pos
  have h1d : 0 < 1 + d ^ 2 := by positivity
  have hsimp : π / ((1 + d ^ 2) / 2) = (2 * π) / (1 + d ^ 2) := by field_simp
  rw [hsimp, Real.sqrt_div (by positivity)]
  have hsq2pi : √(2 * π) ≠ 0 := by positivity
  have hsq1d : √(1 + d ^ 2) ≠ 0 := by positivity
  exact le_of_eq (by field_simp [hsq2pi, hsq1d])

/-- Exact derivative of `twoPointMMSELower`. -/
lemma hasDerivAt_twoPointMMSELower (d : ℝ) :
    HasDerivAt twoPointMMSELower (twoPointMMSELowerDeriv d) d := by
  have h1d : 0 < 1 + d ^ 2 := by positivity
  have hs : HasDerivAt (fun x : ℝ ↦ √(1 + x ^ 2)) (d / √(1 + d ^ 2)) d := by
    have hpoly : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * d) d := by
      simpa using (hasDerivAt_pow 2 d).const_add 1
    convert hpoly.sqrt h1d.ne' using 1
    field_simp
  have hfrac : HasDerivAt (fun x : ℝ ↦ x ^ 2 / √(1 + x ^ 2))
      ((2 * d * √(1 + d ^ 2) - d ^ 2 * (d / √(1 + d ^ 2))) / (√(1 + d ^ 2)) ^ 2) d := by
    convert (hasDerivAt_pow 2 d).div hs (by positivity : √(1 + d ^ 2) ≠ 0) using 1
    ring
  have hexp : HasDerivAt (fun x : ℝ ↦ rexp (-x ^ 2 / 2)) (-d * rexp (-d ^ 2 / 2)) d := by
    have hpoly : HasDerivAt (fun x : ℝ ↦ -x ^ 2 / 2) (-d) d := by
      convert ((hasDerivAt_pow 2 d).neg).div_const 2 using 1
      ring
    convert hpoly.exp using 1
    ring
  have hprod := hfrac.mul hexp
  change HasDerivAt (fun x : ℝ ↦ x ^ 2 / √(1 + x ^ 2) * rexp (-x ^ 2 / 2))
    (twoPointMMSELowerDeriv d) d
  convert hprod using 1
  unfold twoPointMMSELowerDeriv
  have hsq : (√(1 + d ^ 2)) ^ 2 = 1 + d ^ 2 := Real.sq_sqrt h1d.le
  have hsqrt_ne : √(1 + d ^ 2) ≠ 0 := by positivity
  have h1d_ne : 1 + d ^ 2 ≠ 0 := h1d.ne'
  field_simp [hsqrt_ne, h1d_ne]
  rw [hsq]
  ring

/-- `twoPointMMSELower` is monotone increasing on `[0, 2^(1/4)]`. -/
lemma twoPointMMSELower_monotoneOn :
    MonotoneOn twoPointMMSELower (Set.Icc 0 √(√2)) := by
  have hdiff : Differentiable ℝ twoPointMMSELower :=
    fun d ↦ (hasDerivAt_twoPointMMSELower d).differentiableAt
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 √(√2)) hdiff.continuous.continuousOn
    hdiff.differentiableOn ?_
  · intro d hd
    rw [interior_Icc] at hd
    rw [(hasDerivAt_twoPointMMSELower d).deriv, twoPointMMSELowerDeriv]
    have hd4 : d ^ 4 ≤ 2 := by
      have h1 : d ^ 2 ≤ (√(√2)) ^ 2 := pow_le_pow_left₀ hd.1.le hd.2.le 2
      rw [Real.sq_sqrt (Real.sqrt_nonneg 2)] at h1
      have h2 : (d ^ 2) ^ 2 ≤ (√2) ^ 2 := pow_le_pow_left₀ (sq_nonneg d) h1 2
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h2
      linarith
    have hnum : 0 ≤ d * (2 - d ^ 4) := mul_nonneg hd.1.le (by linarith)
    exact mul_nonneg (div_nonneg hnum (by positivity)) (Real.exp_nonneg _)

/-- `twoPointMMSELower` is antitone (decreasing) on `[2^(1/4), ∞)`. -/
lemma twoPointMMSELower_antitoneOn :
    AntitoneOn twoPointMMSELower (Set.Ici √(√2)) := by
  have hdiff : Differentiable ℝ twoPointMMSELower :=
    fun d ↦ (hasDerivAt_twoPointMMSELower d).differentiableAt
  refine antitoneOn_of_deriv_nonpos (convex_Ici √(√2)) hdiff.continuous.continuousOn
    hdiff.differentiableOn ?_
  · intro d hd
    rw [interior_Ici] at hd
    rw [(hasDerivAt_twoPointMMSELower d).deriv, twoPointMMSELowerDeriv]
    have hd_nn : 0 ≤ d := (Real.sqrt_nonneg _).trans hd.le
    have hd4 : 2 ≤ d ^ 4 := by
      have h1 : (√(√2)) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hd.le 2
      rw [Real.sq_sqrt (Real.sqrt_nonneg 2)] at h1
      have h2 : (√2) ^ 2 ≤ (d ^ 2) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg 2) h1 2
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h2
      linarith
    have hnum : d * (2 - d ^ 4) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd_nn (by linarith)
    exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hnum (by positivity))
      (Real.exp_nonneg _)

/-- **Quasiconcavity / unimodality of `twoPointMMSELower` on `[0, ∞)`:**
on every closed interval `[a, b] ⊆ [0, ∞)`, `twoPointMMSELower` attains its minimum at an
endpoint. -/
theorem min_le_twoPointMMSELower_of_mem_Icc {a b d : ℝ} (ha : 0 ≤ a) (hd : d ∈ Set.Icc a b) :
    min (twoPointMMSELower a) (twoPointMMSELower b) ≤ twoPointMMSELower d := by
  rcases le_total d √(√2) with hle | hge
  · exact (min_le_left _ _).trans (twoPointMMSELower_monotoneOn
      ⟨ha, hd.1.trans hle⟩ ⟨ha.trans hd.1, hle⟩ hd.1)
  · exact (min_le_right _ _).trans (twoPointMMSELower_antitoneOn
      hge (hge.trans hd.2) hd.2)

/-- Exact second derivative of `twoPointMMSELower`. -/
lemma hasDerivAt_twoPointMMSELowerDeriv (d : ℝ) :
    HasDerivAt twoPointMMSELowerDeriv
      ((d ^ 8 - d ^ 6 - 7 * d ^ 4 - 6 * d ^ 2 + 2) /
        ((1 + d ^ 2) ^ 2 * √(1 + d ^ 2)) * rexp (-d ^ 2 / 2)) d := by
  have h1d : 0 < 1 + d ^ 2 := by positivity
  have hnum : HasDerivAt (fun x : ℝ ↦ x * (2 - x ^ 4)) (2 - 5 * d ^ 4) d := by
    have h1 := (hasDerivAt_id d).mul ((hasDerivAt_const d (2 : ℝ)).sub (hasDerivAt_pow 4 d))
    have hfn : (id * ((fun _ : ℝ ↦ (2 : ℝ)) - fun x : ℝ ↦ x ^ 4)) =
        fun x : ℝ ↦ x * (2 - x ^ 4) := by ext x; simp
    rw [hfn] at h1
    convert h1 using 1
    simp only [Pi.sub_apply, id_eq]
    ring
  have hs : HasDerivAt (fun x : ℝ ↦ √(1 + x ^ 2)) (d / √(1 + d ^ 2)) d := by
    have hpoly : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * d) d := by
      simpa using (hasDerivAt_pow 2 d).const_add 1
    convert hpoly.sqrt h1d.ne' using 1
    field_simp
  have hden : HasDerivAt (fun x : ℝ ↦ (1 + x ^ 2) * √(1 + x ^ 2))
      (3 * d * √(1 + d ^ 2)) d := by
    have hpoly : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * d) d := by
      simpa using (hasDerivAt_pow 2 d).const_add 1
    convert hpoly.mul hs using 1
    have hsq : (√(1 + d ^ 2)) ^ 2 = 1 + d ^ 2 := Real.sq_sqrt h1d.le
    have hsqrt_ne : √(1 + d ^ 2) ≠ 0 := by positivity
    field_simp [hsqrt_ne]
    rw [hsq]
    ring
  have hfrac : HasDerivAt (fun x : ℝ ↦ x * (2 - x ^ 4) / ((1 + x ^ 2) * √(1 + x ^ 2)))
      (((2 - 5 * d ^ 4) * ((1 + d ^ 2) * √(1 + d ^ 2)) -
        d * (2 - d ^ 4) * (3 * d * √(1 + d ^ 2))) /
        ((1 + d ^ 2) * √(1 + d ^ 2)) ^ 2) d :=
    hnum.div hden (by positivity : (1 + d ^ 2) * √(1 + d ^ 2) ≠ 0)
  have hexp : HasDerivAt (fun x : ℝ ↦ rexp (-x ^ 2 / 2)) (-d * rexp (-d ^ 2 / 2)) d := by
    have hpoly : HasDerivAt (fun x : ℝ ↦ -x ^ 2 / 2) (-d) d := by
      convert ((hasDerivAt_pow 2 d).neg).div_const 2 using 1
      ring
    convert hpoly.exp using 1
    ring
  have hprod := hfrac.mul hexp
  change HasDerivAt (fun x : ℝ ↦ x * (2 - x ^ 4) / ((1 + x ^ 2) * √(1 + x ^ 2)) *
      rexp (-x ^ 2 / 2)) _ d
  convert hprod using 1
  have hsq : (√(1 + d ^ 2)) ^ 2 = 1 + d ^ 2 := Real.sq_sqrt h1d.le
  have hsqrt_ne : √(1 + d ^ 2) ≠ 0 := by positivity
  have h1d_ne : 1 + d ^ 2 ≠ 0 := h1d.ne'
  field_simp [hsqrt_ne, h1d_ne]
  ring

/-- `twoPointMMSELowerDeriv` is monotone increasing on `[2, ∞)` (i.e. `twoPointMMSELower` is
convex on `[2, ∞)`). -/
lemma twoPointMMSELowerDeriv_monotoneOn :
    MonotoneOn twoPointMMSELowerDeriv (Set.Ici 2) := by
  have hdiff : Differentiable ℝ twoPointMMSELowerDeriv :=
    fun d ↦ (hasDerivAt_twoPointMMSELowerDeriv d).differentiableAt
  refine monotoneOn_of_deriv_nonneg (convex_Ici 2) hdiff.continuous.continuousOn
    hdiff.differentiableOn ?_
  · intro d hd
    rw [interior_Ici] at hd
    rw [(hasDerivAt_twoPointMMSELowerDeriv d).deriv]
    have hd2 : 2 < d := hd
    set t : ℝ := d ^ 2 - 4
    have ht : 0 ≤ t := by dsimp only [t]; nlinarith
    have hpoly : d ^ 8 - d ^ 6 - 7 * d ^ 4 - 6 * d ^ 2 + 2 =
        t ^ 4 + 15 * t ^ 3 + 77 * t ^ 2 + 146 * t + 58 := by
      dsimp only [t]; ring
    rw [hpoly]
    have hpos : 0 ≤ t ^ 4 + 15 * t ^ 3 + 77 * t ^ 2 + 146 * t + 58 := by positivity
    exact mul_nonneg (div_nonneg hpos (by positivity)) (Real.exp_nonneg _)

/-- **Supporting tangent-line lower bound on `[2, ∞)`:** because `twoPointMMSELower` is convex on
`[2, ∞)`, every tangent line at `d₀ ≥ 2` lies below `twoPointMMSELower` on all of `[2, ∞)`. -/
theorem twoPointMMSELower_tangent_le {d₀ d : ℝ} (hd₀ : 2 ≤ d₀) (hd : 2 ≤ d) :
    twoPointMMSELower d₀ + twoPointMMSELowerDeriv d₀ * (d - d₀) ≤ twoPointMMSELower d := by
  set h : ℝ → ℝ := fun x ↦
    twoPointMMSELower x - twoPointMMSELower d₀ - twoPointMMSELowerDeriv d₀ * (x - d₀)
  have hderiv : ∀ x : ℝ, HasDerivAt h (twoPointMMSELowerDeriv x - twoPointMMSELowerDeriv d₀) x := by
    intro x
    have h1 := (hasDerivAt_twoPointMMSELower x).sub_const (twoPointMMSELower d₀)
    have h2 : HasDerivAt (fun y : ℝ ↦ twoPointMMSELowerDeriv d₀ * (y - d₀))
        (twoPointMMSELowerDeriv d₀) x := by
      simpa using ((hasDerivAt_id x).sub_const d₀).const_mul (twoPointMMSELowerDeriv d₀)
    exact h1.sub h2
  have hdiff : Differentiable ℝ h := fun x ↦ (hderiv x).differentiableAt
  have h0 : h d₀ = 0 := by simp [h]
  suffices 0 ≤ h d by dsimp only [h] at this; linarith
  rcases le_total d₀ d with hle | hge
  · have hmono : MonotoneOn h (Set.Ici d₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici d₀) hdiff.continuous.continuousOn
        hdiff.differentiableOn fun x hx ↦ ?_
      rw [interior_Ici] at hx
      rw [(hderiv x).deriv]
      have hx2 : 2 ≤ x := hd₀.trans hx.le
      linarith [twoPointMMSELowerDeriv_monotoneOn hd₀ hx2 hx.le]
    simpa [h0] using hmono Set.self_mem_Ici hle hle
  · have hanti : AntitoneOn h (Set.Icc 2 d₀) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 2 d₀) hdiff.continuous.continuousOn
        hdiff.differentiableOn fun x hx ↦ ?_
      rw [interior_Icc] at hx
      rw [(hderiv x).deriv]
      linarith [twoPointMMSELowerDeriv_monotoneOn hx.1.le hd₀ hx.2.le]
    simpa [h0] using hanti ⟨hd, hge⟩ ⟨hd₀, le_rfl⟩ hge

end TwoPointGaussianMMSE

/-! ### Part 7: Standard Normal Upper Tail & Scaled Gaussian Tail Integrals -/

section StandardNormalTail

/-- Upper tail probability of the standard normal distribution: `Φ(-z) = P(Z > z)`. -/
noncomputable def stdNormalTail (z : ℝ) : ℝ :=
  ∫ t in Set.Ioi z, gaussianPDFReal 0 1 t

lemma stdNormalTail_eq_measureReal_Ioi (z : ℝ) :
    stdNormalTail z = (gaussianReal 0 1).real (Set.Ioi z) := by
  unfold stdNormalTail
  rw [Measure.real, gaussianReal_of_var_ne_zero 0 one_ne_zero,
    withDensity_apply _ measurableSet_Ioi]
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi z)] gaussianPDFReal 0 1 :=
    ae_of_all _ fun t ↦ gaussianPDFReal_nonneg 0 1 t
  rw [integral_eq_lintegral_of_nonneg_ae hnn
    (continuous_gaussianPDFReal_zero_one.measurable.aestronglyMeasurable)]
  rfl

lemma stdNormalTail_nonneg (z : ℝ) : 0 ≤ stdNormalTail z :=
  setIntegral_nonneg measurableSet_Ioi fun t _ ↦ gaussianPDFReal_nonneg 0 1 t

lemma stdNormalTail_antitone : Antitone stdNormalTail := by
  intro a b hab
  unfold stdNormalTail
  exact setIntegral_mono_set (integrable_gaussianPDFReal 0 1).integrableOn
    (ae_of_all _ fun t ↦ gaussianPDFReal_nonneg 0 1 t)
    (Eventually.of_forall (Set.Ioi_subset_Ioi hab))

lemma stdNormalTail_sub_eq_intervalIntegral {a b : ℝ} (hab : a ≤ b) :
    stdNormalTail a - stdNormalTail b = ∫ t in a..b, gaussianPDFReal 0 1 t := by
  unfold stdNormalTail
  have hunion : Set.Ioi a = Set.Ioc a b ∪ Set.Ioi b := (Set.Ioc_union_Ioi_eq_Ioi hab).symm
  have hdisj : Disjoint (Set.Ioc a b) (Set.Ioi b) := Set.Ioc_disjoint_Ioi_same
  rw [hunion, setIntegral_union hdisj measurableSet_Ioi
    (integrable_gaussianPDFReal 0 1).integrableOn
    (integrable_gaussianPDFReal 0 1).integrableOn,
    add_sub_cancel_right, intervalIntegral.integral_of_le hab]

lemma stdNormalTail_add_neg (z : ℝ) : stdNormalTail z + stdNormalTail (-z) = 1 := by
  have hint := integrable_gaussianPDFReal 0 1
  have hsymm : ∫ t in Set.Iio z, gaussianPDFReal 0 1 t =
      ∫ t in Set.Ioi (-z), gaussianPDFReal 0 1 t := by
    rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
      ← integral_neg_eq_self (μ := volume)
        (fun t : ℝ ↦ (Set.Iio z).indicator (gaussianPDFReal 0 1) t)]
    congr 1; ext t
    have hiff : -t < z ↔ -z < t := by constructor <;> intro h <;> linarith
    by_cases ht : -z < t
    · simp [Set.indicator, ht, hiff.mpr ht, gaussianPDFReal_zero_one_eq]
    · simp [Set.indicator, ht, mt hiff.mp ht]
  have hsum : (∫ t in Set.Ioi z, gaussianPDFReal 0 1 t) +
      ∫ t in (Set.Ioi z)ᶜ, gaussianPDFReal 0 1 t = 1 := by
    rw [integral_add_compl measurableSet_Ioi hint, integral_gaussianPDFReal_eq_one 0 one_ne_zero]
  have hcompl : ∫ t in (Set.Ioi z)ᶜ, gaussianPDFReal 0 1 t =
      ∫ t in Set.Iio z, gaussianPDFReal 0 1 t := by
    rw [Set.compl_Ioi, Measure.restrict_congr_set Iio_ae_eq_Iic.symm]
  rw [hcompl, hsymm] at hsum
  exact hsum

lemma stdNormalTail_le_one (z : ℝ) : stdNormalTail z ≤ 1 := by
  linarith [stdNormalTail_add_neg z, stdNormalTail_nonneg (-z)]

lemma stdNormalTail_neg (z : ℝ) : stdNormalTail (-z) = 1 - stdNormalTail z := by
  linarith [stdNormalTail_add_neg z]

@[simp]
lemma stdNormalTail_zero : stdNormalTail 0 = 1 / 2 := by
  have h := stdNormalTail_add_neg 0
  rw [neg_zero] at h
  linarith

lemma two_mul_stdNormalTail_eq {z : ℝ} (hz : 0 ≤ z) :
    2 * stdNormalTail z = 1 - 2 * ∫ t in (0 : ℝ)..z, gaussianPDFReal 0 1 t := by
  have h := stdNormalTail_sub_eq_intervalIntegral hz
  rw [stdNormalTail_zero] at h
  linarith

/-- **Mills-ratio upper tail bound:** for every `z > 0`,
`stdNormalTail z ≤ (√(2 π) * z)⁻¹ * exp (-z² / 2)`. -/
theorem stdNormalTail_le_mills {z : ℝ} (hz : 0 < z) :
    stdNormalTail z ≤ (√(2 * π) * z)⁻¹ * rexp (-z ^ 2 / 2) := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ -rexp (-t ^ 2 / 2)) (x * rexp (-x ^ 2 / 2)) x := by
    intro x
    have hpoly : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-x) x := by
      convert ((hasDerivAt_pow 2 x).neg).div_const 2 using 1
      ring
    convert hpoly.exp.neg using 1
    ring
  have hint_x : Integrable (fun x : ℝ ↦ x * rexp (-x ^ 2 / 2)) volume := by
    have h := integrable_mul_exp_neg_mul_sq (show (0 : ℝ) < (2 : ℝ)⁻¹ by positivity)
    convert h using 1
    ext x; congr 2; ring
  have htend : Tendsto (fun t : ℝ ↦ -rexp (-t ^ 2 / 2)) atTop (𝓝 0) := by
    have hneg : Tendsto (fun t : ℝ ↦ -t ^ 2 / 2) atTop atBot := by
      have hcomp := tendsto_neg_atTop_atBot.comp
        ((tendsto_pow_atTop two_ne_zero).atTop_div_const (by positivity : (0 : ℝ) < 2))
      simpa only [Function.comp_def, neg_div] using hcomp
    simpa using (Real.tendsto_exp_atBot.comp hneg).neg
  have hftc : ∫ x in Set.Ioi z, x * rexp (-x ^ 2 / 2) = rexp (-z ^ 2 / 2) := by
    have h := integral_Ioi_of_hasDerivAt_of_tendsto (a := z)
      (f := fun t ↦ -rexp (-t ^ 2 / 2)) (f' := fun t ↦ t * rexp (-t ^ 2 / 2))
      (by fun_prop : Continuous fun t : ℝ ↦ -rexp (-t ^ 2 / 2)).continuousWithinAt
      (fun x _ ↦ hderiv x) hint_x.integrableOn htend
    simpa using h
  unfold stdNormalTail
  have hdom : IntegrableOn (fun t : ℝ ↦ (√(2 * π) * z)⁻¹ * (t * rexp (-t ^ 2 / 2)))
      (Set.Ioi z) volume :=
    (hint_x.const_mul _).integrableOn
  calc
    ∫ t in Set.Ioi z, gaussianPDFReal 0 1 t
      ≤ ∫ t in Set.Ioi z, (√(2 * π) * z)⁻¹ * (t * rexp (-t ^ 2 / 2)) := by
        refine setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn hdom
          measurableSet_Ioi fun t ht ↦ ?_
        have htz : z < t := ht
        rw [gaussianPDFReal_zero_one_eq, mul_inv, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h1 : 1 ≤ z⁻¹ * t := by
          rw [inv_mul_eq_div, one_le_div hz]
          exact htz.le
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (-t ^ 2 / 2))
        simpa [mul_assoc] using h2
    _ = (√(2 * π) * z)⁻¹ * ∫ t in Set.Ioi z, t * rexp (-t ^ 2 / 2) :=
        integral_const_mul _ _
    _ = (√(2 * π) * z)⁻¹ * rexp (-z ^ 2 / 2) := by rw [hftc]

/-- Scaling identity for the centered Gaussian density `φ_σ(x) = σ⁻¹ φ₁(x / σ)`. -/
lemma gaussianPDFReal_zero_scale {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    gaussianPDFReal 0 (.mk (σ ^ 2) (sq_nonneg σ)) x = σ⁻¹ * gaussianPDFReal 0 1 (x / σ) := by
  simp only [gaussianPDFReal, NNReal.coe_mk, NNReal.coe_one, mul_one, sub_zero]
  rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π) (σ ^ 2), Real.sqrt_sq hσ.le, mul_inv]
  have hexp : -x ^ 2 / (2 * σ ^ 2) = -(x / σ) ^ 2 / 2 := by field_simp [hσ.ne']
  rw [hexp]
  ring

/-- Upper half-line integral of a centered Gaussian density:
`∫_{x > a} φ_σ(x) dx = stdNormalTail (a / σ)`. -/
lemma integral_Ioi_gaussianPDFReal_zero {σ : ℝ} (hσ : 0 < σ) (a : ℝ) :
    ∫ x in Set.Ioi a, gaussianPDFReal 0 (.mk (σ ^ 2) (sq_nonneg σ)) x =
      stdNormalTail (a / σ) := by
  simp_rw [gaussianPDFReal_zero_scale hσ]
  rw [← integral_indicator measurableSet_Ioi]
  have hcomp := Measure.integral_comp_mul_left (g := fun x : ℝ ↦
      (Set.Ioi a).indicator (fun y ↦ σ⁻¹ * gaussianPDFReal 0 1 (y / σ)) x) σ
  rw [abs_of_pos (inv_pos.mpr hσ), smul_eq_mul] at hcomp
  have hsimp : (fun t : ℝ ↦
      (Set.Ioi a).indicator (fun y ↦ σ⁻¹ * gaussianPDFReal 0 1 (y / σ)) (σ * t)) =
      fun t : ℝ ↦ σ⁻¹ * (Set.Ioi (a / σ)).indicator (gaussianPDFReal 0 1) t := by
    ext t
    have hiff : a < σ * t ↔ a / σ < t := (div_lt_iff₀' hσ).symm
    by_cases ht : a / σ < t
    · have h1 : a < σ * t := hiff.mpr ht
      simp [Set.indicator, ht, h1, mul_div_cancel_left₀ t hσ.ne']
    · have h1 : ¬ a < σ * t := mt hiff.mp ht
      simp [Set.indicator, ht, h1]
  rw [hsimp, integral_const_mul] at hcomp
  have hmul : σ⁻¹ * (∫ x, (Set.Ioi a).indicator
      (fun y ↦ σ⁻¹ * gaussianPDFReal 0 1 (y / σ)) x) =
      σ⁻¹ * ∫ t, (Set.Ioi (a / σ)).indicator (gaussianPDFReal 0 1) t := hcomp.symm
  have hcancel := mul_left_cancel₀ (inv_ne_zero hσ.ne') hmul
  rw [hcancel, integral_indicator measurableSet_Ioi]
  rfl

/-- Lower half-line integral of a centered Gaussian density:
`∫_{x ≤ a} φ_σ(x) dx = stdNormalTail (-a / σ)`. -/
lemma integral_Iic_gaussianPDFReal_zero {σ : ℝ} (hσ : 0 < σ) (a : ℝ) :
    ∫ x in Set.Iic a, gaussianPDFReal 0 (.mk (σ ^ 2) (sq_nonneg σ)) x =
      stdNormalTail (-a / σ) := by
  rw [Measure.restrict_congr_set Iio_ae_eq_Iic.symm, ← integral_indicator measurableSet_Iio,
    ← integral_neg_eq_self (μ := volume)
      (fun x : ℝ ↦ (Set.Iio a).indicator (gaussianPDFReal 0 (.mk (σ ^ 2) (sq_nonneg σ))) x)]
  have hrew : (fun x : ℝ ↦ (Set.Iio a).indicator
      (gaussianPDFReal 0 (.mk (σ ^ 2) (sq_nonneg σ))) (-x)) =
      (Set.Ioi (-a)).indicator (gaussianPDFReal 0 (.mk (σ ^ 2) (sq_nonneg σ))) := by
    ext x
    have hiff : -x < a ↔ -a < x := by constructor <;> intro h <;> linarith
    by_cases hx : -a < x
    · have h1 : -x < a := hiff.mpr hx
      simp [Set.indicator, hx, h1, gaussianPDFReal]
    · have h1 : ¬ -x < a := mt hiff.mp hx
      simp [Set.indicator, hx, h1]
  rw [hrew, integral_indicator measurableSet_Ioi, integral_Ioi_gaussianPDFReal_zero hσ (-a)]

/-! #### Truncated Standard and Scaled Normal Moments -/

/-- Integrability of `t ↦ t * gaussianPDFReal 0 1 t` on `ℝ`. -/
lemma integrable_mul_gaussianPDFReal_zero_one :
    Integrable (fun t : ℝ ↦ t * gaussianPDFReal 0 1 t) volume := by
  have h := integrable_mul_exp_neg_mul_sq (show (0 : ℝ) < (2 : ℝ)⁻¹ by positivity)
  have hrew : (fun t : ℝ ↦ t * gaussianPDFReal 0 1 t) =
      fun t : ℝ ↦ (√(2 * π))⁻¹ * (t * rexp (-(2 : ℝ)⁻¹ * t ^ 2)) := by
    ext t
    rw [gaussianPDFReal_zero_one_eq]
    have hexp : -(2 : ℝ)⁻¹ * t ^ 2 = -t ^ 2 / 2 := by ring
    rw [hexp]
    ring
  rw [hrew]
  exact h.const_mul _

/-- Integrability of `t ↦ t ^ 2 * gaussianPDFReal 0 1 t` on `ℝ`. -/
lemma integrable_sq_mul_gaussianPDFReal_zero_one :
    Integrable (fun t : ℝ ↦ t ^ 2 * gaussianPDFReal 0 1 t) volume := by
  have hmem : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have hsq : Integrable (fun t : ℝ ↦ t ^ 2) (gaussianReal 0 1) := hmem.integrable_sq
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, integrable_withDensity_iff
    (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at hsq
  convert hsq using 1
  ext t
  rw [toReal_gaussianPDF]

/-- The standard normal density `gaussianPDFReal 0 1` is even. -/
lemma gaussianPDFReal_zero_one_neg (u : ℝ) :
    gaussianPDFReal 0 1 (-u) = gaussianPDFReal 0 1 u := by
  simp [gaussianPDFReal_zero_one_eq]

/-- The standard normal density decays to `0` at `+∞`. -/
lemma tendsto_gaussianPDFReal_zero_one_atTop :
    Tendsto (gaussianPDFReal 0 1) atTop (𝓝 0) := by
  have hneg : Tendsto (fun t : ℝ ↦ -t ^ 2 / 2) atTop atBot := by
    have hcomp := tendsto_neg_atTop_atBot.comp
      ((tendsto_pow_atTop two_ne_zero).atTop_div_const (by positivity : (0 : ℝ) < 2))
    simpa only [Function.comp_def, neg_div] using hcomp
  have hfun : gaussianPDFReal 0 1 = fun t : ℝ ↦ (√(2 * π))⁻¹ * rexp (-t ^ 2 / 2) :=
    funext gaussianPDFReal_zero_one_eq
  rw [hfun]
  simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul (√(2 * π))⁻¹

/-- First truncated moment of the standard normal density on `(a, ∞)`:
`∫_{t > a} t φ(t) dt = φ(a)`. -/
theorem integral_Ioi_mul_gaussianPDFReal_zero_one (a : ℝ) :
    ∫ t in Set.Ioi a, t * gaussianPDFReal 0 1 t = gaussianPDFReal 0 1 a := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ -gaussianPDFReal 0 1 t)
      (x * gaussianPDFReal 0 1 x) x := fun x ↦ by
    convert (hasDerivAt_gaussianPDFReal_zero_one x).neg using 1
    ring
  have htend : Tendsto (fun t : ℝ ↦ -gaussianPDFReal 0 1 t) atTop (𝓝 0) := by
    simpa using tendsto_gaussianPDFReal_zero_one_atTop.neg
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto (a := a)
    (f := fun t ↦ -gaussianPDFReal 0 1 t) (f' := fun t ↦ t * gaussianPDFReal 0 1 t)
    (continuous_gaussianPDFReal_zero_one.neg).continuousWithinAt
    (fun x _ ↦ hderiv x) integrable_mul_gaussianPDFReal_zero_one.integrableOn htend
  simpa using hftc

/-- Second truncated moment of the standard normal density on `(a, ∞)`:
`∫_{t > a} t² φ(t) dt = stdNormalTail a + a φ(a)`. -/
theorem integral_Ioi_sq_mul_gaussianPDFReal_zero_one (a : ℝ) :
    ∫ t in Set.Ioi a, t ^ 2 * gaussianPDFReal 0 1 t =
      stdNormalTail a + a * gaussianPDFReal 0 1 a := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ -t * gaussianPDFReal 0 1 t)
      ((x ^ 2 - 1) * gaussianPDFReal 0 1 x) x := fun x ↦ by
    convert (hasDerivAt_neg x).fun_mul (hasDerivAt_gaussianPDFReal_zero_one x) using 1
    ring
  have htend : Tendsto (fun t : ℝ ↦ -t * gaussianPDFReal 0 1 t) atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ t * rexp (-t ^ 2 / 2)) atTop (𝓝 0) := by
      have hdom : ∀ᶠ t : ℝ in atTop, ‖t * rexp (-t ^ 2 / 2)‖ ≤ rexp (-t / 2) := by
        filter_upwards [eventually_ge_atTop (4 : ℝ)] with t ht
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith),
          abs_of_nonneg (Real.exp_nonneg _)]
        have hle1 : t ≤ rexp (t / 2) := by
          have hexp2 : 1 + t / 2 + (t / 2) ^ 2 / 2 ≤ rexp (t / 2) := by
            have h1 := Real.sum_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ t / 2) 3
            simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
              Nat.factorial] at h1
            norm_num at h1
            linarith
          nlinarith
        have hle2 : rexp (t / 2) * rexp (-t ^ 2 / 2) ≤ rexp (-t / 2) := by
          rw [← Real.exp_add, Real.exp_le_exp]
          nlinarith
        exact (mul_le_mul_of_nonneg_right hle1 (Real.exp_nonneg _)).trans hle2
      have hdecay : Tendsto (fun t : ℝ ↦ rexp (-t / 2)) atTop (𝓝 0) := by
        have hneg : Tendsto (fun t : ℝ ↦ -t / 2) atTop atBot := by
          have h1 := tendsto_neg_atTop_atBot.comp
            (tendsto_id.atTop_div_const (by positivity : (0 : ℝ) < 2))
          simpa only [Function.comp_def, id_eq, neg_div] using h1
        exact Real.tendsto_exp_atBot.comp hneg
      exact squeeze_zero_norm' hdom hdecay
    have hfun : (fun t : ℝ ↦ -t * gaussianPDFReal 0 1 t) =
        fun t : ℝ ↦ -(√(2 * π))⁻¹ * (t * rexp (-t ^ 2 / 2)) := by
      ext t; rw [gaussianPDFReal_zero_one_eq]; ring
    rw [hfun]
    simpa using h0.const_mul (-(√(2 * π))⁻¹)
  have hint_sub : Integrable (fun t : ℝ ↦ (t ^ 2 - 1) * gaussianPDFReal 0 1 t) volume := by
    have hrew : (fun t : ℝ ↦ (t ^ 2 - 1) * gaussianPDFReal 0 1 t) =
        fun t : ℝ ↦ t ^ 2 * gaussianPDFReal 0 1 t - gaussianPDFReal 0 1 t := by
      ext t; ring
    rw [hrew]
    exact integrable_sq_mul_gaussianPDFReal_zero_one.sub (integrable_gaussianPDFReal 0 1)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto (a := a)
    (f := fun t ↦ -t * gaussianPDFReal 0 1 t)
    (f' := fun t ↦ (t ^ 2 - 1) * gaussianPDFReal 0 1 t)
    ((continuous_neg.mul continuous_gaussianPDFReal_zero_one)).continuousWithinAt
    (fun x _ ↦ hderiv x) hint_sub.integrableOn htend
  have hsplit : ∫ t in Set.Ioi a, (t ^ 2 - 1) * gaussianPDFReal 0 1 t =
      (∫ t in Set.Ioi a, t ^ 2 * gaussianPDFReal 0 1 t) - stdNormalTail a := by
    have hrew : (fun t : ℝ ↦ (t ^ 2 - 1) * gaussianPDFReal 0 1 t) =
        fun t : ℝ ↦ t ^ 2 * gaussianPDFReal 0 1 t - gaussianPDFReal 0 1 t := by
      ext t; ring
    rw [hrew, integral_sub integrable_sq_mul_gaussianPDFReal_zero_one.integrableOn
      (integrable_gaussianPDFReal 0 1).integrableOn]
    rfl
  rw [hsplit] at hftc
  linarith

/-- Zeroth truncated moment of the standard normal density on `(a, b]`. -/
lemma integral_Ioc_gaussianPDFReal_zero_one {a b : ℝ} (hab : a ≤ b) :
    ∫ t in Set.Ioc a b, gaussianPDFReal 0 1 t = stdNormalTail a - stdNormalTail b := by
  rw [← intervalIntegral.integral_of_le hab, ← stdNormalTail_sub_eq_intervalIntegral hab]

/-- First truncated moment of the standard normal density on `(a, b]`. -/
lemma integral_Ioc_mul_gaussianPDFReal_zero_one {a b : ℝ} (hab : a ≤ b) :
    ∫ t in Set.Ioc a b, t * gaussianPDFReal 0 1 t =
      gaussianPDFReal 0 1 a - gaussianPDFReal 0 1 b := by
  have hunion : Set.Ioi a = Set.Ioc a b ∪ Set.Ioi b := (Set.Ioc_union_Ioi_eq_Ioi hab).symm
  have hdisj : Disjoint (Set.Ioc a b) (Set.Ioi b) := Set.Ioc_disjoint_Ioi_same
  have h := integral_Ioi_mul_gaussianPDFReal_zero_one a
  rw [hunion, setIntegral_union hdisj measurableSet_Ioi
    integrable_mul_gaussianPDFReal_zero_one.integrableOn
    integrable_mul_gaussianPDFReal_zero_one.integrableOn,
    integral_Ioi_mul_gaussianPDFReal_zero_one b] at h
  linarith

/-- Second truncated moment of the standard normal density on `(a, b]`. -/
lemma integral_Ioc_sq_mul_gaussianPDFReal_zero_one {a b : ℝ} (hab : a ≤ b) :
    ∫ t in Set.Ioc a b, t ^ 2 * gaussianPDFReal 0 1 t =
      (stdNormalTail a - stdNormalTail b) + a * gaussianPDFReal 0 1 a -
        b * gaussianPDFReal 0 1 b := by
  have hunion : Set.Ioi a = Set.Ioc a b ∪ Set.Ioi b := (Set.Ioc_union_Ioi_eq_Ioi hab).symm
  have hdisj : Disjoint (Set.Ioc a b) (Set.Ioi b) := Set.Ioc_disjoint_Ioi_same
  have h := integral_Ioi_sq_mul_gaussianPDFReal_zero_one a
  rw [hunion, setIntegral_union hdisj measurableSet_Ioi
    integrable_sq_mul_gaussianPDFReal_zero_one.integrableOn
    integrable_sq_mul_gaussianPDFReal_zero_one.integrableOn,
    integral_Ioi_sq_mul_gaussianPDFReal_zero_one b] at h
  linarith

private lemma setIntegral_gaussianReal_zero_scale (σ : ℝ)
    {s : Set ℝ} (hs : MeasurableSet s) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ x in s, f x ∂(gaussianReal 0 (.mk (σ ^ 2) (sq_nonneg σ))) =
      ∫ t in ((σ * ·) ⁻¹' s), f (σ * t) * gaussianPDFReal 0 1 t := by
  have hmap : (gaussianReal 0 1).map (σ * ·) =
      gaussianReal 0 (.mk (σ ^ 2) (sq_nonneg σ)) := by
    rw [gaussianReal_map_const_mul σ, mul_zero, mul_one]
  rw [← hmap, ← integral_indicator hs,
    integral_map (by fun_prop) (hf.indicator hs).aestronglyMeasurable,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [smul_eq_mul]
  have hrew : (fun t : ℝ ↦ gaussianPDFReal 0 1 t * (s.indicator f (σ * t))) =
      ((σ * ·) ⁻¹' s).indicator (fun t ↦ f (σ * t) * gaussianPDFReal 0 1 t) := by
    ext t
    by_cases ht : σ * t ∈ s
    · simp [Set.indicator, ht, mul_comm]
    · simp [Set.indicator, ht]
  rw [hrew, integral_indicator (hs.preimage (by fun_prop))]

/-- Zeroth truncated moment of `N(0, σ²)` on `(a, ∞)` (`σ > 0`). -/
theorem integral_Ioi_one_gaussianReal_zero {σ : ℝ} (hσ : 0 < σ) (a : ℝ) :
    ∫ _ in Set.Ioi a, (1 : ℝ) ∂(gaussianReal 0 (.mk (σ ^ 2) (sq_nonneg σ))) =
      stdNormalTail (a / σ) := by
  rw [setIntegral_gaussianReal_zero_scale σ measurableSet_Ioi measurable_const]
  have hpre : (σ * ·) ⁻¹' Set.Ioi a = Set.Ioi (a / σ) := by
    ext t; exact (div_lt_iff₀' hσ).symm
  rw [hpre]
  simp [stdNormalTail]

/-- First truncated moment of `N(0, σ²)` on `(a, ∞)` (`σ > 0`). -/
theorem integral_Ioi_id_gaussianReal_zero {σ : ℝ} (hσ : 0 < σ) (a : ℝ) :
    ∫ x in Set.Ioi a, x ∂(gaussianReal 0 (.mk (σ ^ 2) (sq_nonneg σ))) =
      σ * gaussianPDFReal 0 1 (a / σ) := by
  rw [setIntegral_gaussianReal_zero_scale σ measurableSet_Ioi (f := fun x : ℝ ↦ x) measurable_id]
  have hpre : (σ * ·) ⁻¹' Set.Ioi a = Set.Ioi (a / σ) := by
    ext t; exact (div_lt_iff₀' hσ).symm
  rw [hpre]
  simp_rw [mul_assoc, integral_const_mul, integral_Ioi_mul_gaussianPDFReal_zero_one]

/-- Second truncated moment of `N(0, σ²)` on `(a, ∞)` (`σ > 0`). -/
theorem integral_Ioi_sq_gaussianReal_zero {σ : ℝ} (hσ : 0 < σ) (a : ℝ) :
    ∫ x in Set.Ioi a, x ^ 2 ∂(gaussianReal 0 (.mk (σ ^ 2) (sq_nonneg σ))) =
      σ ^ 2 * (stdNormalTail (a / σ) + (a / σ) * gaussianPDFReal 0 1 (a / σ)) := by
  rw [setIntegral_gaussianReal_zero_scale σ measurableSet_Ioi (by fun_prop)]
  have hpre : (σ * ·) ⁻¹' Set.Ioi a = Set.Ioi (a / σ) := by
    ext t; exact (div_lt_iff₀' hσ).symm
  rw [hpre]
  simp_rw [mul_pow, mul_assoc, integral_const_mul, integral_Ioi_sq_mul_gaussianPDFReal_zero_one]

/-- Zeroth truncated moment of `N(0, σ²)` on `(a, b]` (`σ > 0`, `a ≤ b`). -/
theorem integral_Ioc_one_gaussianReal_zero {σ : ℝ} (hσ : 0 < σ) {a b : ℝ} (hab : a ≤ b) :
    ∫ _ in Set.Ioc a b, (1 : ℝ) ∂(gaussianReal 0 (.mk (σ ^ 2) (sq_nonneg σ))) =
      stdNormalTail (a / σ) - stdNormalTail (b / σ) := by
  rw [setIntegral_gaussianReal_zero_scale σ measurableSet_Ioc measurable_const]
  have hpre : (σ * ·) ⁻¹' Set.Ioc a b = Set.Ioc (a / σ) (b / σ) := by
    ext t
    simp only [Set.mem_preimage, Set.mem_Ioc, div_lt_iff₀' hσ, le_div_iff₀' hσ]
  rw [hpre]
  simpa using integral_Ioc_gaussianPDFReal_zero_one (div_le_div_of_nonneg_right hab hσ.le)

/-- First truncated moment of `N(0, σ²)` on `(a, b]` (`σ > 0`, `a ≤ b`). -/
theorem integral_Ioc_id_gaussianReal_zero {σ : ℝ} (hσ : 0 < σ) {a b : ℝ} (hab : a ≤ b) :
    ∫ x in Set.Ioc a b, x ∂(gaussianReal 0 (.mk (σ ^ 2) (sq_nonneg σ))) =
      σ * (gaussianPDFReal 0 1 (a / σ) - gaussianPDFReal 0 1 (b / σ)) := by
  rw [setIntegral_gaussianReal_zero_scale σ measurableSet_Ioc (f := fun x : ℝ ↦ x) measurable_id]
  have hpre : (σ * ·) ⁻¹' Set.Ioc a b = Set.Ioc (a / σ) (b / σ) := by
    ext t
    simp only [Set.mem_preimage, Set.mem_Ioc, div_lt_iff₀' hσ, le_div_iff₀' hσ]
  rw [hpre]
  simp_rw [mul_assoc, integral_const_mul,
    integral_Ioc_mul_gaussianPDFReal_zero_one (div_le_div_of_nonneg_right hab hσ.le)]

/-- Second truncated moment of `N(0, σ²)` on `(a, b]` (`σ > 0`, `a ≤ b`). -/
theorem integral_Ioc_sq_gaussianReal_zero {σ : ℝ} (hσ : 0 < σ) {a b : ℝ} (hab : a ≤ b) :
    ∫ x in Set.Ioc a b, x ^ 2 ∂(gaussianReal 0 (.mk (σ ^ 2) (sq_nonneg σ))) =
      σ ^ 2 * ((stdNormalTail (a / σ) - stdNormalTail (b / σ)) +
        (a / σ) * gaussianPDFReal 0 1 (a / σ) - (b / σ) * gaussianPDFReal 0 1 (b / σ)) := by
  rw [setIntegral_gaussianReal_zero_scale σ measurableSet_Ioc (by fun_prop)]
  have hpre : (σ * ·) ⁻¹' Set.Ioc a b = Set.Ioc (a / σ) (b / σ) := by
    ext t
    simp only [Set.mem_preimage, Set.mem_Ioc, div_lt_iff₀' hσ, le_div_iff₀' hσ]
  rw [hpre]
  simp_rw [mul_pow, mul_assoc, integral_const_mul,
    integral_Ioc_sq_mul_gaussianPDFReal_zero_one (div_le_div_of_nonneg_right hab hσ.le)]

/-- Exact truncated integral of `(α x + β)²` on `(a, ∞)` under `N(0, σ²)` (`σ > 0`). -/
theorem integral_Ioi_affine_sq_gaussianReal_zero {σ : ℝ} (hσ : 0 < σ) (a α β : ℝ) :
    ∫ x in Set.Ioi a, (α * x + β) ^ 2 ∂(gaussianReal 0 (.mk (σ ^ 2) (sq_nonneg σ))) =
      α ^ 2 * (σ ^ 2 * (stdNormalTail (a / σ) + (a / σ) * gaussianPDFReal 0 1 (a / σ))) +
        2 * α * β * (σ * gaussianPDFReal 0 1 (a / σ)) +
        β ^ 2 * stdNormalTail (a / σ) := by
  set μ := gaussianReal 0 (.mk (σ ^ 2) (sq_nonneg σ))
  have hX : MemLp (id : ℝ → ℝ) 2 μ := memLp_id_gaussianReal 2
  have h1 : IntegrableOn (fun x : ℝ ↦ α ^ 2 * x ^ 2) (Set.Ioi a) μ :=
    (hX.integrable_sq.const_mul _).integrableOn
  have h2 : IntegrableOn (fun x : ℝ ↦ (2 * α * β) * x) (Set.Ioi a) μ :=
    ((hX.integrable one_le_two).const_mul _).integrableOn
  have h3 : IntegrableOn (fun _ : ℝ ↦ β ^ 2 * (1 : ℝ)) (Set.Ioi a) μ :=
    (integrable_const _).integrableOn
  have h12 : IntegrableOn (fun x : ℝ ↦ α ^ 2 * x ^ 2 + (2 * α * β) * x) (Set.Ioi a) μ :=
    h1.add h2
  have hexp : (fun x : ℝ ↦ (α * x + β) ^ 2) =
      fun x ↦ (α ^ 2 * x ^ 2 + (2 * α * β) * x) + β ^ 2 * (1 : ℝ) := by
    ext x; ring
  rw [hexp, integral_add h12 h3, integral_add h1 h2, integral_const_mul,
    integral_const_mul, integral_const_mul]
  dsimp only [μ]
  rw [integral_Ioi_sq_gaussianReal_zero hσ a, integral_Ioi_id_gaussianReal_zero hσ a,
    integral_Ioi_one_gaussianReal_zero hσ a]

/-- Exact truncated integral of `(α x + β)²` on `(a, b]` under `N(0, σ²)` (`σ > 0`, `a ≤ b`). -/
theorem integral_Ioc_affine_sq_gaussianReal_zero {σ : ℝ} (hσ : 0 < σ) {a b : ℝ} (hab : a ≤ b)
    (α β : ℝ) :
    ∫ x in Set.Ioc a b, (α * x + β) ^ 2 ∂(gaussianReal 0 (.mk (σ ^ 2) (sq_nonneg σ))) =
      α ^ 2 * (σ ^ 2 * ((stdNormalTail (a / σ) - stdNormalTail (b / σ)) +
          (a / σ) * gaussianPDFReal 0 1 (a / σ) - (b / σ) * gaussianPDFReal 0 1 (b / σ))) +
        2 * α * β * (σ * (gaussianPDFReal 0 1 (a / σ) - gaussianPDFReal 0 1 (b / σ))) +
        β ^ 2 * (stdNormalTail (a / σ) - stdNormalTail (b / σ)) := by
  set μ := gaussianReal 0 (.mk (σ ^ 2) (sq_nonneg σ))
  have hX : MemLp (id : ℝ → ℝ) 2 μ := memLp_id_gaussianReal 2
  have h1 : IntegrableOn (fun x : ℝ ↦ α ^ 2 * x ^ 2) (Set.Ioc a b) μ :=
    (hX.integrable_sq.const_mul _).integrableOn
  have h2 : IntegrableOn (fun x : ℝ ↦ (2 * α * β) * x) (Set.Ioc a b) μ :=
    ((hX.integrable one_le_two).const_mul _).integrableOn
  have h3 : IntegrableOn (fun _ : ℝ ↦ β ^ 2 * (1 : ℝ)) (Set.Ioc a b) μ :=
    (integrable_const _).integrableOn
  have h12 : IntegrableOn (fun x : ℝ ↦ α ^ 2 * x ^ 2 + (2 * α * β) * x) (Set.Ioc a b) μ :=
    h1.add h2
  have hexp : (fun x : ℝ ↦ (α * x + β) ^ 2) =
      fun x ↦ (α ^ 2 * x ^ 2 + (2 * α * β) * x) + β ^ 2 * (1 : ℝ) := by
    ext x; ring
  rw [hexp, integral_add h12 h3, integral_add h1 h2, integral_const_mul,
    integral_const_mul, integral_const_mul]
  dsimp only [μ]
  rw [integral_Ioc_sq_gaussianReal_zero hσ hab, integral_Ioc_id_gaussianReal_zero hσ hab,
    integral_Ioc_one_gaussianReal_zero hσ hab]

/-! #### Sharp Rational Continued-Fraction Mills-Ratio Bounds -/

/-- **Third convergent Mills-ratio upper bound:** for every `z > 0`,
`stdNormalTail z ≤ (z² + 2) / (z * (z² + 3)) * gaussianPDFReal 0 1 z`. -/
theorem stdNormalTail_le_mills_c3 {z : ℝ} (hz : 0 < z) :
    stdNormalTail z ≤ (z ^ 2 + 2) / (z * (z ^ 2 + 3)) * gaussianPDFReal 0 1 z := by
  set R : ℝ → ℝ := fun t ↦ (t ^ 2 + 2) / (t * (t ^ 2 + 3))
  have hderiv_R : ∀ t : ℝ, 0 < t →
      HasDerivAt R (-(t ^ 4 + 3 * t ^ 2 + 6) / (t ^ 2 * (t ^ 2 + 3) ^ 2)) t := by
    intro t ht
    have hnum : HasDerivAt (fun x : ℝ ↦ x ^ 2 + 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).add_const 2
    have hden : HasDerivAt (fun x : ℝ ↦ x * (x ^ 2 + 3)) (3 * t ^ 2 + 3) t := by
      have h1 := (hasDerivAt_id' t).fun_mul ((hasDerivAt_pow 2 t).add_const 3)
      convert h1 using 1
      ring
    have hne : t * (t ^ 2 + 3) ≠ 0 := by positivity
    convert hnum.fun_div hden hne using 1
    field_simp [ht.ne', (show t ^ 2 + 3 ≠ 0 by positivity)]
    ring
  have hderiv : ∀ t ∈ Set.Ioi z,
      HasDerivAt (fun x : ℝ ↦ -R x * gaussianPDFReal 0 1 x)
        ((1 + 6 / (t ^ 2 * (t ^ 2 + 3) ^ 2)) * gaussianPDFReal 0 1 t) t := by
    intro t ht
    have ht_pos : 0 < t := hz.trans ht
    have h1 := ((hderiv_R t ht_pos).fun_neg).fun_mul (hasDerivAt_gaussianPDFReal_zero_one t)
    convert h1 using 1
    dsimp only [R]
    field_simp [ht_pos.ne', (show t ^ 2 + 3 ≠ 0 by positivity)]
    ring
  have hcont : ContinuousWithinAt (fun x : ℝ ↦ -R x * gaussianPDFReal 0 1 x) (Set.Ici z) z := by
    have hR : ContinuousAt R z := by
      unfold R
      exact (ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity))
    exact ((hR.neg).mul continuous_gaussianPDFReal_zero_one.continuousAt).continuousWithinAt
  have htend : Tendsto (fun x : ℝ ↦ -R x * gaussianPDFReal 0 1 x) atTop (𝓝 0) := by
    have hdom : ∀ᶠ t : ℝ in atTop, ‖-R t * gaussianPDFReal 0 1 t‖ ≤ gaussianPDFReal 0 1 t := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_nonneg (gaussianPDFReal_nonneg 0 1 t)]
      have hR_nn : 0 ≤ R t := by dsimp only [R]; positivity
      have hR_le : R t ≤ 1 := by
        dsimp only [R]
        rw [div_le_one (by positivity)]
        nlinarith
      rw [abs_of_nonneg hR_nn]
      nlinarith [gaussianPDFReal_nonneg 0 1 t]
    exact squeeze_zero_norm' hdom tendsto_gaussianPDFReal_zero_one_atTop
  have hint : IntegrableOn (fun t : ℝ ↦
      (1 + 6 / (t ^ 2 * (t ^ 2 + 3) ^ 2)) * gaussianPDFReal 0 1 t) (Set.Ioi z) volume := by
    refine ((integrable_gaussianPDFReal 0 1).const_mul
      (1 + 6 / (z ^ 2 * (z ^ 2 + 3) ^ 2))).integrableOn.mono' ?_ ?_
    · exact ((measurable_const.add (measurable_const.div
        ((measurable_id.pow_const 2).mul
          (((measurable_id.pow_const 2).add measurable_const).pow_const 2)))).mul
        continuous_gaussianPDFReal_zero_one.measurable).aestronglyMeasurable
    · refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_
      have htz : z < t := ht
      have ht_pos : 0 < t := hz.trans htz
      rw [Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (by positivity) (gaussianPDFReal_nonneg 0 1 t))]
      refine mul_le_mul_of_nonneg_right ?_ (gaussianPDFReal_nonneg 0 1 t)
      have hden : z ^ 2 * (z ^ 2 + 3) ^ 2 ≤ t ^ 2 * (t ^ 2 + 3) ^ 2 := by
        exact mul_le_mul (sq_le_sq' (by linarith) htz.le)
          (sq_le_sq' (by nlinarith) (by nlinarith)) (by positivity) (by positivity)
      linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 6) (by positivity) hden]
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint htend
  have hmono : stdNormalTail z ≤
      ∫ t in Set.Ioi z, (1 + 6 / (t ^ 2 * (t ^ 2 + 3) ^ 2)) * gaussianPDFReal 0 1 t := by
    unfold stdNormalTail
    refine setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn hint
      measurableSet_Ioi fun t ht ↦ ?_
    have ht_pos : 0 < t := hz.trans ht
    have hge : 1 ≤ 1 + 6 / (t ^ 2 * (t ^ 2 + 3) ^ 2) := by
      linarith [show (0 : ℝ) ≤ 6 / (t ^ 2 * (t ^ 2 + 3) ^ 2) by positivity]
    simpa using mul_le_mul_of_nonneg_right hge (gaussianPDFReal_nonneg 0 1 t)
  simpa [R] using hmono.trans_eq hftc

/-- **Fourth convergent Mills-ratio lower bound:** for every `z : ℝ`,
`z * (z² + 5) / (z⁴ + 6 z² + 3) * gaussianPDFReal 0 1 z ≤ stdNormalTail z`. -/
theorem mills_c4_le_stdNormalTail (z : ℝ) :
    z * (z ^ 2 + 5) / (z ^ 4 + 6 * z ^ 2 + 3) * gaussianPDFReal 0 1 z ≤ stdNormalTail z := by
  set R : ℝ → ℝ := fun t ↦ t * (t ^ 2 + 5) / (t ^ 4 + 6 * t ^ 2 + 3)
  have hderiv_R : ∀ t : ℝ,
      HasDerivAt R ((-t ^ 6 - 9 * t ^ 4 - 21 * t ^ 2 + 15) / (t ^ 4 + 6 * t ^ 2 + 3) ^ 2) t := by
    intro t
    have hnum : HasDerivAt (fun x : ℝ ↦ x * (x ^ 2 + 5)) (3 * t ^ 2 + 5) t := by
      have h1 := (hasDerivAt_id' t).fun_mul ((hasDerivAt_pow 2 t).add_const 5)
      convert h1 using 1
      ring
    have hden : HasDerivAt (fun x : ℝ ↦ x ^ 4 + 6 * x ^ 2 + 3) (4 * t ^ 3 + 12 * t) t := by
      have h1 := ((hasDerivAt_pow 4 t).fun_add ((hasDerivAt_pow 2 t).const_mul 6)).add_const 3
      convert h1 using 1
      ring
    have hne : t ^ 4 + 6 * t ^ 2 + 3 ≠ 0 := by positivity
    convert hnum.fun_div hden hne using 1
    ring
  have hderiv : ∀ t ∈ Set.Ioi z,
      HasDerivAt (fun x : ℝ ↦ -R x * gaussianPDFReal 0 1 x)
        ((1 - 24 / (t ^ 4 + 6 * t ^ 2 + 3) ^ 2) * gaussianPDFReal 0 1 t) t := by
    intro t _
    have h1 := ((hderiv_R t).fun_neg).fun_mul (hasDerivAt_gaussianPDFReal_zero_one t)
    convert h1 using 1
    dsimp only [R]
    field_simp [show t ^ 4 + 6 * t ^ 2 + 3 ≠ 0 by positivity]
    ring
  have hcont : ContinuousWithinAt (fun x : ℝ ↦ -R x * gaussianPDFReal 0 1 x) (Set.Ici z) z := by
    have hR : ContinuousAt R z := by
      unfold R
      exact (ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity))
    exact ((hR.neg).mul continuous_gaussianPDFReal_zero_one.continuousAt).continuousWithinAt
  have htend : Tendsto (fun x : ℝ ↦ -R x * gaussianPDFReal 0 1 x) atTop (𝓝 0) := by
    have hdom : ∀ᶠ t : ℝ in atTop, ‖-R t * gaussianPDFReal 0 1 t‖ ≤ gaussianPDFReal 0 1 t := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_nonneg (gaussianPDFReal_nonneg 0 1 t)]
      have hR_nn : 0 ≤ R t := by dsimp only [R]; positivity
      have hR_le : R t ≤ 1 := by
        dsimp only [R]
        rw [div_le_one (by positivity)]
        have h1 : t ^ 3 ≤ t ^ 4 := pow_le_pow_right₀ ht (by norm_num)
        have h2 : 5 * t ≤ 6 * t ^ 2 := by nlinarith
        nlinarith
      rw [abs_of_nonneg hR_nn]
      nlinarith [gaussianPDFReal_nonneg 0 1 t]
    exact squeeze_zero_norm' hdom tendsto_gaussianPDFReal_zero_one_atTop
  have hint : IntegrableOn (fun t : ℝ ↦
      (1 - 24 / (t ^ 4 + 6 * t ^ 2 + 3) ^ 2) * gaussianPDFReal 0 1 t) (Set.Ioi z) volume := by
    refine ((integrable_gaussianPDFReal 0 1).const_mul 4).integrableOn.mono' ?_ ?_
    · exact ((measurable_const.sub (measurable_const.div
        (((measurable_id.pow_const 4).add (measurable_const.mul (measurable_id.pow_const 2))).add
          measurable_const |>.pow_const 2))).mul
        continuous_gaussianPDFReal_zero_one.measurable).aestronglyMeasurable
    · refine (ae_restrict_mem measurableSet_Ioi).mono fun t _ ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 t)]
      refine mul_le_mul_of_nonneg_right ?_ (gaussianPDFReal_nonneg 0 1 t)
      have hfrac_nn : 0 ≤ 24 / (t ^ 4 + 6 * t ^ 2 + 3) ^ 2 := by positivity
      have hfrac_le : 24 / (t ^ 4 + 6 * t ^ 2 + 3) ^ 2 ≤ 3 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
      rw [abs_le]
      constructor <;> linarith
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint htend
  have hmono : ∫ t in Set.Ioi z, (1 - 24 / (t ^ 4 + 6 * t ^ 2 + 3) ^ 2) * gaussianPDFReal 0 1 t ≤
      stdNormalTail z := by
    unfold stdNormalTail
    refine setIntegral_mono_on hint (integrable_gaussianPDFReal 0 1).integrableOn
      measurableSet_Ioi fun t _ ↦ ?_
    have hle : 1 - 24 / (t ^ 4 + 6 * t ^ 2 + 3) ^ 2 ≤ 1 := by
      linarith [show (0 : ℝ) ≤ 24 / (t ^ 4 + 6 * t ^ 2 + 3) ^ 2 by positivity]
    simpa using mul_le_mul_of_nonneg_right hle (gaussianPDFReal_nonneg 0 1 t)
  simpa [R] using hftc.symm.trans_le hmono

/-! #### Gaussian Kernel Monotonicity, Convexity & Antitone-Monotone Decoupling -/

/-- The standard normal density `φ(z)` is antitone on `[0, ∞)`. -/
lemma gaussianPDFReal_zero_one_antitoneOn_Ici_zero :
    AntitoneOn (gaussianPDFReal 0 1) (Set.Ici 0) := by
  intro a ha b hb hab
  simp only [gaussianPDFReal_zero_one_eq]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have ha' : 0 ≤ a := ha
  nlinarith

/-- The standard normal density `φ(z)` is convex on `[1, ∞)`. -/
theorem convexOn_Ici_one_gaussianPDFReal_zero_one :
    ConvexOn ℝ (Set.Ici (1 : ℝ)) (gaussianPDFReal 0 1) := by
  have hderiv2 : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ -x * gaussianPDFReal 0 1 x)
      ((t ^ 2 - 1) * gaussianPDFReal 0 1 t) t := fun t ↦ by
    convert (hasDerivAt_neg t).fun_mul (hasDerivAt_gaussianPDFReal_zero_one t) using 1
    ring
  have hEq : deriv (gaussianPDFReal 0 1) = fun x : ℝ ↦ -x * gaussianPDFReal 0 1 x :=
    funext fun x ↦ (hasDerivAt_gaussianPDFReal_zero_one x).deriv
  refine convexOn_of_deriv2_nonneg (convex_Ici 1)
    continuous_gaussianPDFReal_zero_one.continuousOn
    (fun t _ ↦ (hasDerivAt_gaussianPDFReal_zero_one t).differentiableAt.differentiableWithinAt)
    (fun t _ ↦ by rw [hEq]; exact (hderiv2 t).differentiableAt.differentiableWithinAt)
    fun t ht ↦ ?_
  change 0 ≤ deriv (deriv (gaussianPDFReal 0 1)) t
  rw [hEq, (hderiv2 t).deriv]
  rw [interior_Ici] at ht
  exact mul_nonneg (by nlinarith [Set.mem_Ioi.mp ht]) (gaussianPDFReal_nonneg 0 1 t)

/-- On `[1, ∞)`, the standard normal density is convex, hence bounded above by its secant line. -/
theorem gaussianPDFReal_zero_one_le_secant_of_one_le {a b z : ℝ}
    (ha : 1 ≤ a) (hab : a < b) (hz : z ∈ Set.Icc a b) :
    gaussianPDFReal 0 1 z ≤
      ((b - z) / (b - a)) * gaussianPDFReal 0 1 a +
        ((z - a) / (b - a)) * gaussianPDFReal 0 1 b := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hw1 : 0 ≤ (b - z) / (b - a) := div_nonneg (sub_nonneg.mpr hz.2) hba.le
  have hw2 : 0 ≤ (z - a) / (b - a) := div_nonneg (sub_nonneg.mpr hz.1) hba.le
  have hwsum : (b - z) / (b - a) + (z - a) / (b - a) = 1 := by field_simp [hba.ne']; ring
  have hcomb : (b - z) / (b - a) * a + (z - a) / (b - a) * b = z := by
    field_simp [hba.ne']; ring
  simpa [smul_eq_mul, hcomb] using convexOn_Ici_one_gaussianPDFReal_zero_one.2
    (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr (ha.trans hab.le)) hw1 hw2 hwsum

/-- **Gaussian kernel secant upper bound:** whenever `u ∈ [uL, uR]` with `uL < uR` and `y` is at
distance at least `1` from `[uL, uR]` (i.e. `uR + 1 ≤ y` or `y ≤ uL - 1`), `φ(y - u)` is bounded
above by the secant line interpolating `φ(y - uL)` and `φ(y - uR)`. -/
theorem gaussianPDFReal_sub_le_secant {uL uR u y : ℝ}
    (hLR : uL < uR) (hu : u ∈ Set.Icc uL uR) (hy : uR + 1 ≤ y ∨ y ≤ uL - 1) :
    gaussianPDFReal 0 1 (y - u) ≤
      ((uR - u) / (uR - uL)) * gaussianPDFReal 0 1 (y - uL) +
        ((u - uL) / (uR - uL)) * gaussianPDFReal 0 1 (y - uR) := by
  rcases hy with hyR | hyL
  · have hsec := gaussianPDFReal_zero_one_le_secant_of_one_le
      (a := y - uR) (b := y - uL) (z := y - u)
      (by linarith) (by linarith) ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hw1 : (y - uL - (y - u)) / (y - uL - (y - uR)) = (u - uL) / (uR - uL) := by
      congr 1 <;> ring
    have hw2 : (y - u - (y - uR)) / (y - uL - (y - uR)) = (uR - u) / (uR - uL) := by
      congr 1 <;> ring
    rw [hw1, hw2] at hsec
    linarith
  · have hsec := gaussianPDFReal_zero_one_le_secant_of_one_le
      (a := uL - y) (b := uR - y) (z := u - y)
      (by linarith) (by linarith) ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hw1 : (uR - y - (u - y)) / (uR - y - (uL - y)) = (uR - u) / (uR - uL) := by
      congr 1 <;> ring
    have hw2 : (u - y - (uL - y)) / (uR - y - (uL - y)) = (u - uL) / (uR - uL) := by
      congr 1 <;> ring
    rw [hw1, hw2] at hsec
    have hsub : ∀ a b : ℝ, gaussianPDFReal 0 1 (a - b) = gaussianPDFReal 0 1 (b - a) := fun a b ↦ by
      rw [← gaussianPDFReal_zero_one_neg (b - a)]; congr 1; ring
    rw [hsub y u, hsub y uL, hsub y uR]
    exact hsec

/-- **Antitone–Monotone Kernel Decoupling (right tail):** for `u, u₀ ∈ [uL, uR]`, `y ≥ uR + 1`,
and `g ≥ uR`, `(g - u)²` is antitone in `u` while `φ(y - u)` is monotone and convex in `u`, giving
a decoupled upper bound separating `u` from `(y, g)`. -/
theorem sq_sub_mul_gaussianPDFReal_le_decoupled_right {uL uR u u₀ y g : ℝ}
    (hLR : uL < uR) (hu : u ∈ Set.Icc uL uR) (hu₀ : u₀ ∈ Set.Icc uL uR)
    (hy : uR + 1 ≤ y) (hg : uR ≤ g) :
    (g - u) ^ 2 * gaussianPDFReal 0 1 (y - u) ≤
      (g - u₀) ^ 2 *
          (((uR - u) / (uR - uL)) * gaussianPDFReal 0 1 (y - uL) +
            ((u - uL) / (uR - uL)) * gaussianPDFReal 0 1 (y - uR)) +
        ((u - u₀) ^ 2 - 2 * (g - u₀) * (u - u₀)) * gaussianPDFReal 0 1 (y - u₀) := by
  have hprod_nonpos :
      ((g - u) ^ 2 - (g - u₀) ^ 2) *
        (gaussianPDFReal 0 1 (y - u) - gaussianPDFReal 0 1 (y - u₀)) ≤ 0 := by
    rcases le_total u₀ u with hle | hge
    · have hA : (g - u) ^ 2 ≤ (g - u₀) ^ 2 :=
        sq_le_sq' (by linarith [hu.2, hu₀.2]) (by linarith)
      have hB : gaussianPDFReal 0 1 (y - u₀) ≤ gaussianPDFReal 0 1 (y - u) :=
        gaussianPDFReal_zero_one_antitoneOn_Ici_zero
          (Set.mem_Ici.mpr (by linarith [hu.2])) (Set.mem_Ici.mpr (by linarith [hu₀.2]))
          (by linarith)
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hA) (sub_nonneg.mpr hB)
    · have hA : (g - u₀) ^ 2 ≤ (g - u) ^ 2 :=
        sq_le_sq' (by linarith [hu.2, hu₀.2]) (by linarith)
      have hB : gaussianPDFReal 0 1 (y - u) ≤ gaussianPDFReal 0 1 (y - u₀) :=
        gaussianPDFReal_zero_one_antitoneOn_Ici_zero
          (Set.mem_Ici.mpr (by linarith [hu₀.2])) (Set.mem_Ici.mpr (by linarith [hu.2]))
          (by linarith)
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hA) (sub_nonpos.mpr hB)
  have hdecoup : (g - u) ^ 2 * gaussianPDFReal 0 1 (y - u) ≤
      (g - u₀) ^ 2 * gaussianPDFReal 0 1 (y - u) +
        ((g - u) ^ 2 - (g - u₀) ^ 2) * gaussianPDFReal 0 1 (y - u₀) := by
    linarith
  have hident : (g - u) ^ 2 - (g - u₀) ^ 2 = (u - u₀) ^ 2 - 2 * (g - u₀) * (u - u₀) := by ring
  have hsec := gaussianPDFReal_sub_le_secant hLR hu (Or.inl hy)
  have hmul := mul_le_mul_of_nonneg_left hsec (sq_nonneg (g - u₀))
  linarith [hdecoup, hident, hmul]

/-- **Antitone–Monotone Kernel Decoupling (left tail):** symmetric counterpart for `y ≤ uL - 1`
and `g ≤ uL`, where `(g - u)²` is monotone in `u` while `φ(y - u)` is antitone and convex in `u`. -/
theorem sq_sub_mul_gaussianPDFReal_le_decoupled_left {uL uR u u₀ y g : ℝ}
    (hLR : uL < uR) (hu : u ∈ Set.Icc uL uR) (hu₀ : u₀ ∈ Set.Icc uL uR)
    (hy : y ≤ uL - 1) (hg : g ≤ uL) :
    (g - u) ^ 2 * gaussianPDFReal 0 1 (y - u) ≤
      (g - u₀) ^ 2 *
          (((uR - u) / (uR - uL)) * gaussianPDFReal 0 1 (y - uL) +
            ((u - uL) / (uR - uL)) * gaussianPDFReal 0 1 (y - uR)) +
        ((u - u₀) ^ 2 - 2 * (g - u₀) * (u - u₀)) * gaussianPDFReal 0 1 (y - u₀) := by
  have h := sq_sub_mul_gaussianPDFReal_le_decoupled_right
    (uL := -uR) (uR := -uL) (u := -u) (u₀ := -u₀) (y := -y) (g := -g)
    (by linarith) ⟨by linarith [hu.2], by linarith [hu.1]⟩
    ⟨by linarith [hu₀.2], by linarith [hu₀.1]⟩ (by linarith) (by linarith)
  have hphi : ∀ a b : ℝ, gaussianPDFReal 0 1 (-a - -b) = gaussianPDFReal 0 1 (a - b) :=
    fun a b ↦ by rw [← gaussianPDFReal_zero_one_neg (a - b)]; congr 1; ring
  have hw1 : (-uL - -u) / (-uL - -uR) = (u - uL) / (uR - uL) := by congr 1 <;> ring
  have hw2 : (-u - -uR) / (-uL - -uR) = (uR - u) / (uR - uL) := by congr 1 <;> ring
  rw [hphi y u, hphi y uR, hphi y uL, hphi y u₀, hw1, hw2] at h
  linarith [show (-g - -u) ^ 2 = (g - u) ^ 2 by ring,
    show (-g - -u₀) ^ 2 = (g - u₀) ^ 2 by ring,
    show (-u - -u₀) ^ 2 - 2 * (-g - -u₀) * (-u - -u₀) =
      (u - u₀) ^ 2 - 2 * (g - u₀) * (u - u₀) by ring]

/-! #### Cancellation-Free Gaussian Ramp Integral Upper Bounds -/

/-- Exact antiderivative polynomial `Q(t)` satisfying
`(-Q(t) * exp (-v * t))' = (c * t + δ)² * (1 - t² / 2 + t⁴ / 8) * exp (-v * t)`. -/
noncomputable def rampExpPolyQ (v c δ t : ℝ) : ℝ :=
  ((c * t + δ) ^ 2 * (t ^ 4 - 4 * t ^ 2 + 8) / 8) / v +
    ((c * t + δ) * (3 * c * t ^ 4 - 8 * c * t ^ 2 + 8 * c + 2 * δ * t ^ 3 - 4 * δ * t) / 4) /
      v ^ 2 +
    ((15 * c ^ 2 * t ^ 4 - 24 * c ^ 2 * t ^ 2 + 8 * c ^ 2 + 20 * c * δ * t ^ 3 -
        24 * c * δ * t + 6 * δ ^ 2 * t ^ 2 - 4 * δ ^ 2) / 4) / v ^ 3 +
    (3 * (5 * c ^ 2 * t ^ 3 - 4 * c ^ 2 * t + 5 * c * δ * t ^ 2 - 2 * c * δ + δ ^ 2 * t)) /
      v ^ 4 +
    (3 * (15 * c ^ 2 * t ^ 2 - 4 * c ^ 2 + 10 * c * δ * t + δ ^ 2)) / v ^ 5 +
    (30 * c * (3 * c * t + δ)) / v ^ 6 +
    (90 * c ^ 2) / v ^ 7

private lemma exp_neg_sq_div_two_le_quartic (t : ℝ) :
    rexp (-t ^ 2 / 2) ≤ 1 - t ^ 2 / 2 + t ^ 4 / 8 := by
  have hpoly : ∀ u : ℝ, 0 ≤ u → rexp (-u) ≤ 1 - u + u ^ 2 / 2 := by
    intro u hu
    set g : ℝ → ℝ := fun x ↦ 1 - x + x ^ 2 / 2 - rexp (-x)
    have hdg1 : ∀ x : ℝ, HasDerivAt g (-1 + x + rexp (-x)) x := by
      intro x
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s + s ^ 2 / 2) (-1 + x) x := by
        have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) x x := by
          convert (hasDerivAt_pow 2 x).div_const 2 using 1; ring
        convert ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)).fun_add hsq using 1; ring
      have h2 : HasDerivAt (fun s : ℝ ↦ rexp (-s)) (-rexp (-x)) x := by
        simpa using (hasDerivAt_neg x).exp
      convert h1.sub h2 using 1; ring
    have hdiff : Differentiable ℝ g := fun x ↦ (hdg1 x).differentiableAt
    have hmono : MonotoneOn g (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hdiff.continuous.continuousOn
        hdiff.differentiableOn fun x hx ↦ ?_
      rw [(hdg1 x).deriv]
      linarith [Real.add_one_le_exp (-x)]
    have h0 : g 0 = 0 := by simp [g]
    have hge := hmono Set.self_mem_Ici hu hu
    dsimp only [g] at hge h0
    linarith
  have h := hpoly (t ^ 2 / 2) (by positivity)
  have heq : -(t ^ 2 / 2) = -t ^ 2 / 2 := by ring
  rw [heq] at h
  linarith

private lemma integral_Ioc_ramp_exp_le {v L c δ : ℝ} (hv : 0 < v) (hL : 0 ≤ L) :
    ∫ t in (0 : ℝ)..L, (c * t + δ) ^ 2 * rexp (-(v + t) ^ 2 / 2) ≤
      rexp (-v ^ 2 / 2) * (rampExpPolyQ v c δ 0 - rampExpPolyQ v c δ L * rexp (-v * L)) := by
  have hpt : ∀ t : ℝ, (c * t + δ) ^ 2 * rexp (-(v + t) ^ 2 / 2) ≤
      rexp (-v ^ 2 / 2) *
        ((c * t + δ) ^ 2 * (1 - t ^ 2 / 2 + t ^ 4 / 8) * rexp (-v * t)) := by
    intro t
    have hsplit : rexp (-(v + t) ^ 2 / 2) =
        rexp (-v ^ 2 / 2) * (rexp (-t ^ 2 / 2) * rexp (-v * t)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    rw [hsplit]
    have hq := exp_neg_sq_div_two_le_quartic t
    have h1 := mul_le_mul_of_nonneg_right hq (Real.exp_nonneg (-v * t))
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (c * t + δ))
    have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg (-v ^ 2 / 2))
    linarith
  have hmono := intervalIntegral.integral_mono_on hL
    (Continuous.intervalIntegrable (μ := volume) (by fun_prop) _ _)
    (Continuous.intervalIntegrable (μ := volume) (by fun_prop) _ _)
    fun t _ ↦ hpt t
  refine hmono.trans_eq ?_
  rw [intervalIntegral.integral_const_mul]
  congr 1
  have hderiv_Q : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ -rampExpPolyQ v c δ s * rexp (-v * s))
        ((c * t + δ) ^ 2 * (1 - t ^ 2 / 2 + t ^ 4 / 8) * rexp (-v * t)) t := by
    intro t
    have hdQ : HasDerivAt (rampExpPolyQ v c δ)
        (v * rampExpPolyQ v c δ t - (c * t + δ) ^ 2 * (1 - t ^ 2 / 2 + t ^ 4 / 8)) t := by
      unfold rampExpPolyQ
      have h0 : HasDerivAt
          (fun s : ℝ ↦ ((c * s + δ) ^ 2 * (s ^ 4 - 4 * s ^ 2 + 8) / 8) / v)
          (((c * t + δ) * (3 * c * t ^ 4 - 8 * c * t ^ 2 + 8 * c +
            2 * δ * t ^ 3 - 4 * δ * t) / 4) / v) t := by
        have hlin : HasDerivAt (fun s : ℝ ↦ c * s + δ) c t := by
          simpa using ((hasDerivAt_id' t).const_mul c).add_const δ
        have hp1 : HasDerivAt (fun s : ℝ ↦ (c * s + δ) ^ 2) (2 * (c * t + δ) * c) t := by
          convert hlin.fun_pow 2 using 1; ring
        have hp2 : HasDerivAt (fun s : ℝ ↦ s ^ 4 - 4 * s ^ 2 + 8) (4 * t ^ 3 - 8 * t) t := by
          have h := ((hasDerivAt_pow 4 t).fun_sub ((hasDerivAt_pow 2 t).const_mul 4)).add_const 8
          convert h using 1; ring
        convert ((hp1.fun_mul hp2).div_const 8).div_const v using 1
        ring
      have h1 : HasDerivAt
          (fun s : ℝ ↦ ((c * s + δ) * (3 * c * s ^ 4 - 8 * c * s ^ 2 + 8 * c +
            2 * δ * s ^ 3 - 4 * δ * s) / 4) / v ^ 2)
          (((15 * c ^ 2 * t ^ 4 - 24 * c ^ 2 * t ^ 2 + 8 * c ^ 2 + 20 * c * δ * t ^ 3 -
            24 * c * δ * t + 6 * δ ^ 2 * t ^ 2 - 4 * δ ^ 2) / 4) / v ^ 2) t := by
        have hlin : HasDerivAt (fun s : ℝ ↦ c * s + δ) c t := by
          simpa using ((hasDerivAt_id' t).const_mul c).add_const δ
        have hp2 : HasDerivAt
            (fun s : ℝ ↦ 3 * c * s ^ 4 - 8 * c * s ^ 2 + 8 * c + 2 * δ * s ^ 3 - 4 * δ * s)
            (12 * c * t ^ 3 - 16 * c * t + 6 * δ * t ^ 2 - 4 * δ) t := by
          have h := (((((hasDerivAt_pow 4 t).const_mul (3 * c)).fun_sub
            ((hasDerivAt_pow 2 t).const_mul (8 * c))).add_const (8 * c)).fun_add
            ((hasDerivAt_pow 3 t).const_mul (2 * δ))).fun_sub ((hasDerivAt_id' t).const_mul (4 * δ))
          convert h using 1; ring
        convert ((hlin.fun_mul hp2).div_const 4).div_const (v ^ 2) using 1
        ring
      have h2 : HasDerivAt
          (fun s : ℝ ↦ ((15 * c ^ 2 * s ^ 4 - 24 * c ^ 2 * s ^ 2 + 8 * c ^ 2 +
            20 * c * δ * s ^ 3 - 24 * c * δ * s + 6 * δ ^ 2 * s ^ 2 - 4 * δ ^ 2) / 4) / v ^ 3)
          ((3 * (5 * c ^ 2 * t ^ 3 - 4 * c ^ 2 * t + 5 * c * δ * t ^ 2 -
            2 * c * δ + δ ^ 2 * t)) / v ^ 3) t := by
        have h := (((((((hasDerivAt_pow 4 t).const_mul (15 * c ^ 2)).fun_sub
          ((hasDerivAt_pow 2 t).const_mul (24 * c ^ 2))).add_const (8 * c ^ 2)).fun_add
          ((hasDerivAt_pow 3 t).const_mul (20 * c * δ))).fun_sub
          ((hasDerivAt_id' t).const_mul (24 * c * δ))).fun_add
          ((hasDerivAt_pow 2 t).const_mul (6 * δ ^ 2))).sub_const (4 * δ ^ 2)
        convert (h.div_const 4).div_const (v ^ 3) using 1
        ring
      have h3 : HasDerivAt
          (fun s : ℝ ↦ (3 * (5 * c ^ 2 * s ^ 3 - 4 * c ^ 2 * s + 5 * c * δ * s ^ 2 -
            2 * c * δ + δ ^ 2 * s)) / v ^ 4)
          ((3 * (15 * c ^ 2 * t ^ 2 - 4 * c ^ 2 + 10 * c * δ * t + δ ^ 2)) / v ^ 4) t := by
        have h := (((((hasDerivAt_pow 3 t).const_mul (5 * c ^ 2)).fun_sub
          ((hasDerivAt_id' t).const_mul (4 * c ^ 2))).fun_add
          ((hasDerivAt_pow 2 t).const_mul (5 * c * δ))).sub_const (2 * c * δ)).fun_add
          ((hasDerivAt_id' t).const_mul (δ ^ 2))
        convert (h.const_mul 3).div_const (v ^ 4) using 1
        ring
      have h4 : HasDerivAt
          (fun s : ℝ ↦ (3 * (15 * c ^ 2 * s ^ 2 - 4 * c ^ 2 + 10 * c * δ * s + δ ^ 2)) / v ^ 5)
          ((30 * c * (3 * c * t + δ)) / v ^ 5) t := by
        have h := ((((hasDerivAt_pow 2 t).const_mul (15 * c ^ 2)).sub_const (4 * c ^ 2)).fun_add
          ((hasDerivAt_id' t).const_mul (10 * c * δ))).add_const (δ ^ 2)
        convert (h.const_mul 3).div_const (v ^ 5) using 1
        ring
      have h5 : HasDerivAt
          (fun s : ℝ ↦ (30 * c * (3 * c * s + δ)) / v ^ 6)
          ((90 * c ^ 2) / v ^ 6) t := by
        have h := (((hasDerivAt_id' t).const_mul (3 * c)).add_const δ).const_mul (30 * c)
        convert h.div_const (v ^ 6) using 1
        ring
      have h6 : HasDerivAt (fun _ : ℝ ↦ (90 * c ^ 2) / v ^ 7) 0 t := hasDerivAt_const t _
      convert (((((h0.fun_add h1).fun_add h2).fun_add h3).fun_add h4).fun_add h5).fun_add h6
        using 1
      field_simp [hv.ne']
      ring
    have hdE : HasDerivAt (fun s : ℝ ↦ rexp (-v * s)) (-v * rexp (-v * t)) t := by
      have h := ((hasDerivAt_id' t).const_mul (-v)).exp
      convert h using 1
      ring
    convert (hdQ.fun_neg).fun_mul hdE using 1
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := L)
    (fun t _ ↦ hderiv_Q t) (Continuous.intervalIntegrable (μ := volume) (by fun_prop) 0 L)
  rw [hftc]
  simp only [mul_zero, Real.exp_zero, mul_one]
  ring

/-- **Cancellation-free ramp integral upper bound (right of `u`):** for `u < y₁ ≤ y₂` and any
`c, d, u₀ : ℝ`, bounds `∫_{y₁}^{y₂} (c y + d - u₀)² φ(y - u) dy` using
`exp (-t² / 2) ≤ 1 - t² / 2 + t⁴ / 8`. -/
theorem integral_Ioc_affine_sq_mul_gaussianPDFReal_le_right {y₁ y₂ u : ℝ}
    (hy : y₁ ≤ y₂) (hu : u < y₁) (c d u₀ : ℝ) :
    ∫ y in Set.Ioc y₁ y₂, (c * y + d - u₀) ^ 2 * gaussianPDFReal 0 1 (y - u) ≤
      gaussianPDFReal 0 1 (y₁ - u) *
        (rampExpPolyQ (y₁ - u) c (c * y₁ + d - u₀) 0 -
          rampExpPolyQ (y₁ - u) c (c * y₁ + d - u₀) (y₂ - y₁) *
            rexp (-(y₁ - u) * (y₂ - y₁))) := by
  rw [← intervalIntegral.integral_of_le hy]
  have hshift : ∫ y in y₁..y₂, (c * y + d - u₀) ^ 2 * gaussianPDFReal 0 1 (y - u) =
      ∫ t in (0 : ℝ)..(y₂ - y₁),
        (c * (t + y₁) + d - u₀) ^ 2 * gaussianPDFReal 0 1 (t + y₁ - u) := by
    have h := intervalIntegral.integral_comp_add_right
      (f := fun y : ℝ ↦ (c * y + d - u₀) ^ 2 * gaussianPDFReal 0 1 (y - u)) y₁
      (a := 0) (b := y₂ - y₁)
    simpa [zero_add, sub_add_cancel] using h.symm
  rw [hshift]
  have hrew : (fun t : ℝ ↦ (c * (t + y₁) + d - u₀) ^ 2 * gaussianPDFReal 0 1 (t + y₁ - u)) =
      fun t : ℝ ↦ (√(2 * π))⁻¹ *
        ((c * t + (c * y₁ + d - u₀)) ^ 2 * rexp (-((y₁ - u) + t) ^ 2 / 2)) := by
    ext t
    rw [gaussianPDFReal_zero_one_eq]
    have h1 : c * (t + y₁) + d - u₀ = c * t + (c * y₁ + d - u₀) := by ring
    have h2 : -(t + y₁ - u) ^ 2 / 2 = -((y₁ - u) + t) ^ 2 / 2 := by ring
    rw [h1, h2]
    ring
  rw [hrew, intervalIntegral.integral_const_mul, gaussianPDFReal_zero_one_eq, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (integral_Ioc_ramp_exp_le (sub_pos.mpr hu) (sub_nonneg.mpr hy)) (by positivity)

/-- **Cancellation-free ramp integral upper bound (left of `u`):** symmetric counterpart for
`y₁ ≤ y₂ < u`. -/
theorem integral_Ioc_affine_sq_mul_gaussianPDFReal_le_left {y₁ y₂ u : ℝ}
    (hy : y₁ ≤ y₂) (hu : y₂ < u) (c d u₀ : ℝ) :
    ∫ y in Set.Ioc y₁ y₂, (c * y + d - u₀) ^ 2 * gaussianPDFReal 0 1 (y - u) ≤
      gaussianPDFReal 0 1 (u - y₂) *
        (rampExpPolyQ (u - y₂) (-c) (c * y₂ + d - u₀) 0 -
          rampExpPolyQ (u - y₂) (-c) (c * y₂ + d - u₀) (y₂ - y₁) *
            rexp (-(u - y₂) * (y₂ - y₁))) := by
  rw [← intervalIntegral.integral_of_le hy]
  have hshift : ∫ y in y₁..y₂, (c * y + d - u₀) ^ 2 * gaussianPDFReal 0 1 (y - u) =
      ∫ t in (0 : ℝ)..(y₂ - y₁),
        (c * (y₂ - t) + d - u₀) ^ 2 * gaussianPDFReal 0 1 (y₂ - t - u) := by
    have h := intervalIntegral.integral_comp_sub_left
      (f := fun y : ℝ ↦ (c * y + d - u₀) ^ 2 * gaussianPDFReal 0 1 (y - u)) y₂
      (a := 0) (b := y₂ - y₁)
    simpa [sub_zero, sub_sub_cancel] using h.symm
  rw [hshift]
  have hrew : (fun t : ℝ ↦ (c * (y₂ - t) + d - u₀) ^ 2 * gaussianPDFReal 0 1 (y₂ - t - u)) =
      fun t : ℝ ↦ (√(2 * π))⁻¹ *
        (((-c) * t + (c * y₂ + d - u₀)) ^ 2 * rexp (-((u - y₂) + t) ^ 2 / 2)) := by
    ext t
    rw [gaussianPDFReal_zero_one_eq]
    have h1 : c * (y₂ - t) + d - u₀ = (-c) * t + (c * y₂ + d - u₀) := by ring
    have h2 : -(y₂ - t - u) ^ 2 / 2 = -((u - y₂) + t) ^ 2 / 2 := by ring
    rw [h1, h2]
    ring
  rw [hrew, intervalIntegral.integral_const_mul, gaussianPDFReal_zero_one_eq, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (integral_Ioc_ramp_exp_le (sub_pos.mpr hu) (sub_nonneg.mpr hy)) (by positivity)

/-! #### Shifted Standard Normal Tail Integrals & Conditional Risk Form -/

/-- Shifted Lebesgue-integral representation of `gaussianCondRisk g u`:
`E[(u - g(u + V))²] = ∫ y, (g y - u)² * φ(y - u) dy`. -/
lemma gaussianCondRisk_eq_integral_shift (g : ℝ → ℝ) (u : ℝ) :
    gaussianCondRisk g u = ∫ y, (g y - u) ^ 2 * gaussianPDFReal 0 1 (y - u) := by
  unfold gaussianCondRisk
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [smul_eq_mul]
  have hshift := integral_add_right_eq_self (μ := volume)
    (fun y : ℝ ↦ (g y - u) ^ 2 * gaussianPDFReal 0 1 (y - u)) u
  rw [← hshift]
  congr 1; ext v
  have h1 : (u - g (u + v)) ^ 2 = (g (v + u) - u) ^ 2 := by rw [add_comm u v]; ring
  rw [h1, add_sub_cancel_right, mul_comm]

lemma integrable_gaussianPDFReal_zero_one_sub (u : ℝ) :
    Integrable (fun y : ℝ ↦ gaussianPDFReal 0 1 (y - u)) volume :=
  (integrable_gaussianPDFReal 0 1).comp_sub_right u

lemma integral_Ioi_gaussianPDFReal_zero_one_sub (u a : ℝ) :
    ∫ y in Set.Ioi a, gaussianPDFReal 0 1 (y - u) = stdNormalTail (a - u) := by
  rw [← integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self
      (fun y : ℝ ↦ (Set.Ioi a).indicator (fun t ↦ gaussianPDFReal 0 1 (t - u)) y) u]
  have hrew : (fun t : ℝ ↦ (Set.Ioi a).indicator (fun x ↦ gaussianPDFReal 0 1 (x - u)) (t + u)) =
      (Set.Ioi (a - u)).indicator (gaussianPDFReal 0 1) := by
    ext t
    have hiff : a < t + u ↔ a - u < t := by constructor <;> intro h <;> linarith
    by_cases ht : a - u < t
    · simp [Set.indicator, ht, hiff.mpr ht]
    · simp [Set.indicator, ht, mt hiff.mp ht]
  rw [hrew, integral_indicator measurableSet_Ioi]
  rfl

lemma integral_Iic_gaussianPDFReal_zero_one_sub (u a : ℝ) :
    ∫ y in Set.Iic a, gaussianPDFReal 0 1 (y - u) = stdNormalTail (u - a) := by
  rw [← integral_indicator measurableSet_Iic,
    ← integral_add_right_eq_self
      (fun y : ℝ ↦ (Set.Iic a).indicator (fun t ↦ gaussianPDFReal 0 1 (t - u)) y) u]
  have hrew : (fun t : ℝ ↦ (Set.Iic a).indicator (fun x ↦ gaussianPDFReal 0 1 (x - u)) (t + u)) =
      (Set.Iic (a - u)).indicator (gaussianPDFReal 0 1) := by
    ext t
    have hiff : t + u ≤ a ↔ t ≤ a - u := by constructor <;> intro h <;> linarith
    by_cases ht : t ≤ a - u
    · simp [Set.indicator, ht, hiff.mpr ht]
    · simp [Set.indicator, ht, mt hiff.mp ht]
  rw [hrew, integral_indicator measurableSet_Iic]
  have h1 := integral_Iic_gaussianPDFReal_zero (σ := 1) one_pos (a - u)
  simpa [div_one, neg_sub] using h1

lemma integral_Ioc_gaussianPDFReal_zero_one_sub {a b : ℝ} (hab : a ≤ b) (u : ℝ) :
    ∫ y in Set.Ioc a b, gaussianPDFReal 0 1 (y - u) =
      stdNormalTail (a - u) - stdNormalTail (b - u) := by
  have hunion : Set.Ioi a = Set.Ioc a b ∪ Set.Ioi b := (Set.Ioc_union_Ioi_eq_Ioi hab).symm
  have hdisj : Disjoint (Set.Ioc a b) (Set.Ioi b) := Set.Ioc_disjoint_Ioi_same
  have h := integral_Ioi_gaussianPDFReal_zero_one_sub u a
  rw [hunion, setIntegral_union hdisj measurableSet_Ioi
    (integrable_gaussianPDFReal_zero_one_sub u).integrableOn
    (integrable_gaussianPDFReal_zero_one_sub u).integrableOn,
    integral_Ioi_gaussianPDFReal_zero_one_sub u b] at h
  linarith

lemma integral_Ioc_gaussianPDFReal_zero_one_sub_le_right {a b : ℝ} (hab : a ≤ b) (u : ℝ) :
    ∫ y in Set.Ioc a b, gaussianPDFReal 0 1 (y - u) ≤ stdNormalTail (a - u) := by
  rw [integral_Ioc_gaussianPDFReal_zero_one_sub hab u]
  linarith [stdNormalTail_nonneg (b - u)]

lemma integral_Ioc_gaussianPDFReal_zero_one_sub_le_left {a b : ℝ} (hab : a ≤ b) (u : ℝ) :
    ∫ y in Set.Ioc a b, gaussianPDFReal 0 1 (y - u) ≤ stdNormalTail (u - b) := by
  rw [integral_Ioc_gaussianPDFReal_zero_one_sub hab u]
  have h1 : stdNormalTail (a - u) ≤ 1 := stdNormalTail_le_one _
  have h2 : stdNormalTail (u - b) = 1 - stdNormalTail (b - u) := by
    rw [show u - b = -(b - u) by ring, stdNormalTail_neg]
  linarith

/-- The standard normal upper tail decays to `0` at `+∞`. -/
theorem tendsto_stdNormalTail_atTop : Tendsto stdNormalTail atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall stdNormalTail_nonneg) ?_
    tendsto_gaussianPDFReal_zero_one_atTop
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
  have hz_pos : 0 < z := lt_of_lt_of_le zero_lt_one hz
  calc
    stdNormalTail z
      ≤ (√(2 * π) * z)⁻¹ * rexp (-z ^ 2 / 2) := stdNormalTail_le_mills hz_pos
    _ ≤ (√(2 * π) * 1)⁻¹ * rexp (-z ^ 2 / 2) := by
        gcongr
    _ = gaussianPDFReal 0 1 z := by
        rw [gaussianPDFReal_zero_one_eq, mul_one]

/-- Zeroth truncated moment of `N(0, σ²)` on `(-∞, a]` (`σ > 0`). -/
theorem integral_Iic_one_gaussianReal_zero {σ : ℝ} (hσ : 0 < σ) (a : ℝ) :
    ∫ _ in Set.Iic a, (1 : ℝ) ∂(gaussianReal 0 (.mk (σ ^ 2) (sq_nonneg σ))) =
      stdNormalTail (-a / σ) := by
  have hv : (NNReal.mk (σ ^ 2) (sq_nonneg σ)) ≠ 0 := by
    intro h0
    have : σ ^ 2 = 0 := congr_arg NNReal.toReal h0
    exact hσ.ne' (sq_eq_zero_iff.mp this)
  rw [← integral_indicator measurableSet_Iic, integral_gaussianReal_eq_integral_smul hv]
  simp_rw [smul_eq_mul]
  have hrew : (fun x : ℝ ↦ gaussianPDFReal 0 (.mk (σ ^ 2) (sq_nonneg σ)) x *
      (Set.Iic a).indicator (fun _ ↦ (1 : ℝ)) x) =
      (Set.Iic a).indicator (gaussianPDFReal 0 (.mk (σ ^ 2) (sq_nonneg σ))) := by
    ext x; by_cases hx : x ∈ Set.Iic a <;> simp [Set.indicator, hx]
  rw [hrew, integral_indicator measurableSet_Iic, integral_Iic_gaussianPDFReal_zero hσ a]

/-- First truncated moment of `N(0, σ²)` on `(-∞, a]` (`σ > 0`). -/
theorem integral_Iic_id_gaussianReal_zero {σ : ℝ} (hσ : 0 < σ) (a : ℝ) :
    ∫ x in Set.Iic a, x ∂(gaussianReal 0 (.mk (σ ^ 2) (sq_nonneg σ))) =
      -σ * gaussianPDFReal 0 1 (a / σ) := by
  set μ : Measure ℝ := gaussianReal 0 (.mk (σ ^ 2) (sq_nonneg σ))
  have hX : Integrable (fun x : ℝ ↦ x) μ := (memLp_id_gaussianReal 2).integrable one_le_two
  have hadd := integral_add_compl (s := Set.Ioi a) measurableSet_Ioi hX
  rw [Set.compl_Ioi, integral_id_gaussianReal, integral_Ioi_id_gaussianReal_zero hσ a] at hadd
  linarith

/-- Second truncated moment of `N(0, σ²)` on `(-∞, a]` (`σ > 0`). -/
theorem integral_Iic_sq_gaussianReal_zero {σ : ℝ} (hσ : 0 < σ) (a : ℝ) :
    ∫ x in Set.Iic a, x ^ 2 ∂(gaussianReal 0 (.mk (σ ^ 2) (sq_nonneg σ))) =
      σ ^ 2 * (stdNormalTail (-a / σ) - (a / σ) * gaussianPDFReal 0 1 (a / σ)) := by
  set μ : Measure ℝ := gaussianReal 0 (.mk (σ ^ 2) (sq_nonneg σ))
  have hX2 : Integrable (fun x : ℝ ↦ x ^ 2) μ := (memLp_id_gaussianReal 2).integrable_sq
  have hcompl : (Set.Ioi a)ᶜ = Set.Iic a := Set.compl_Ioi
  have htot : ∫ x, x ^ 2 ∂μ = σ ^ 2 := by
    have hvar : Var[id; μ] = σ ^ 2 := by simp [μ]
    rw [variance_eq_integral measurable_id.aemeasurable] at hvar
    simpa [μ] using hvar
  have hadd := integral_add_compl (s := Set.Ioi a) measurableSet_Ioi hX2
  rw [hcompl, htot, integral_Ioi_sq_gaussianReal_zero hσ a] at hadd
  have htail := stdNormalTail_add_neg (a / σ)
  have hneg : -(a / σ) = -a / σ := (neg_div σ a).symm
  rw [hneg] at htail
  nlinarith

/-! #### Bivariate Gaussian Exponential-Quadratic Integrability -/

private lemma integrable_exp_quad_prod_gaussianReal_pos {σ a α ε : ℝ} (hσ : 0 < σ)
    (hα : α < 1 / (2 * (a ^ 2 * σ ^ 2 + 1)))
    (hε : ε < (1 - 2 * α * (a ^ 2 * σ ^ 2 + 1)) / (2 * (1 - 2 * α * a ^ 2 * σ ^ 2))) :
    Integrable (fun p : ℝ × ℝ ↦ rexp (ε * p.2 ^ 2 + α * (a * p.1 + p.2) ^ 2))
      ((gaussianReal 0 (.mk (σ ^ 2) (sq_nonneg σ))).prod (gaussianReal 0 1)) := by
  set μ : Measure ℝ := gaussianReal 0 (.mk (σ ^ 2) (sq_nonneg σ))
  set ν : Measure ℝ := gaussianReal 0 1
  have hv : (NNReal.mk (σ ^ 2) (sq_nonneg σ)) ≠ 0 := by
    intro h0
    have : σ ^ 2 = 0 := congr_arg NNReal.toReal h0
    exact hσ.ne' (sq_eq_zero_iff.mp this)
  have h1 : 2 * α * (a ^ 2 * σ ^ 2 + 1) < 1 := by
    have hpos : 0 < 2 * (a ^ 2 * σ ^ 2 + 1) := by positivity
    have hlt := (lt_div_iff₀ hpos).mp hα
    linarith
  have hden_pos : 0 < 1 - 2 * α * a ^ 2 * σ ^ 2 := by
    by_cases hα0 : 0 ≤ α
    · nlinarith
    · have hle : α * (a ^ 2 * σ ^ 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hα0) (by positivity)
      linarith
  have hnum_pos : 0 < 1 - 2 * α * (a ^ 2 * σ ^ 2 + 1) := by linarith
  set A : ℝ := (1 - 2 * α * a ^ 2 * σ ^ 2) / (2 * σ ^ 2)
  set c₀ : ℝ := (1 - 2 * α * (a ^ 2 * σ ^ 2 + 1)) / (2 * (1 - 2 * α * a ^ 2 * σ ^ 2))
  set c₁ : ℝ := c₀ - ε
  set m : ℝ := α * a / A
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  have hc₁_pos : 0 < c₁ := sub_pos.mpr hε
  -- Exact completing-the-square algebraic identity in `(x, v)`
  have hsq_id : ∀ x v : ℝ,
      -(x ^ 2 / (2 * σ ^ 2)) + (ε * v ^ 2 + α * (a * x + v) ^ 2) =
        -A * (x - m * v) ^ 2 + (1 / 2 - c₁) * v ^ 2 := by
    intro x v
    have hA_ne : A ≠ 0 := hA_pos.ne'
    have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
    have hden_ne : 1 - 2 * α * a ^ 2 * σ ^ 2 ≠ 0 := hden_pos.ne'
    have h1_id : -A * (x - m * v) ^ 2 =
        -A * x ^ 2 + 2 * α * a * x * v - α ^ 2 * a ^ 2 / A * v ^ 2 := by
      dsimp only [m]; field_simp [hA_ne]; ring
    have h2_id : α ^ 2 * a ^ 2 / A + c₀ = 1 / 2 - α := by
      dsimp only [A, c₀]
      have hden_ne' : 2 * (1 - 2 * α * a ^ 2 * σ ^ 2) ≠ 0 := mul_ne_zero two_ne_zero hden_ne
      rw [div_div_eq_mul_div]
      have hmul : α ^ 2 * a ^ 2 * (2 * σ ^ 2) / (1 - 2 * α * a ^ 2 * σ ^ 2) =
          (4 * α ^ 2 * a ^ 2 * σ ^ 2) / (2 * (1 - 2 * α * a ^ 2 * σ ^ 2)) := by
        rw [div_eq_div_iff hden_ne hden_ne']; ring
      rw [hmul, ← add_div, div_eq_iff hden_ne']
      ring
    have h3_id : -A * x ^ 2 = -(x ^ 2 / (2 * σ ^ 2)) + α * a ^ 2 * x ^ 2 := by
      dsimp only [A]; field_simp [hσ2]; ring
    dsimp only [c₁]
    rw [h1_id, h3_id]
    have hv_eq : -(α ^ 2 * a ^ 2 / A) * v ^ 2 + (1 / 2 - (c₀ - ε)) * v ^ 2 =
        (ε + α) * v ^ 2 := by
      have hm := congr_arg (fun t : ℝ ↦ t * v ^ 2) h2_id
      linarith
    calc
      -(x ^ 2 / (2 * σ ^ 2)) + (ε * v ^ 2 + α * (a * x + v) ^ 2)
        = -(x ^ 2 / (2 * σ ^ 2)) + α * a ^ 2 * x ^ 2 + 2 * α * a * x * v + (ε + α) * v ^ 2 := by
            ring
      _ = -(x ^ 2 / (2 * σ ^ 2)) + α * a ^ 2 * x ^ 2 + 2 * α * a * x * v +
            (-(α ^ 2 * a ^ 2 / A) * v ^ 2 + (1 / 2 - (c₀ - ε)) * v ^ 2) := by rw [hv_eq]
      _ = -(x ^ 2 / (2 * σ ^ 2)) + α * a ^ 2 * x ^ 2 + 2 * α * a * x * v -
            α ^ 2 * a ^ 2 / A * v ^ 2 + (1 / 2 - (c₀ - ε)) * v ^ 2 := by ring
  have hpdf_eq : ∀ x v : ℝ,
      gaussianPDFReal 0 (.mk (σ ^ 2) (sq_nonneg σ)) x *
          rexp (ε * v ^ 2 + α * (a * x + v) ^ 2) =
        ((√(2 * π) * σ)⁻¹ * rexp ((1 / 2 - c₁) * v ^ 2)) *
          rexp (-A * (x - m * v) ^ 2) := by
    intro x v
    rw [gaussianPDFReal_zero_scale hσ, gaussianPDFReal_zero_one_eq]
    have hexp_x : -(x / σ) ^ 2 / 2 = -(x ^ 2 / (2 * σ ^ 2)) := by
      have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
      field_simp
    rw [hexp_x, mul_inv]
    calc
      σ⁻¹ * ((√(2 * π))⁻¹ * rexp (-(x ^ 2 / (2 * σ ^ 2)))) *
          rexp (ε * v ^ 2 + α * (a * x + v) ^ 2)
        = (√(2 * π))⁻¹ * σ⁻¹ * (rexp (-(x ^ 2 / (2 * σ ^ 2))) *
            rexp (ε * v ^ 2 + α * (a * x + v) ^ 2)) := by ring
      _ = (√(2 * π))⁻¹ * σ⁻¹ * rexp (-A * (x - m * v) ^ 2 + (1 / 2 - c₁) * v ^ 2) := by
            rw [← Real.exp_add, hsq_id x v]
      _ = (√(2 * π))⁻¹ * σ⁻¹ * rexp ((1 / 2 - c₁) * v ^ 2) * rexp (-A * (x - m * v) ^ 2) := by
            rw [Real.exp_add]; ring
  have hinner_int : ∀ v : ℝ,
      Integrable (fun x : ℝ ↦ rexp (ε * v ^ 2 + α * (a * x + v) ^ 2)) μ := by
    intro v
    rw [show μ = volume.withDensity (gaussianPDF 0 (.mk (σ ^ 2) (sq_nonneg σ))) from
      gaussianReal_of_var_ne_zero 0 hv,
      integrable_withDensity_iff (measurable_gaussianPDF _ _)
        (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
    have hrew : (fun x : ℝ ↦ rexp (ε * v ^ 2 + α * (a * x + v) ^ 2) *
        (gaussianPDF 0 (.mk (σ ^ 2) (sq_nonneg σ)) x).toReal) =
        fun x ↦ ((√(2 * π) * σ)⁻¹ * rexp ((1 / 2 - c₁) * v ^ 2)) *
          rexp (-A * (x - m * v) ^ 2) := by
      ext x
      rw [toReal_gaussianPDF, mul_comm, hpdf_eq x v]
    rw [hrew]
    exact ((integrable_exp_neg_mul_sq hA_pos).comp_sub_right (m * v)).const_mul _
  have hinner_val : ∀ v : ℝ,
      ∫ x, ‖rexp (ε * v ^ 2 + α * (a * x + v) ^ 2)‖ ∂μ =
        ((√(2 * π) * σ)⁻¹ * √(π / A)) * rexp ((1 / 2 - c₁) * v ^ 2) := by
    intro v
    have hnorm : (fun x : ℝ ↦ ‖rexp (ε * v ^ 2 + α * (a * x + v) ^ 2)‖) =
        fun x ↦ rexp (ε * v ^ 2 + α * (a * x + v) ^ 2) := by
      ext x; rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    rw [hnorm, show μ = gaussianReal 0 (.mk (σ ^ 2) (sq_nonneg σ)) from rfl,
      integral_gaussianReal_eq_integral_smul hv]
    simp_rw [smul_eq_mul, hpdf_eq _ v, integral_const_mul]
    rw [integral_sub_right_eq_self (fun x : ℝ ↦ rexp (-A * x ^ 2)) (m * v), integral_gaussian A]
    ring
  rw [integrable_prod_iff' (by fun_prop : Continuous fun p : ℝ × ℝ ↦
    rexp (ε * p.2 ^ 2 + α * (a * p.1 + p.2) ^ 2)).aestronglyMeasurable]
  refine ⟨ae_of_all _ hinner_int, ?_⟩
  simp_rw [hinner_val]
  rw [show ν = volume.withDensity (gaussianPDF 0 1) from gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
  have houter : (fun v : ℝ ↦
      ((√(2 * π) * σ)⁻¹ * √(π / A)) * rexp ((1 / 2 - c₁) * v ^ 2) *
        (gaussianPDF 0 1 v).toReal) =
      fun v ↦ (((√(2 * π) * σ)⁻¹ * √(π / A)) * (√(2 * π))⁻¹) * rexp (-c₁ * v ^ 2) := by
    ext v
    rw [toReal_gaussianPDF, gaussianPDFReal_zero_one_eq]
    have hexp : (1 / 2 - c₁) * v ^ 2 + -v ^ 2 / 2 = -c₁ * v ^ 2 := by ring
    calc
      ((√(2 * π) * σ)⁻¹ * √(π / A)) * rexp ((1 / 2 - c₁) * v ^ 2) *
          ((√(2 * π))⁻¹ * rexp (-v ^ 2 / 2))
        = (((√(2 * π) * σ)⁻¹ * √(π / A)) * (√(2 * π))⁻¹) *
            (rexp ((1 / 2 - c₁) * v ^ 2) * rexp (-v ^ 2 / 2)) := by ring
      _ = (((√(2 * π) * σ)⁻¹ * √(π / A)) * (√(2 * π))⁻¹) * rexp (-c₁ * v ^ 2) := by
            rw [← Real.exp_add, hexp]
  rw [houter]
  exact (integrable_exp_neg_mul_sq hc₁_pos).const_mul _

/-- **Bivariate Gaussian Exponential-Quadratic Integrability:** for ALL `σ, a : ℝ`,
`α < (2 (a² σ² + 1))⁻¹`, and `ε < (1 - 2 α (a² σ² + 1)) / (2 (1 - 2 α a² σ²))`,
the exponential quadratic form `exp (ε v² + α (a x + v)²)` is integrable under
`N(0, σ²) ⊗ N(0, 1)`. -/
theorem integrable_exp_quad_prod_gaussianReal {σ a α ε : ℝ}
    (hα : α < 1 / (2 * (a ^ 2 * σ ^ 2 + 1)))
    (hε : ε < (1 - 2 * α * (a ^ 2 * σ ^ 2 + 1)) / (2 * (1 - 2 * α * a ^ 2 * σ ^ 2))) :
    Integrable (fun p : ℝ × ℝ ↦ rexp (ε * p.2 ^ 2 + α * (a * p.1 + p.2) ^ 2))
      ((gaussianReal 0 (.mk (σ ^ 2) (sq_nonneg σ))).prod (gaussianReal 0 1)) := by
  rcases lt_trichotomy σ 0 with hneg | rfl | hpos
  · have hmeas : gaussianReal 0 (.mk (σ ^ 2) (sq_nonneg σ)) =
        gaussianReal 0 (.mk ((-σ) ^ 2) (sq_nonneg (-σ))) := by
      congr 1; ext; simp
    rw [hmeas]
    exact integrable_exp_quad_prod_gaussianReal_pos (neg_pos.mpr hneg)
      (by simpa using hα) (by simpa using hε)
  · have hmeas : gaussianReal 0 (.mk ((0 : ℝ) ^ 2) (sq_nonneg 0)) = Measure.dirac 0 := by simp
    rw [hmeas, integrable_prod_iff (by fun_prop : Continuous fun p : ℝ × ℝ ↦
      rexp (ε * p.2 ^ 2 + α * (a * p.1 + p.2) ^ 2)).aestronglyMeasurable]
    have hc₁_pos : 0 < 1 / 2 - (ε + α) := by
      simp only [zero_pow two_ne_zero, mul_zero, zero_add, mul_one, sub_zero] at hε
      linarith
    have hint0 : Integrable (fun v : ℝ ↦ rexp (ε * v ^ 2 + α * (a * 0 + v) ^ 2))
        (gaussianReal 0 1) := by
      rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
        integrable_withDensity_iff (measurable_gaussianPDF 0 1)
          (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
      have hrew : (fun v : ℝ ↦ rexp (ε * v ^ 2 + α * (a * 0 + v) ^ 2) *
          (gaussianPDF 0 1 v).toReal) =
          fun v ↦ (√(2 * π))⁻¹ * rexp (-(1 / 2 - (ε + α)) * v ^ 2) := by
        ext v
        rw [toReal_gaussianPDF, gaussianPDFReal_zero_one_eq]
        have hexp : ε * v ^ 2 + α * (a * 0 + v) ^ 2 + -v ^ 2 / 2 =
            -(1 / 2 - (ε + α)) * v ^ 2 := by ring
        calc
          rexp (ε * v ^ 2 + α * (a * 0 + v) ^ 2) * ((√(2 * π))⁻¹ * rexp (-v ^ 2 / 2))
            = (√(2 * π))⁻¹ * (rexp (ε * v ^ 2 + α * (a * 0 + v) ^ 2) * rexp (-v ^ 2 / 2)) := by
                ring
          _ = (√(2 * π))⁻¹ * rexp (-(1 / 2 - (ε + α)) * v ^ 2) := by rw [← Real.exp_add, hexp]
      rw [hrew]
      exact (integrable_exp_neg_mul_sq hc₁_pos).const_mul _
    refine ⟨?_, integrable_dirac (by simp)⟩
    rw [ae_dirac_eq, Filter.eventually_pure]
    exact hint0
  · exact integrable_exp_quad_prod_gaussianReal_pos hpos hα hε

/-- **Bivariate Gaussian Noise-Weighted Exponential Integrability:** for ALL `σ, a : ℝ` and
`α < (2 (a² σ² + 1))⁻¹`, the function `(x, v) ↦ v² * exp (α * (a * x + v)²)` is integrable
under `N(0, σ²) ⊗ N(0, 1)`. -/
theorem integrable_sq_mul_exp_sq_prod_gaussianReal {σ a α : ℝ}
    (hα : α < 1 / (2 * (a ^ 2 * σ ^ 2 + 1))) :
    Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2 * rexp (α * (a * p.1 + p.2) ^ 2))
      ((gaussianReal 0 (.mk (σ ^ 2) (sq_nonneg σ))).prod (gaussianReal 0 1)) := by
  have h1 : 2 * α * (a ^ 2 * σ ^ 2 + 1) < 1 := by
    have hpos : 0 < 2 * (a ^ 2 * σ ^ 2 + 1) := by positivity
    have hlt := (lt_div_iff₀ hpos).mp hα
    linarith
  have hden_pos : 0 < 1 - 2 * α * a ^ 2 * σ ^ 2 := by
    by_cases hα0 : 0 ≤ α
    · nlinarith
    · have hle : α * (a ^ 2 * σ ^ 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hα0) (by positivity)
      linarith
  have hnum_pos : 0 < 1 - 2 * α * (a ^ 2 * σ ^ 2 + 1) := by linarith
  set c₀ : ℝ := (1 - 2 * α * (a ^ 2 * σ ^ 2 + 1)) / (2 * (1 - 2 * α * a ^ 2 * σ ^ 2))
  set ε : ℝ := c₀ / 2
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
  have hε_pos : 0 < ε := half_pos hc₀_pos
  have hdom : Integrable (fun p : ℝ × ℝ ↦ ε⁻¹ * rexp (ε * p.2 ^ 2 + α * (a * p.1 + p.2) ^ 2))
      ((gaussianReal 0 (.mk (σ ^ 2) (sq_nonneg σ))).prod (gaussianReal 0 1)) :=
    (integrable_exp_quad_prod_gaussianReal hα (half_lt_self hc₀_pos)).const_mul _
  refine hdom.mono' (by fun_prop : Continuous fun p : ℝ × ℝ ↦
    p.2 ^ 2 * rexp (α * (a * p.1 + p.2) ^ 2)).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)), Real.exp_add]
  have hv_le : p.2 ^ 2 ≤ ε⁻¹ * rexp (ε * p.2 ^ 2) := by
    have h1 := Real.add_one_le_exp (ε * p.2 ^ 2)
    have h2 : ε * p.2 ^ 2 ≤ rexp (ε * p.2 ^ 2) := by linarith
    calc
      p.2 ^ 2 = ε⁻¹ * (ε * p.2 ^ 2) := by field_simp [hε_pos.ne']
      _ ≤ ε⁻¹ * rexp (ε * p.2 ^ 2) := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hε_pos.le)
  have hmul := mul_le_mul_of_nonneg_right hv_le (Real.exp_nonneg (α * (a * p.1 + p.2) ^ 2))
  linarith [show ε⁻¹ * rexp (ε * p.2 ^ 2) * rexp (α * (a * p.1 + p.2) ^ 2) =
    ε⁻¹ * (rexp (ε * p.2 ^ 2) * rexp (α * (a * p.1 + p.2) ^ 2)) by ring]

end StandardNormalTail

end GaussianMMSE

end ProbabilityTheory
