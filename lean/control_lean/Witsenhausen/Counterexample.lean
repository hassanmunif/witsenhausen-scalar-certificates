/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import control_lean.Witsenhausen.Affine

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Witsenhausen's Counterexample (1968)

This file formalizes Witsenhausen's famous 1968 counterexample showing that for a two-stage
LQG stochastic control problem with nonclassical information structure, a simple nonlinear
two-level signaling strategy strictly outperforms every affine (and linear) policy pair.

## Strategy

For any amplitude `c > 0`, define the two-level signaling policy
`twoLevelPolicy c x = if 0 ≤ x then c else -c`.
- **Stage 1 cost:** Using `E[|X₀|] = σ √(2 / π)`,
  `stage1Cost k σ (twoLevelPolicy c) = k² (c² - 2 c σ √(2 / π) + σ²)`,
  specializing to `2 k² σ² (1 - √(2 / π))` for `c = σ` and `k² σ² (1 - 2 / π)` for
  `c = σ √(2 / π)`.
- **Stage 2 bound:** Pairing `twoLevelPolicy c` with itself gives a Chernoff bound
  `stage2Cost σ (twoLevelPolicy c) (twoLevelPolicy c) ≤ 4 c² exp (-c² / 2)`.
- **Exact Bayes estimator:** Using M1.2 (`Probability/GaussianMMSE.lean`), the exact Bayes
  estimator for `twoLevelPolicy c` is `g*(y) = c * Real.tanh (c * y)`, which attains
  `reducedCost k σ (twoLevelPolicy c)` and therefore satisfies the same upper bound.
- **Main theorem:** At the benchmark `(k, σ) = (1 / 5, 5)` with `c = 5`,
  `J(1/5, 5, f, g) < 1/2 + 1/16 = 9/16 ≤ J*_aff(1/5, 5)`.

## Main Results

- `Witsenhausen.twoLevelPolicy`: the 2-level signaling policy `x ↦ if 0 ≤ x then c else -c`.
- `Witsenhausen.stage1Cost_twoLevelPolicy_self`, `Witsenhausen.stage1Cost_twoLevelPolicy_opt`:
  exact Stage 1 costs.
- `Witsenhausen.stage2Cost_twoLevelPolicy_le`: analytic Chernoff upper bound `4 c² exp (-c² / 2)`.
- `Witsenhausen.gaussianBayesEstimator_twoLevelPolicy`: exact Bayes estimator `c * tanh (c * y)`.
- `Witsenhausen.witsenhausenCost_twoLevelPolicy_benchmark_lt`,
  `Witsenhausen.optimalCost_benchmark_lt`,
  `Witsenhausen.nine_sixteenths_le_optimalAffineCost_benchmark`:
  explicit `9 / 16` numerical separator at `(k, σ) = (1 / 5, 5)`.
- `Witsenhausen.witsenhausen_benchmark_twoLevel`,
  `Witsenhausen.witsenhausen_benchmark_twoLevel_eCost`,
  `Witsenhausen.witsenhausen_benchmark_tanh`,
  `Witsenhausen.witsenhausen_benchmark_tanh_eCost`:
  strict suboptimality of affine policies at `(k, σ) = (1 / 5, 5)` in `ℝ` and `ℝ≥0∞`.
- `Witsenhausen.witsenhausen_counterexample`: main existential theorem proving there exist
  `k > 0`, `σ > 0`, and measurable `(f, g)` with both
  `witsenhausenECost k σ f g < optimalAffineECost k σ` and
  `witsenhausenCost k σ f g < optimalAffineCost k σ`.
- `Witsenhausen.optimalCost_lt_optimalAffineCost`: `∃ k > 0, ∃ σ > 0, J*(k, σ) < J*_aff(k, σ)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Real

namespace Witsenhausen

/-! ### Two-Level Signaling Policy -/

/-- Two-level signaling policy taking values `c` on `[0, ∞)` and `-c` on `(-∞, 0)`. -/
noncomputable def twoLevelPolicy (c : ℝ) (x : ℝ) : ℝ :=
  if 0 ≤ x then c else -c

@[fun_prop]
lemma measurable_twoLevelPolicy (c : ℝ) : Measurable (twoLevelPolicy c) :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

lemma twoLevelPolicy_sq (c x : ℝ) : (twoLevelPolicy c x) ^ 2 = c ^ 2 := by
  unfold twoLevelPolicy
  split_ifs <;> ring

lemma twoLevelPolicy_mul_self_arg (c x : ℝ) : twoLevelPolicy c x * x = c * |x| := by
  unfold twoLevelPolicy
  split_ifs with hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_neg (lt_of_not_ge hx)]
    ring

lemma norm_twoLevelPolicy_le (c x : ℝ) : ‖twoLevelPolicy c x‖ ≤ |c| := by
  unfold twoLevelPolicy
  split_ifs <;> simp

lemma memLp_twoLevelPolicy (σ c : ℝ) (p : ℝ≥0∞) :
    MemLp (twoLevelPolicy c) p (stateMeasure σ) :=
  (memLp_top_of_bound (measurable_twoLevelPolicy c).aestronglyMeasurable |c|
    (ae_of_all _ (norm_twoLevelPolicy_le c))).mono_exponent le_top

lemma memLp_twoLevelPolicy_comp_observation (σ c d : ℝ) (p : ℝ≥0∞) :
    MemLp (fun q ↦ twoLevelPolicy d (observation (twoLevelPolicy c) q)) p (jointMeasure σ) :=
  (memLp_top_of_bound
    ((measurable_twoLevelPolicy d).comp
      (((measurable_twoLevelPolicy c).comp measurable_fst).add
        measurable_snd)).aestronglyMeasurable
    |d| (ae_of_all _ fun _ ↦ norm_twoLevelPolicy_le d _)).mono_exponent le_top

/-! ### Half-Normal First Moment `E[|X₀|] = σ √(2 / π)` -/

/-- Improper integral `∫_{x > 0} x * exp (-x² / 2) dx = 1`. -/
lemma integral_Ioi_mul_exp_neg_sq_div_two :
    ∫ x in Set.Ioi (0 : ℝ), x * rexp (-x ^ 2 / 2) = 1 := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ -rexp (-t ^ 2 / 2)) (x * rexp (-x ^ 2 / 2)) x := by
    intro x
    have hinner : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-x) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      convert h1.neg.div_const 2 using 1
      ring
    convert hinner.exp.neg using 1
    ring
  have hint_all : Integrable (fun x : ℝ ↦ x * rexp (-x ^ 2 / 2)) volume := by
    have h := integrable_mul_exp_neg_mul_sq (show (0 : ℝ) < (2 : ℝ)⁻¹ by positivity)
    convert h using 1
    ext x
    congr 2
    ring
  have htend : Tendsto (fun t : ℝ ↦ -rexp (-t ^ 2 / 2)) atTop (𝓝 0) := by
    have hneg : Tendsto (fun t : ℝ ↦ -t ^ 2 / 2) atTop atBot := by
      have hsq : Tendsto (fun t : ℝ ↦ t ^ 2) atTop atTop :=
        tendsto_pow_atTop two_ne_zero
      have hdiv : Tendsto (fun t : ℝ ↦ t ^ 2 / 2) atTop atTop :=
        hsq.atTop_div_const (by positivity)
      have hcomp := tendsto_neg_atTop_atBot.comp hdiv
      simpa only [Function.comp_def, neg_div] using hcomp
    simpa using (Real.tendsto_exp_atBot.comp hneg).neg
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto (a := (0 : ℝ))
    (f := fun t ↦ -rexp (-t ^ 2 / 2)) (f' := fun t ↦ t * rexp (-t ^ 2 / 2))
    (by fun_prop : Continuous fun t : ℝ ↦ -rexp (-t ^ 2 / 2)).continuousWithinAt
    (fun x _ ↦ hderiv x) hint_all.integrableOn htend
  simpa using hftc

/-- Expected absolute value of a standard normal random variable: `E[|V|] = √(2 / π)`. -/
lemma integral_abs_noiseMeasure : ∫ x, |x| ∂noiseMeasure = √(2 / π) := by
  rw [noiseMeasure, integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [smul_eq_mul, gaussianPDFReal_zero_one_eq, mul_assoc, integral_const_mul]
  have hint : Integrable (fun x : ℝ ↦ rexp (-x ^ 2 / 2) * |x|) volume := by
    have h1 := integrable_mul_exp_neg_mul_sq (show (0 : ℝ) < (2 : ℝ)⁻¹ by positivity)
    have h2 : Integrable (fun x : ℝ ↦ |x| * rexp (-x ^ 2 / 2)) volume := by
      refine h1.norm.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (Real.exp_nonneg _),
        Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
      have heq : -(2 : ℝ)⁻¹ * x ^ 2 = -x ^ 2 / 2 := by ring
      rw [heq]
    simpa [mul_comm] using h2
  rw [← integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi hint]
  have hpos : ∫ x in Set.Ioi (0 : ℝ), rexp (-x ^ 2 / 2) * |x| = 1 := by
    calc
      ∫ x in Set.Ioi (0 : ℝ), rexp (-x ^ 2 / 2) * |x|
        = ∫ x in Set.Ioi (0 : ℝ), x * rexp (-x ^ 2 / 2) := by
          refine setIntegral_congr_fun measurableSet_Ioi (fun x hx ↦ ?_)
          rw [abs_of_pos hx, mul_comm]
      _ = 1 := integral_Ioi_mul_exp_neg_sq_div_two
  have hneg : ∫ x in (Set.Ioi (0 : ℝ))ᶜ, rexp (-x ^ 2 / 2) * |x| = 1 := by
    have hcompl : (Set.Ioi (0 : ℝ))ᶜ = Set.Iic 0 := Set.compl_Ioi
    rw [hcompl, Measure.restrict_congr_set Iio_ae_eq_Iic.symm]
    have hch : ∫ x in Set.Iio (0 : ℝ), rexp (-x ^ 2 / 2) * |x| =
        ∫ x in Set.Ioi (0 : ℝ), rexp (-(-x) ^ 2 / 2) * |-x| := by
      rw [← integral_indicator measurableSet_Iio,
        ← integral_indicator measurableSet_Ioi,
        ← integral_neg_eq_self (μ := volume) (fun x : ℝ ↦ (Set.Iio (0 : ℝ)).indicator
          (fun t ↦ rexp (-t ^ 2 / 2) * |t|) x)]
      congr 1; ext x
      by_cases hx : 0 < x <;> simp [hx]
    rw [hch]
    simpa [neg_sq, abs_neg] using hpos
  rw [hpos, hneg]
  have hpi : 0 < π := Real.pi_pos
  have hsq : √(2 * π) ≠ 0 := by positivity
  rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.sqrt_div (by positivity),
    Real.sqrt_mul (by positivity)]
  field_simp
  rw [Real.sq_sqrt (by positivity)]

/-- Expected absolute value of `X₀ ~ N(0, σ²)` for `σ ≥ 0`: `E[|X₀|] = σ √(2 / π)`. -/
lemma integral_abs_stateMeasure {σ : ℝ} (hσ : 0 ≤ σ) :
    ∫ x, |x| ∂(stateMeasure σ) = σ * √(2 / π) := by
  have hmap : noiseMeasure.map (σ * ·) = stateMeasure σ := by
    rw [noiseMeasure, stateMeasure, gaussianReal_map_const_mul σ, mul_zero, mul_one]
  rw [← hmap, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [abs_mul, abs_of_nonneg hσ, integral_const_mul, integral_abs_noiseMeasure]

/-! ### Exact Stage 1 Cost of Two-Level Signaling -/

/-- Exact Stage 1 cost of `twoLevelPolicy c` for `σ ≥ 0`:
`stage1Cost k σ (twoLevelPolicy c) = k² (c² - 2 c σ √(2 / π) + σ²)`. -/
theorem stage1Cost_twoLevelPolicy (k : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) (c : ℝ) :
    stage1Cost k σ (twoLevelPolicy c) = k ^ 2 * (c ^ 2 - 2 * c * σ * √(2 / π) + σ ^ 2) := by
  rw [stage1Cost_eq_integral k σ (measurable_twoLevelPolicy c)]
  have hexpand : (fun x : ℝ ↦ (twoLevelPolicy c x - x) ^ 2) =
      fun x ↦ c ^ 2 - (2 * c) * |x| + x ^ 2 := by
    ext x
    calc
      (twoLevelPolicy c x - x) ^ 2
        = (twoLevelPolicy c x) ^ 2 - 2 * (twoLevelPolicy c x * x) + x ^ 2 := by ring
      _ = c ^ 2 - (2 * c) * |x| + x ^ 2 := by
          rw [twoLevelPolicy_sq, twoLevelPolicy_mul_self_arg]; ring
  have hX : MemLp id 2 (stateMeasure σ) := memLp_id_stateMeasure σ 2
  have h1 : Integrable (fun _ : ℝ ↦ c ^ 2) (stateMeasure σ) := integrable_const _
  have h2 : Integrable (fun x : ℝ ↦ (2 * c) * |x|) (stateMeasure σ) :=
    (hX.integrable one_le_two).abs.const_mul _
  have h3 : Integrable (fun x : ℝ ↦ x ^ 2) (stateMeasure σ) := hX.integrable_sq
  have h12 : Integrable (fun x : ℝ ↦ c ^ 2 - (2 * c) * |x|) (stateMeasure σ) := h1.sub h2
  rw [hexpand, integral_add h12 h3, integral_sub h1 h2, integral_const, integral_const_mul,
    integral_abs_stateMeasure hσ, integral_sq_stateMeasure]
  simp only [probReal_univ, one_smul]
  ring

/-- Stage 1 cost of Witsenhausen's `f(x) = σ sgn(x)`: `2 k² σ² (1 - √(2 / π))`. -/
theorem stage1Cost_twoLevelPolicy_self (k : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) :
    stage1Cost k σ (twoLevelPolicy σ) = 2 * k ^ 2 * σ ^ 2 * (1 - √(2 / π)) := by
  rw [stage1Cost_twoLevelPolicy k hσ σ]
  ring

/-- Stage 1 cost of the amplitude-optimized 2-level policy `f(x) = σ √(2 / π) sgn(x)`:
`k² σ² (1 - 2 / π)`. -/
theorem stage1Cost_twoLevelPolicy_opt (k : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) :
    stage1Cost k σ (twoLevelPolicy (σ * √(2 / π))) = k ^ 2 * σ ^ 2 * (1 - 2 / π) := by
  rw [stage1Cost_twoLevelPolicy k hσ (σ * √(2 / π))]
  have hsq : (√(2 / π)) ^ 2 = 2 / π := Real.sq_sqrt (by positivity)
  have hcalc : (σ * √(2 / π)) ^ 2 - 2 * (σ * √(2 / π)) * σ * √(2 / π) + σ ^ 2 =
      σ ^ 2 * (1 - (√(2 / π)) ^ 2) := by ring
  rw [hcalc, hsq]
  ring

/-! ### Chernoff Upper Bound on Stage 2 Cost -/

lemma integral_exp_mul_noiseMeasure (t : ℝ) :
    ∫ v, rexp (t * v) ∂noiseMeasure = rexp (t ^ 2 / 2) := by
  have h := congr_fun (mgf_id_gaussianReal (μ := 0) (v := 1)) t
  simpa [noiseMeasure, mgf] using h

/-- Chernoff upper bound on Stage 2 error when both controllers use `twoLevelPolicy c`:
`stage2Cost σ (twoLevelPolicy c) (twoLevelPolicy c) ≤ 4 c² exp (-c² / 2)`. -/
theorem stage2Cost_twoLevelPolicy_le (σ : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    stage2Cost σ (twoLevelPolicy c) (twoLevelPolicy c) ≤ 4 * c ^ 2 * rexp (-c ^ 2 / 2) := by
  rw [stage2Cost_eq_integral σ (measurable_twoLevelPolicy c) (measurable_twoLevelPolicy c)]
  have hint_s2 : Integrable
      (fun p : ℝ × ℝ ↦
        (twoLevelPolicy c p.1 - twoLevelPolicy c (observation (twoLevelPolicy c) p)) ^ 2)
      (jointMeasure σ) := by
    have hf : MemLp (fun p : ℝ × ℝ ↦ twoLevelPolicy c p.1) 2 (jointMeasure σ) :=
      (memLp_twoLevelPolicy σ c 2).comp_fst noiseMeasure
    have hg : MemLp (fun p : ℝ × ℝ ↦ twoLevelPolicy c (observation (twoLevelPolicy c) p)) 2
        (jointMeasure σ) := memLp_twoLevelPolicy_comp_observation σ c c 2
    exact (hf.sub hg).integrable_sq
  rw [jointMeasure, integral_prod _ hint_s2]
  have hinner : ∀ x : ℝ,
      ∫ v, (twoLevelPolicy c x - twoLevelPolicy c (twoLevelPolicy c x + v)) ^ 2 ∂noiseMeasure ≤
        4 * c ^ 2 * rexp (-c ^ 2 / 2) := by
    intro x
    by_cases hx : 0 ≤ x
    · have hdom : ∀ v : ℝ,
          (twoLevelPolicy c x - twoLevelPolicy c (twoLevelPolicy c x + v)) ^ 2 ≤
            (4 * c ^ 2 * rexp (-c ^ 2)) * rexp ((-c) * v) := by
        intro v
        simp only [twoLevelPolicy, hx, ↓reduceIte]
        split_ifs with hv
        · rw [sub_self, zero_pow two_ne_zero]
          positivity
        · have hv_lt : c + v < 0 := lt_of_not_ge hv
          have hexp_ge : 1 ≤ rexp (-c ^ 2) * rexp ((-c) * v) := by
            rw [← Real.exp_add, Real.one_le_exp_iff]
            nlinarith
          have hsq : (c - -c) ^ 2 = 4 * c ^ 2 := by ring
          rw [hsq]
          nlinarith [sq_nonneg c]
      have hdom_int : Integrable (fun v : ℝ ↦ (4 * c ^ 2 * rexp (-c ^ 2)) * rexp ((-c) * v))
          noiseMeasure :=
        (integrable_exp_mul_gaussianReal (-c)).const_mul _
      calc
        ∫ v, (twoLevelPolicy c x - twoLevelPolicy c (twoLevelPolicy c x + v)) ^ 2 ∂noiseMeasure
          ≤ ∫ v, (4 * c ^ 2 * rexp (-c ^ 2)) * rexp ((-c) * v) ∂noiseMeasure :=
            integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) hdom_int (ae_of_all _ hdom)
        _ = (4 * c ^ 2 * rexp (-c ^ 2)) * rexp ((-c) ^ 2 / 2) := by
            rw [integral_const_mul, integral_exp_mul_noiseMeasure]
        _ = 4 * c ^ 2 * rexp (-c ^ 2 / 2) := by
            rw [mul_assoc, ← Real.exp_add]
            congr 2
            ring
    · have hdom : ∀ v : ℝ,
          (twoLevelPolicy c x - twoLevelPolicy c (twoLevelPolicy c x + v)) ^ 2 ≤
            (4 * c ^ 2 * rexp (-c ^ 2)) * rexp (c * v) := by
        intro v
        simp only [twoLevelPolicy, hx, ↓reduceIte]
        split_ifs with hv
        · have hexp_ge : 1 ≤ rexp (-c ^ 2) * rexp (c * v) := by
            rw [← Real.exp_add, Real.one_le_exp_iff]
            nlinarith
          have hsq : (-c - c) ^ 2 = 4 * c ^ 2 := by ring
          rw [hsq]
          nlinarith [sq_nonneg c]
        · rw [sub_self, zero_pow two_ne_zero]
          positivity
      have hdom_int : Integrable (fun v : ℝ ↦ (4 * c ^ 2 * rexp (-c ^ 2)) * rexp (c * v))
          noiseMeasure :=
        (integrable_exp_mul_gaussianReal c).const_mul _
      calc
        ∫ v, (twoLevelPolicy c x - twoLevelPolicy c (twoLevelPolicy c x + v)) ^ 2 ∂noiseMeasure
          ≤ ∫ v, (4 * c ^ 2 * rexp (-c ^ 2)) * rexp (c * v) ∂noiseMeasure :=
            integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) hdom_int (ae_of_all _ hdom)
        _ = (4 * c ^ 2 * rexp (-c ^ 2)) * rexp (c ^ 2 / 2) := by
            rw [integral_const_mul, integral_exp_mul_noiseMeasure]
        _ = 4 * c ^ 2 * rexp (-c ^ 2 / 2) := by
            rw [mul_assoc, ← Real.exp_add]
            congr 2
            ring
  calc
    ∫ x, ∫ v, (twoLevelPolicy c x - twoLevelPolicy c (twoLevelPolicy c x + v)) ^ 2
        ∂noiseMeasure ∂(stateMeasure σ)
      ≤ ∫ _x, (4 * c ^ 2 * rexp (-c ^ 2 / 2)) ∂(stateMeasure σ) :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
          (integrable_const _) (ae_of_all _ hinner)
    _ = 4 * c ^ 2 * rexp (-c ^ 2 / 2) := by simp

/-- Analytic upper bound on the total Witsenhausen cost of
`(twoLevelPolicy c, twoLevelPolicy c)`. -/
theorem witsenhausenCost_twoLevelPolicy_le (k : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) {c : ℝ} (hc : 0 ≤ c) :
    witsenhausenCost k σ (twoLevelPolicy c) (twoLevelPolicy c) ≤
      k ^ 2 * (c ^ 2 - 2 * c * σ * √(2 / π) + σ ^ 2) + 4 * c ^ 2 * rexp (-c ^ 2 / 2) := by
  rw [witsenhausenCost_eq_add_of_memLp k σ (measurable_twoLevelPolicy c)
    (memLp_twoLevelPolicy σ c 2) (memLp_twoLevelPolicy_comp_observation σ c c 2),
    stage1Cost_twoLevelPolicy k hσ c]
  linarith [stage2Cost_twoLevelPolicy_le σ hc]

/-- Analytic upper bound on Witsenhausen's symmetric pair `(σ sgn, σ sgn)`. -/
theorem witsenhausenCost_twoLevelPolicy_self_le (k : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) :
    witsenhausenCost k σ (twoLevelPolicy σ) (twoLevelPolicy σ) ≤
      2 * k ^ 2 * σ ^ 2 * (1 - √(2 / π)) + 4 * σ ^ 2 * rexp (-σ ^ 2 / 2) := by
  have h := witsenhausenCost_twoLevelPolicy_le k hσ hσ
  linarith

/-! ### Exact Bayes Estimator `g*(y) = c * tanh (c * y)` -/

lemma stateMeasure_Ici_zero {σ : ℝ} (hσ : σ ≠ 0) :
    stateMeasure σ (Set.Ici 0) = 1 / 2 := by
  have hv : (NNReal.mk (σ ^ 2) (sq_nonneg σ)) ≠ 0 := by
    intro h
    have : σ ^ 2 = 0 := congr_arg NNReal.toReal h
    exact hσ (sq_eq_zero_iff.mp this)
  have hnull : stateMeasure σ {0} = 0 := by
    have : NullSingletonClass (stateMeasure σ) := nullSingletonClass_gaussianReal hv
    exact measure_singleton 0
  have hsymm : stateMeasure σ (Set.Iio 0) = stateMeasure σ (Set.Ici 0) := by
    have hmap : (stateMeasure σ).map (fun x ↦ -x) = stateMeasure σ := by
      simp [stateMeasure, gaussianReal_map_neg]
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 := by
      ext x; simp
    calc
      stateMeasure σ (Set.Iio 0)
        = (stateMeasure σ).map (fun x ↦ -x) (Set.Ioi 0) := by
          rw [Measure.map_apply measurable_neg measurableSet_Ioi, hpre]
      _ = stateMeasure σ (Set.Ioi 0) := by rw [hmap]
      _ = stateMeasure σ (Set.Ici 0) := by
          have hdisj : Disjoint (Set.Ioi (0 : ℝ)) {0} := by
            simp [Set.disjoint_singleton_right]
          have hunion : Set.Ici (0 : ℝ) = Set.Ioi 0 ∪ {0} := by
            ext x; simp [le_iff_lt_or_eq, eq_comm]
          rw [hunion, measure_union hdisj (measurableSet_singleton 0), hnull, add_zero]
  have hsum : stateMeasure σ (Set.Ici 0) + stateMeasure σ (Set.Iio 0) = 1 := by
    have hdisj : Disjoint (Set.Ici (0 : ℝ)) (Set.Iio 0) := Set.Ici_disjoint_Iio le_rfl
    have hunion : Set.Ici (0 : ℝ) ∪ Set.Iio 0 = Set.univ := by
      ext x; simp
    rw [← measure_union hdisj measurableSet_Iio, hunion, measure_univ]
  rw [hsymm] at hsum
  have htwo : (2 : ℝ≥0∞) * stateMeasure σ (Set.Ici 0) = 1 := by
    rw [two_mul, hsum]
  calc
    stateMeasure σ (Set.Ici 0)
      = (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) * stateMeasure σ (Set.Ici 0)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
    _ = 1 / 2 := by rw [htwo, mul_one, one_div]

lemma stateMeasure_Iio_zero {σ : ℝ} (hσ : σ ≠ 0) :
    stateMeasure σ (Set.Iio 0) = 1 / 2 := by
  have hdisj : Disjoint (Set.Ici (0 : ℝ)) (Set.Iio 0) := Set.Ici_disjoint_Iio le_rfl
  have hunion : Set.Ici (0 : ℝ) ∪ Set.Iio 0 = Set.univ := by
    ext x; simp
  have hsum : stateMeasure σ (Set.Ici 0) + stateMeasure σ (Set.Iio 0) = 1 := by
    rw [← measure_union hdisj measurableSet_Iio, hunion, measure_univ]
  rw [stateMeasure_Ici_zero hσ] at hsum
  have hhalf : (1 / 2 : ℝ≥0∞) + 1 / 2 = 1 := ENNReal.add_halves 1
  exact (ENNReal.add_right_inj (by simp : (1 / 2 : ℝ≥0∞) ≠ ⊤)).mp (hsum.trans hhalf.symm)

/-- For `σ ≠ 0`, `twoLevelPolicy c (X₀)` has the symmetric Rademacher distribution
`(1/2) δ_c + (1/2) δ_{-c}`. -/
lemma map_twoLevelPolicy_stateMeasure {σ : ℝ} (hσ : σ ≠ 0) (c : ℝ) :
    (stateMeasure σ).map (twoLevelPolicy c) =
      (1 / 2 : ℝ≥0∞) • Measure.dirac c + (1 / 2 : ℝ≥0∞) • Measure.dirac (-c) := by
  classical
  ext s hs
  rw [Measure.map_apply (measurable_twoLevelPolicy c) hs, add_apply, smul_apply,
    smul_apply, smul_eq_mul, smul_eq_mul, Measure.dirac_apply' _ hs,
    Measure.dirac_apply' _ hs]
  have hsplit : twoLevelPolicy c ⁻¹' s =
      (twoLevelPolicy c ⁻¹' s ∩ Set.Ici 0) ∪ (twoLevelPolicy c ⁻¹' s ∩ Set.Iio 0) := by
    ext x
    by_cases hx : 0 ≤ x <;> simp [hx, lt_of_not_ge]
  have hdisj : Disjoint (twoLevelPolicy c ⁻¹' s ∩ Set.Ici 0)
      (twoLevelPolicy c ⁻¹' s ∩ Set.Iio 0) :=
    (Set.Ici_disjoint_Iio le_rfl).mono Set.inter_subset_right Set.inter_subset_right
  have hm2 : MeasurableSet (twoLevelPolicy c ⁻¹' s ∩ Set.Iio 0) :=
    (measurable_twoLevelPolicy c hs).inter measurableSet_Iio
  rw [hsplit, measure_union hdisj hm2]
  have h1 : twoLevelPolicy c ⁻¹' s ∩ Set.Ici 0 = if c ∈ s then Set.Ici 0 else ∅ := by
    ext x
    by_cases hx : 0 ≤ x <;> by_cases hc : c ∈ s <;> simp [twoLevelPolicy, hx, hc]
  have h2 : twoLevelPolicy c ⁻¹' s ∩ Set.Iio 0 = if -c ∈ s then Set.Iio 0 else ∅ := by
    ext x
    by_cases hx : x < 0 <;> by_cases hc : -c ∈ s <;>
      simp [twoLevelPolicy, hx, hc, not_le_of_gt]
  rw [h1, h2]
  by_cases hc1 : c ∈ s <;> by_cases hc2 : -c ∈ s <;>
    simp [hc1, hc2, stateMeasure_Ici_zero hσ, stateMeasure_Iio_zero hσ]

/-- For `σ ≠ 0`, the exact Gaussian Bayes estimator for `twoLevelPolicy c (X₀)` is
`g*(y) = c * tanh (c * y)`. -/
theorem gaussianBayesEstimator_twoLevelPolicy {σ : ℝ} (hσ : σ ≠ 0) (c y : ℝ) :
    gaussianBayesEstimator ((stateMeasure σ).map (twoLevelPolicy c)) y =
      c * Real.tanh (c * y) := by
  rw [gaussianBayesEstimator, gaussianBayesNumer, gaussianNoiseDensity,
    map_twoLevelPolicy_stateMeasure hσ c]
  have hint_num : ∀ a : ℝ,
      Integrable (fun x : ℝ ↦ x * gaussianPDFReal 0 1 (y - x))
        ((1 / 2 : ℝ≥0∞) • Measure.dirac a) := fun a ↦
    (integrable_dirac (by exact eNorm_lt_top)).smul_measure (by simp)
  have hint_den : ∀ a : ℝ,
      Integrable (fun x : ℝ ↦ gaussianPDFReal 0 1 (y - x))
        ((1 / 2 : ℝ≥0∞) • Measure.dirac a) := fun a ↦
    (integrable_dirac (by exact eNorm_lt_top)).smul_measure (by simp)
  rw [integral_add_measure (hint_num c) (hint_num (-c)),
    integral_add_measure (hint_den c) (hint_den (-c)),
    integral_smul_measure, integral_smul_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul,
    gaussianPDFReal_zero_one_eq, sub_neg_eq_add]
  have hfact1 : rexp (-(y - c) ^ 2 / 2) = rexp (-(y ^ 2 + c ^ 2) / 2) * rexp (c * y) := by
    rw [← Real.exp_add]; congr 1; ring
  have hfact2 : rexp (-(y + c) ^ 2 / 2) = rexp (-(y ^ 2 + c ^ 2) / 2) * rexp (-(c * y)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hfact1, hfact2, Real.tanh_eq]
  have hpos1 : (√(2 * π))⁻¹ ≠ 0 := by positivity
  have hpos2 : rexp (-(y ^ 2 + c ^ 2) / 2) ≠ 0 := (Real.exp_pos _).ne'
  have hpos3 : rexp (c * y) + rexp (-(c * y)) ≠ 0 := by positivity
  field_simp
  ring

/-- The exact Bayes estimator `y ↦ c * tanh (c * y)` attains
`reducedECost k σ (twoLevelPolicy c)`. -/
theorem reducedECost_twoLevelPolicy_eq_tanh (k : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (c : ℝ) :
    reducedECost k σ (twoLevelPolicy c) =
      witsenhausenECost k σ (twoLevelPolicy c) (fun y ↦ c * Real.tanh (c * y)) := by
  have hbayes := reducedECost_eq_bayesEstimator k σ (measurable_twoLevelPolicy c)
    (memLp_twoLevelPolicy σ c 2)
  have hfun : gaussianBayesEstimator ((stateMeasure σ).map (twoLevelPolicy c)) =
      fun y ↦ c * Real.tanh (c * y) := funext (gaussianBayesEstimator_twoLevelPolicy hσ c)
  rwa [hfun] at hbayes

/-- The exact Bayes estimator `y ↦ c * tanh (c * y)` attains
`reducedCost k σ (twoLevelPolicy c)`. -/
theorem reducedCost_twoLevelPolicy_eq_tanh (k : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (c : ℝ) :
    reducedCost k σ (twoLevelPolicy c) =
      witsenhausenCost k σ (twoLevelPolicy c) (fun y ↦ c * Real.tanh (c * y)) := by
  rw [reducedCost, witsenhausenCost, reducedECost_twoLevelPolicy_eq_tanh k hσ c]

/-- For `σ ≠ 0`, `c * tanh (c * y)` achieves cost at most that of the elementary sign decoder
`twoLevelPolicy c`. -/
theorem witsenhausenCost_twoLevelPolicy_tanh_le (k : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (c : ℝ) :
    witsenhausenCost k σ (twoLevelPolicy c) (fun y ↦ c * Real.tanh (c * y)) ≤
      witsenhausenCost k σ (twoLevelPolicy c) (twoLevelPolicy c) := by
  rw [← reducedCost_twoLevelPolicy_eq_tanh k hσ c]
  exact reducedCost_le k σ (measurable_twoLevelPolicy c)
    (witsenhausenECost_lt_top k σ (measurable_twoLevelPolicy c)
      (memLp_twoLevelPolicy σ c 2) (memLp_twoLevelPolicy_comp_observation σ c c 2)).ne

/-! ### Witsenhausen's Counterexample at `(k, σ) = (1 / 5, 5)` -/

/-- Elementary numeric upper bound on the Stage 1 term `2 (1 - √(2 / π)) < 1 / 2`. -/
private lemma two_mul_one_sub_sqrt_two_div_pi_lt_half :
    2 * (1 - √(2 / π)) < 1 / 2 := by
  have hpi_pos : 0 < π := Real.pi_pos
  have hpi_lt : π < 3.15 := Real.pi_lt_d2
  have hfrac : (3 / 4 : ℝ) ^ 2 < 2 / π := by
    rw [lt_div_iff₀ hpi_pos]
    linarith
  have hsqrt : (3 / 4 : ℝ) < √(2 / π) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    exact Real.sqrt_lt_sqrt (by positivity) hfrac
  linarith

/-- Elementary numeric upper bound `100 * exp (-25 / 2) ≤ 1 / 16`. -/
private lemma hundred_mul_exp_neg_25_div_2_le :
    100 * rexp (-(25 : ℝ) / 2) ≤ 1 / 16 := by
  have h2_le_e : (2 : ℝ) ≤ rexp 1 := by
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hpow : (4096 : ℝ) ≤ rexp 12 := by
    calc
      (4096 : ℝ) = (2 : ℝ) ^ (12 : ℕ) := by norm_num
      _ ≤ (rexp 1) ^ (12 : ℕ) := pow_le_pow_left₀ (by norm_num) h2_le_e 12
      _ = rexp ((12 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 12).symm
      _ = rexp 12 := by norm_num
  have hexp_ge : (4096 : ℝ) ≤ rexp ((25 : ℝ) / 2) :=
    hpow.trans (Real.exp_le_exp.mpr (by norm_num))
  have hpos : 0 < rexp ((25 : ℝ) / 2) := Real.exp_pos _
  have hinv : rexp (-(25 : ℝ) / 2) = (rexp ((25 : ℝ) / 2))⁻¹ := by
    rw [show -(25 : ℝ) / 2 = -((25 : ℝ) / 2) by ring, Real.exp_neg]
  rw [hinv, ← div_eq_mul_inv, div_le_iff₀ hpos]
  linarith

/-- Explicit numerical upper bound at the benchmark `(k, σ) = (1 / 5, 5)`:
`witsenhausenCost (1 / 5) 5 (twoLevelPolicy 5) (twoLevelPolicy 5) < 9 / 16`. -/
theorem witsenhausenCost_twoLevelPolicy_benchmark_lt :
    witsenhausenCost (1 / 5) 5 (twoLevelPolicy 5) (twoLevelPolicy 5) < 9 / 16 := by
  have h1 := witsenhausenCost_twoLevelPolicy_self_le (1 / 5) (σ := 5) (by norm_num)
  have h2 : 2 * (1 / 5 : ℝ) ^ 2 * 5 ^ 2 * (1 - √(2 / π)) = 2 * (1 - √(2 / π)) := by ring
  have h3 : 4 * (5 : ℝ) ^ 2 * rexp (-5 ^ 2 / 2) = 100 * rexp (-(25 : ℝ) / 2) := by
    congr 1 <;> norm_num
  rw [h2, h3] at h1
  linarith [two_mul_one_sub_sqrt_two_div_pi_lt_half, hundred_mul_exp_neg_25_div_2_le]

/-- Explicit numerical upper bound on the optimal cost at `(k, σ) = (1 / 5, 5)`:
`optimalCost (1 / 5) 5 < 9 / 16`. -/
theorem optimalCost_benchmark_lt : optimalCost (1 / 5) 5 < 9 / 16 := by
  have hfin : witsenhausenECost (1 / 5) 5 (twoLevelPolicy 5) (twoLevelPolicy 5) ≠ ⊤ :=
    (witsenhausenECost_lt_top (1 / 5) 5 (measurable_twoLevelPolicy 5)
      (memLp_twoLevelPolicy 5 5 2) (memLp_twoLevelPolicy_comp_observation 5 5 5 2)).ne
  exact lt_of_le_of_lt
    (optimalCost_le (1 / 5) 5 (measurable_twoLevelPolicy 5) (measurable_twoLevelPolicy 5) hfin)
    witsenhausenCost_twoLevelPolicy_benchmark_lt

/-- Explicit numerical lower bound on the optimal affine cost at `(k, σ) = (1 / 5, 5)`:
`9 / 16 ≤ optimalAffineCost (1 / 5) 5`. -/
theorem nine_sixteenths_le_optimalAffineCost_benchmark :
    (9 / 16 : ℝ) ≤ optimalAffineCost (1 / 5) 5 := by
  have hmin := min_le_optimalAffineCost (1 / 5) 5 (t := 1 / 4) (by norm_num) (by norm_num)
  have heval : min ((1 / 5 : ℝ) ^ 2 * 5 ^ 2 * (1 - 1 / 4) ^ 2)
      ((1 / 4) ^ 2 * 5 ^ 2 / ((1 / 4) ^ 2 * 5 ^ 2 + 1)) = 9 / 16 := by
    norm_num
  linarith

/-- At the benchmark `(k, σ) = (1 / 5, 5)`, the 2-level sign pair `(5 sgn, 5 sgn)` strictly
beats every affine policy pair. -/
theorem witsenhausen_benchmark_twoLevel :
    witsenhausenCost (1 / 5) 5 (twoLevelPolicy 5) (twoLevelPolicy 5) <
      optimalAffineCost (1 / 5) 5 :=
  lt_of_lt_of_le witsenhausenCost_twoLevelPolicy_benchmark_lt
    nine_sixteenths_le_optimalAffineCost_benchmark

/-- Extended-real version of `witsenhausen_benchmark_twoLevel`. -/
theorem witsenhausen_benchmark_twoLevel_eCost :
    witsenhausenECost (1 / 5) 5 (twoLevelPolicy 5) (twoLevelPolicy 5) <
      optimalAffineECost (1 / 5) 5 := by
  have hfin : witsenhausenECost (1 / 5) 5 (twoLevelPolicy 5) (twoLevelPolicy 5) ≠ ⊤ :=
    (witsenhausenECost_lt_top (1 / 5) 5 (measurable_twoLevelPolicy 5)
      (memLp_twoLevelPolicy 5 5 2) (memLp_twoLevelPolicy_comp_observation 5 5 5 2)).ne
  rw [← ofReal_witsenhausenCost hfin, ← ofReal_optimalAffineCost]
  exact ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (witsenhausenCost_nonneg ..)
    witsenhausen_benchmark_twoLevel) |>.mpr witsenhausen_benchmark_twoLevel

/-- At `(k, σ) = (1 / 5, 5)`, Witsenhausen's Bayes pair `(5 sgn, 5 tanh (5 ·))` strictly beats
every affine policy pair. -/
theorem witsenhausen_benchmark_tanh :
    witsenhausenCost (1 / 5) 5 (twoLevelPolicy 5) (fun y ↦ 5 * Real.tanh (5 * y)) <
      optimalAffineCost (1 / 5) 5 :=
  lt_of_le_of_lt (witsenhausenCost_twoLevelPolicy_tanh_le (1 / 5) (by norm_num) 5)
    witsenhausen_benchmark_twoLevel

/-- Extended-real version of `witsenhausen_benchmark_tanh`. -/
theorem witsenhausen_benchmark_tanh_eCost :
    witsenhausenECost (1 / 5) 5 (twoLevelPolicy 5) (fun y ↦ 5 * Real.tanh (5 * y)) <
      optimalAffineECost (1 / 5) 5 := by
  rw [← reducedECost_twoLevelPolicy_eq_tanh (1 / 5) (by norm_num) 5]
  exact (reducedECost_le (1 / 5) 5 (twoLevelPolicy 5) (measurable_twoLevelPolicy 5)).trans_lt
    witsenhausen_benchmark_twoLevel_eCost

/-- **Witsenhausen's Counterexample (1968):** There exist `k > 0`, `σ > 0`, and measurable
control policies `f, g : ℝ → ℝ` whose expected quadratic cost is strictly less than the infimum
over all affine policy pairs (both in `ℝ≥0∞` and in `ℝ`). -/
theorem witsenhausen_counterexample :
    ∃ k > 0, ∃ σ > 0, ∃ f g : ℝ → ℝ,
      Measurable f ∧ Measurable g ∧
      witsenhausenECost k σ f g < optimalAffineECost k σ ∧
      witsenhausenCost k σ f g < optimalAffineCost k σ :=
  ⟨1 / 5, by norm_num, 5, by norm_num, twoLevelPolicy 5, twoLevelPolicy 5,
    measurable_twoLevelPolicy 5, measurable_twoLevelPolicy 5,
    witsenhausen_benchmark_twoLevel_eCost, witsenhausen_benchmark_twoLevel⟩

/-- The globally optimal Witsenhausen cost is strictly less than the optimal affine cost for some
`k > 0, σ > 0`. -/
theorem optimalCost_lt_optimalAffineCost :
    ∃ k > 0, ∃ σ > 0, optimalCost k σ < optimalAffineCost k σ := by
  obtain ⟨k, hk, σ, hσ, f, g, hf, hg, he, hreal⟩ := witsenhausen_counterexample
  exact ⟨k, hk, σ, hσ, optimalCost_lt_optimalAffineCost_of_lt k σ hf hg
    (ne_top_of_lt (he.trans (optimalAffineECost_lt_top k σ))) hreal⟩

end Witsenhausen
