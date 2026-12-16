/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.BenchmarkSource
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous shifts of finite ordered source rows

Integrating one row over all shifts of width `d` covers adjacent source
intervals exactly once. The tails can then be omitted by nonnegativity.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Witsenhausen Finset
open scoped NNReal

namespace Frontier.Benchmark

private theorem shifted_rows {n : ℕ} {a d : ℝ} (hd : 0 < d)
    {F L : ℝ → ℝ} (hf : Integrable F) (hp : ∀ x, 0 ≤ F x) (hL : Continuous L)
    (h : ∀ z ∈ Set.Icc (-(d / 2)) (d / 2),
      L z ≤ ∑ i ∈ range n, F (((i : ℝ) - a) * d + z)) :
    (∫ z in -(d / 2)..(d / 2), L z) ≤ ∫ x, F x := by
  let c (i : ℕ) := ((i : ℝ) - a) * d
  let t (i : ℕ) := c i + -(d / 2)
  have he (i : ℕ) : c i + d / 2 = t (i + 1) := by
    unfold t c
    push_cast
    ring
  have ht : t 0 ≤ t n := by
    unfold t c
    exact add_le_add (mul_le_mul_of_nonneg_right (sub_le_sub (by simp) le_rfl) hd.le) le_rfl
  have hi (i : ℕ) (_ : i ∈ range n) : Integrable (fun z ↦ F (c i + z)) := by
    simpa only [add_comm (c i)] using hf.comp_add_right (c i)
  calc
    _ ≤ ∫ z in -(d / 2)..(d / 2), ∑ i ∈ range n, F (c i + z) :=
      intervalIntegral.integral_mono_on (by linarith) (hL.intervalIntegrable _ _)
        (integrable_finsetSum _ hi).intervalIntegrable h
    _ = ∑ i ∈ range n, ∫ z in -(d / 2)..(d / 2), F (c i + z) :=
      intervalIntegral.integral_finsetSum fun i h' ↦ (hi i h').intervalIntegrable
    _ = ∑ i ∈ range n, ∫ x in t i..t (i + 1), F x := by
      refine sum_congr rfl fun i _ ↦ ?_
      rw [intervalIntegral.integral_comp_add_left, he]
    _ = ∫ x in t 0..t n, F x :=
      intervalIntegral.sum_integral_adjacent_intervals fun _ _ ↦ hf.intervalIntegrable
    _ ≤ ∫ x, F x := by
      rw [intervalIntegral.integral_of_le ht]
      exact setIntegral_le_integral hf (ae_of_all _ hp)

/-- A continuous lower bound for every shifted row of ordered actions gives
a bound for the original infimum over arbitrary Borel policies. -/
theorem continuous_lower {half : ℕ} {d : ℝ} (hd : 0 < d) {L : ℝ → ℝ} (hL : Continuous L)
    (H : ∀ z ∈ Set.Icc (-(d / 2)) (d / 2), ∀ s : ℕ → ℝ,
      MonotoneOn s (Set.Iio (2 * half + 1)) → ∀ g : ℝ → ℝ, ∀ A B : ℝ,
      Monotone g → 0 ≤ A → (∀ y, |g y| ≤ A * |y| + B) →
      L z ≤ ∑ i ∈ range (2 * half + 1), gaussianPDFReal 0 25 (((i : ℝ) - half) * d + z) *
        stage1PointwiseCost (1 / 5) g (((i : ℝ) - half) * d + z) (s i)) :
    (∫ z in -(d / 2)..(d / 2), L z) ≤ optimalCost (1 / 5) 5 := by
  obtain ⟨f, hf, _, _, _, hopt⟩ := exists_strictMono_optimal_policy_full
    (by norm_num : (1 / 5 : ℝ) ≠ 0) (by norm_num : (5 : ℝ) ≠ 0)
  let Q := (stateMeasure 5).map f
  let g := gaussianBayesEstimator Q
  obtain ⟨hQ, _, hg, _, _, hmin, _, _, _, _, _, hval⟩ := hopt
  let : IsProbabilityMeasure Q := hQ
  obtain ⟨a, b, ha, _, hlin⟩ := exists_linear_bound_gaussianBayesEstimator Q
  have hf' := hf.monotone.measurable
  have hg' := hg.monotone.measurable
  have hψ : Continuous (gaussianCondRisk g) :=
    ((analyticOnNhd_gaussianCondRisk_of_linear_bound hg' ha hlin).contDiff (n := ⊤)).continuous
  let G (x : ℝ) := stage1PointwiseCost (1 / 5) g x (f x)
  have hm : Measurable G :=
    (measurable_const.mul ((hf'.sub measurable_id).pow_const 2)).add (hψ.measurable.comp hf')
  have hi : Integrable G (stateMeasure 5) := by
    have hi₂ : Integrable (fun x : ℝ ↦ x ^ 2) (stateMeasure 5) :=
      (memLp_id_stateMeasure 5 2).integrable_sq
    refine ((hi₂.const_mul ((1 / 5 : ℝ) ^ 2)).add (integrable_const (gaussianCondRisk g 0))).mono'
      hm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    unfold G
    rw [Real.norm_eq_abs, abs_of_nonneg (stage1PointwiseCost_nonneg _ _ _ _)]
    simpa [stage1PointwiseCost] using hmin x 0
  have hs : stateMeasure 5 = gaussianReal 0 25 := by
    unfold stateMeasure
    congr 1
    ext
    norm_num
  have h25 : (25 : NNReal) ≠ 0 := by norm_num
  let F (x : ℝ) := gaussianPDFReal 0 25 x * G x
  have hF : Integrable F := by
    rw [hs, gaussianReal_of_var_ne_zero 0 h25, integrable_withDensity_iff
      (measurable_gaussianPDF 0 25) (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at hi
    unfold F
    simpa only [toReal_gaussianPDF, mul_comm] using hi
  have he : optimalCost (1 / 5) 5 = ∫ x, F x := by
    rw [← hval, witsenhausenCost_eq_integral_stage1PointwiseCost _ _ hf' hg' ha (ae_of_all _ hlin)]
    change (∫ x, G x ∂stateMeasure 5) = _
    rw [hs, integral_gaussianReal_eq_integral_smul h25]
    simp only [smul_eq_mul, F]
  rw [he]
  refine shifted_rows (n := 2 * half + 1) (a := (half : ℝ)) hd hF
    (fun x ↦ mul_nonneg (gaussianPDFReal_nonneg _ _ _) (stage1PointwiseCost_nonneg _ _ _ _))
    hL ?_
  intro z hz
  refine H z hz (fun i ↦ f (((i : ℝ) - half) * d + z)) ?_ g a b hg.monotone ha hlin
  intro i _ j _ hij
  exact hf.monotone (add_le_add (mul_le_mul_of_nonneg_right
    (sub_le_sub (by exact_mod_cast hij) le_rfl) hd.le) le_rfl)

end Frontier.Benchmark
