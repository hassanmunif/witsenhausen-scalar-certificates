/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.BenchmarkRoundKernel
import control_lean.Witsenhausen.UpperBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Allocating the two terms in a scalar Gaussian control problem

A family of finite row inequalities gives a converse whenever two pointwise
inequalities hold. The proof uses the ordered optimizer for the original
Borel problem. The cell integration argument adapts BenchmarkContinuous.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Witsenhausen Finset
open scoped NNReal

open Frontier.Benchmark.Dyadic

namespace Paper5

noncomputable section

/-- Density of the input with standard deviation σ. -/
def density (σ x : ℝ) : ℝ := gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ x

/-- One inequality for all ordered real signals and all admissible decoders.
The coefficients and right side do not refer to k or σ. -/
def RowBound (n : ℕ) (x A B : ℕ → ℝ) (v : ℝ) : Prop :=
  ∀ s : ℕ → ℝ, MonotoneOn s (Set.Iio n) → ∀ g : ℝ → ℝ, Admissible g →
    v ≤ ∑ i ∈ range n, (A i * (s i - x i) ^ 2 + B i * gaussianCondRisk g (s i))

variable {n : ℕ} {x A B : ℕ → ℝ} {v k σ d a : ℝ}

/-- The shift may depend on the row, while its bound stays the same. -/
theorem RowBound.translate (h : RowBound n x A B v) (z : ℝ) :
    RowBound n (fun i ↦ x i + z) A B v := by
  intro s hs g hg
  have hm : MonotoneOn (fun i ↦ s i - z) (Set.Iio n) :=
    fun _ hi _ hj hij ↦ sub_le_sub (hs hi hj hij) le_rfl
  refine (h _ hm _ (shift_ok hg z z)).trans_eq (sum_congr rfl fun i _ ↦ ?_)
  have hr : gaussianCondRisk (shift g z z) (s i - z) = gaussianCondRisk g (s i) := by
    unfold gaussianCondRisk shift
    congr 1
    funext y
    rw [show s i - z + y + z = s i + y by ring]
    ring
  rw [hr]
  ring

/-- The two inequalities pay separately for displacement and estimation.
They allow different coefficients at every source point. -/
theorem combine {ι : Type*} {J : Finset ι} {C E : ι → ℕ → ℝ} {V θ : ι → ℝ}
    {w : ℕ → ℝ} (h : ∀ j ∈ J, RowBound n x (C j) (E j) (V j))
    (hθ : ∀ j ∈ J, 0 ≤ θ j)
    (hC : ∀ i < n, ∑ j ∈ J, θ j * C j i ≤ k ^ 2 * w i)
    (hE : ∀ i < n, ∑ j ∈ J, θ j * E j i ≤ w i)
    {s : ℕ → ℝ} (hs : MonotoneOn s (Set.Iio n))
    {g : ℝ → ℝ} (hg : Admissible g) :
    ∑ j ∈ J, θ j * V j ≤ ∑ i ∈ range n, w i * stage1PointwiseCost k g (x i) (s i) := by
  refine (sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (h j hj s hs g hg)
    (hθ j hj)).trans ?_
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun i hi ↦ ?_
  simp only [mul_add, ← mul_assoc, sum_add_distrib, ← sum_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_right (hC i (mem_range.mp hi)) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (hE i (mem_range.mp hi))
      (gaussianCondRisk_nonneg g (s i)))).trans_eq ?_
  unfold stage1PointwiseCost
  ring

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

/-- Integrate any continuous lower profile over the common source shift. -/
theorem continuous_lower (hk : 0 < k) (hσ : 0 < σ) (hd : 0 < d)
    {L : ℝ → ℝ} (hL : Continuous L)
    (H : ∀ z ∈ Set.Icc (-(d / 2)) (d / 2), ∀ s : ℕ → ℝ,
      MonotoneOn s (Set.Iio n) → ∀ g : ℝ → ℝ, Admissible g →
      L z ≤ ∑ i ∈ range n, density σ (((i : ℝ) - a) * d + z) *
        stage1PointwiseCost k g (((i : ℝ) - a) * d + z) (s i)) :
    (∫ z in -(d / 2)..(d / 2), L z) ≤ optimalCost k σ := by
  obtain ⟨f, hf, _, _, _, hopt⟩ := exists_strictMono_optimal_policy_full
    hk.ne' hσ.ne'
  let Q := (stateMeasure σ).map f
  let g := gaussianBayesEstimator Q
  obtain ⟨hQ, _, hg, _, _, hmin, _, _, _, _, _, hval⟩ := hopt
  let : IsProbabilityMeasure Q := hQ
  obtain ⟨c, b, ha, _, hlin⟩ := exists_linear_bound_gaussianBayesEstimator Q
  have hf' := hf.monotone.measurable
  have hg' := hg.monotone.measurable
  have hψ : Continuous (gaussianCondRisk g) :=
    ((analyticOnNhd_gaussianCondRisk_of_linear_bound hg' ha hlin).contDiff (n := ⊤)).continuous
  let G (x : ℝ) := stage1PointwiseCost k g x (f x)
  have hm : Measurable G :=
    (measurable_const.mul ((hf'.sub measurable_id).pow_const 2)).add (hψ.measurable.comp hf')
  have hi : Integrable G (stateMeasure σ) := by
    have hi₂ : Integrable (fun x : ℝ ↦ x ^ 2) (stateMeasure σ) :=
      (memLp_id_stateMeasure σ 2).integrable_sq
    refine ((hi₂.const_mul (k ^ 2)).add (integrable_const (gaussianCondRisk g 0))).mono'
      hm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    unfold G
    rw [Real.norm_eq_abs, abs_of_nonneg (stage1PointwiseCost_nonneg _ _ _ _)]
    simpa [stage1PointwiseCost] using hmin x 0
  let τ : NNReal := ⟨σ ^ 2, sq_nonneg σ⟩
  have ht : τ ≠ 0 := by
    intro ht
    have hu : σ ^ 2 = 0 := congrArg NNReal.toReal ht
    exact (sq_pos_of_pos hσ).ne' hu
  have hs : stateMeasure σ = gaussianReal 0 τ := rfl
  let F (x : ℝ) := density σ x * G x
  have hF : Integrable F := by
    rw [hs, gaussianReal_of_var_ne_zero 0 ht, integrable_withDensity_iff
      (measurable_gaussianPDF 0 τ) (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at hi
    change Integrable (fun x ↦ gaussianPDFReal 0 τ x * G x)
    simpa only [toReal_gaussianPDF, mul_comm] using hi
  have he : optimalCost k σ = ∫ x, F x := by
    rw [← hval, witsenhausenCost_eq_integral_stage1PointwiseCost _ _ hf' hg' ha (ae_of_all _ hlin)]
    change (∫ x, G x ∂stateMeasure σ) = _
    rw [hs, integral_gaussianReal_eq_integral_smul ht]
    simp only [smul_eq_mul, F, density, τ]
  rw [he]
  refine shifted_rows (n := n) (a := a) hd hF
    (fun x ↦ mul_nonneg (gaussianPDFReal_nonneg _ _ _) (stage1PointwiseCost_nonneg _ _ _ _))
    hL ?_
  intro z hz
  refine H z hz (fun i ↦ f (((i : ℝ) - a) * d + z)) ?_ g ⟨hg.monotone, _, _, ha, hlin⟩
  intro i _ j _ hij
  exact hf.monotone (add_le_add (mul_le_mul_of_nonneg_right
    (sub_le_sub (by exact_mod_cast hij) le_rfl) hd.le) le_rfl)

/-- Certificate theorem for every positive cost parameter and source deviation.
The original optimization is over all Borel pairs. -/
theorem lower_of_rows {ι : Type*} {J : Finset ι} {C E : ι → ℕ → ℝ}
    {V : ι → ℝ} {θ : ℝ → ι → ℝ}
    (hk : 0 < k) (hσ : 0 < σ) (hd : 0 < d)
    (h : ∀ j ∈ J, RowBound n (fun i ↦ ((i : ℝ) - a) * d) (C j) (E j) (V j))
    (hc : Continuous (fun z ↦ ∑ j ∈ J, θ z j * V j))
    (hθ : ∀ z ∈ Set.Icc (-(d / 2)) (d / 2), ∀ j ∈ J, 0 ≤ θ z j)
    (hC : ∀ z ∈ Set.Icc (-(d / 2)) (d / 2), ∀ i < n,
      ∑ j ∈ J, θ z j * C j i ≤ k ^ 2 * density σ (((i : ℝ) - a) * d + z))
    (hE : ∀ z ∈ Set.Icc (-(d / 2)) (d / 2), ∀ i < n,
      ∑ j ∈ J, θ z j * E j i ≤ density σ (((i : ℝ) - a) * d + z)) :
    (∫ z in -(d / 2)..(d / 2), ∑ j ∈ J, θ z j * V j) ≤ optimalCost k σ := by
  apply continuous_lower (n := n) (a := a) hk hσ hd hc
  intro z hz s hs g hg
  exact combine (w := fun i ↦ density σ (((i : ℝ) - a) * d + z))
    (fun j hj ↦ (h j hj).translate z) (hθ z hz) (hC z hz) (hE z hz) hs hg

end

end Paper5
