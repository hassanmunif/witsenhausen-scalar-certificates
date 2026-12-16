/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.BenchmarkMesh
public import Frontier.Results.BenchmarkDecoder
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The scalar Gaussian source grid

An interior tent has at least its nominal Gaussian mass times a factor
depending on the spacing alone. The node estimate is then combined with
the source rule, placing the infimum over Borel policies on a finite mesh.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Witsenhausen Finset Real

namespace Frontier.Benchmark

noncomputable section

private theorem density_shift (z x : ℝ) :
    gaussianPDFReal 0 25 (x + z) =
      gaussianPDFReal 0 25 z * exp (-(x ^ 2 + 2 * z * x) / 50) := by
  simp only [gaussianPDFReal, sub_zero, NNReal.coe_ofNat, mul_assoc, ← exp_add]
  congr 2
  ring

/-- Symmetric translations of the benchmark density obey a quadratic minorant
at every distance from the origin. -/
theorem density_symmetric_lower (z x : ℝ) :
    2 * (1 - x ^ 2 / 50) * gaussianPDFReal 0 25 z ≤
      gaussianPDFReal 0 25 (x + z) + gaussianPDFReal 0 25 (-x + z) := by
  rw [density_shift z x, density_shift z (-x), ← mul_add, mul_comm _ (gaussianPDFReal 0 25 z)]
  refine mul_le_mul_of_nonneg_left ?_ (gaussianPDFReal_nonneg _ _ _)
  linarith only [Real.add_one_le_exp (-(x ^ 2 + 2 * z * x) / 50),
    Real.add_one_le_exp (-((-x) ^ 2 + 2 * z * -x) / 50)]

private theorem quadratic_hat {q : ℝ} (hq : 0 < q) :
    (∫ x in (0 : ℝ)..q, 2 * (1 - x ^ 2 / 50) * (1 - x / q)) =
      q * (1 - q ^ 2 / 300) := by
  let F (x : ℝ) := 2 * x - x ^ 2 / q - x ^ 3 / 75 + x ^ 4 / (100 * q)
  have hd (x : ℝ) : HasDerivAt F (2 * (1 - x ^ 2 / 50) * (1 - x / q)) x := by
    unfold F
    convert (((((hasDerivAt_id' x).const_mul 2).sub
      (((hasDerivAt_id' x).pow 2).div_const q)).sub
        (((hasDerivAt_id' x).pow 3).div_const 75)).add
        (((hasDerivAt_id' x).pow 4).div_const (100 * q))) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
    ((by fun_prop : Continuous (fun x : ℝ ↦
      2 * (1 - x ^ 2 / 50) * (1 - x / q))).intervalIntegrable _ _)]
  unfold F
  field_simp
  ring

private theorem int_symmetric {q : ℝ} (hq : 0 < q) {F : ℝ → ℝ} (hF : Continuous F)
    (hi : Integrable F volume) (hp : ∀ x, 0 ≤ F x) :
    (∫ x in (0 : ℝ)..q, F x + F (-x)) ≤ ∫ x, F x := by
  rw [intervalIntegral.integral_add (hF.intervalIntegrable _ _)
      ((show Continuous (fun x ↦ F (-x)) from hF.comp continuous_neg).intervalIntegrable _ _),
    intervalIntegral.integral_comp_neg, neg_zero, add_comm,
    intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable _ _)
      (hF.intervalIntegrable _ _), intervalIntegral.integral_of_le (by linarith : -q ≤ q)]
  exact setIntegral_le_integral hi (ae_of_all _ hp)

/-- Lower enclosure for the true Gaussian mass of a triangular weight.
No restriction on z or tail cutoff is required. -/
theorem gaussian_tent_mass {q : ℝ} (hq : 0 < q) (z : ℝ) :
    q * (1 - q ^ 2 / 300) * gaussianPDFReal 0 25 z ≤
      ∫ x, tent q (x - z) ∂stateMeasure 5 := by
  let F (x : ℝ) := gaussianPDFReal 0 25 (x + z) * tent q x
  have hc : Continuous F := by
    unfold F tent gaussianPDFReal
    fun_prop
  have hp (x : ℝ) : 0 ≤ F x := mul_nonneg (gaussianPDFReal_nonneg _ _ _) (le_max_right _ _)
  have hi : Integrable F volume := by
    refine ((integrable_gaussianPDFReal 0 25).comp_add_right z).mono'
      hc.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hp x)]
    exact mul_le_of_le_one_right (gaussianPDFReal_nonneg _ _ _)
      (max_le (sub_le_self _ (by positivity)) zero_le_one)
  have hg : stateMeasure 5 = gaussianReal 0 25 := by
    unfold stateMeasure
    congr 1
    ext
    norm_num
  have he : (∫ x, tent q (x - z) ∂stateMeasure 5) = ∫ x, F x := by
    rw [hg, integral_gaussianReal_eq_integral_smul (by norm_num : (25 : NNReal) ≠ 0)]
    simp_rw [smul_eq_mul]
    rw [← integral_add_right_eq_self (μ := volume)
      (fun x ↦ gaussianPDFReal 0 25 x * tent q (x - z)) z]
    simp only [add_sub_cancel_right, F]
  rw [he, ← quadratic_hat hq, ← intervalIntegral.integral_mul_const]
  refine le_trans ?_ (int_symmetric hq hc hi hp)
  refine intervalIntegral.integral_mono_on hq.le
    ((by fun_prop : Continuous (fun x : ℝ ↦
      2 * (1 - x ^ 2 / 50) * (1 - x / q) * gaussianPDFReal 0 25 z)).intervalIntegrable _ _)
    ((hc.add (hc.comp continuous_neg)).intervalIntegrable _ _) ?_
  intro x hx
  have hw : 0 ≤ 1 - x / q := sub_nonneg.mpr ((div_le_iff₀ hq).mpr (by simpa using hx.2))
  simp only [F, tent, abs_neg, abs_of_nonneg hx.1, max_eq_left hw, ← add_mul]
  rw [mul_right_comm _ _ (gaussianPDFReal 0 25 z)]
  exact mul_le_mul_of_nonneg_right (density_symmetric_lower z x) hw

private def padded (n : ℕ) (v : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i = 0 ∨ i = n + 1 then 0 else v (i - 1)

private theorem sum_padded (n : ℕ) (v f : ℕ → ℝ) :
    ∑ i ∈ range (n + 1 + 1), padded n v i * f i =
      ∑ i ∈ range n, v i * f (i + 1) := by
  rw [sum_range_succ, sum_range_succ', show padded n v 0 = 0 by simp [padded],
    show padded n v (n + 1) = 0 by simp [padded], zero_mul, zero_mul, add_zero, add_zero]
  refine sum_congr rfl fun i hi ↦ ?_
  simp [padded, (mem_range.mp hi).ne]

/-- Every finite source rule allocates at most one unit of total mass. -/
theorem SourceRule.total {ι : Type*} {σ err : ℝ} {s : Finset ι} {z w : ι → ℝ}
    (rule : SourceRule σ s z w err) : ∑ i ∈ s, w i ≤ 1 := by
  calc
    _ ≤ ∑ i ∈ s, ∫ x, rule.hat i x ∂stateMeasure σ := sum_le_sum rule.mass
    _ = ∫ x, ∑ i ∈ s, rule.hat i x ∂stateMeasure σ :=
      (integral_finsetSum s rule.integrable).symm
    _ ≤ ∫ _ : ℝ, (1 : ℝ) ∂stateMeasure σ :=
      integral_mono (integrable_finsetSum s rule.integrable) (integrable_const _) rule.budget
    _ = 1 := by simp

/-- An ordered finite comparison on a uniform grid suffices at the benchmark.
The total mass bound is provided for charging any additive per-atom error. -/
theorem uniform_source_lower {a q L : ℝ} {v : ℕ → ℝ} {n : ℕ} (hq : 0 < q)
    (hw : ∀ i < n, v i ≤ q * (1 - q ^ 2 / 300) * gaussianPDFReal 0 25 (knot a q i))
    (hb : ∑ i ∈ range n, v i ≤ 1 → ∀ (u : ℕ → ℝ) (g : ℝ → ℝ) (A B : ℝ),
      MonotoneOn u (Set.Iio n) → Monotone g → 0 ≤ A → (∀ y, |g y| ≤ A * |y| + B) →
      L ≤ ∑ i ∈ range n, v i * stage1PointwiseCost (1 / 5) g (knot a q i) (u i)) :
    L - q ^ 2 / 100 ≤ optimalCost (1 / 5) 5 := by
  have he (i : ℕ) : knot (a - q) q (i + 1) = knot a q i := by
    simp only [knot, Nat.cast_add, Nat.cast_one]
    ring
  have hw' : ∀ i, 0 < i → i < n + 1 → padded n v i ≤
      ∫ x, tent q (x - knot (a - q) q i) ∂stateMeasure 5 := by
    rintro (_ | i) hi hin
    · omega
    rw [he, show padded n v (i + 1) = v i by simp [padded, show i ≠ n by omega]]
    exact (hw i (by omega)).trans (gaussian_tent_mass hq _)
  let rule := uniformRule 5 (a - q) hq (Nat.succ_pos n) (padded n v)
    (by simp [padded]) (by simp [padded]) hw'
  have hm : ∑ i ∈ range n, v i ≤ 1 := by
    have e := sum_padded n v (fun _ ↦ 1)
    simp only [mul_one] at e
    rw [← e]
    exact rule.total
  rw [show q ^ 2 / 100 = (1 / 5 : ℝ) ^ 2 * (q ^ 2 / 4) by ring]
  refine rule.le_optimalCost (by norm_num) (by norm_num) ?_
  intro Q hQ u hu
  obtain ⟨A, B, hA, _, hg⟩ := exists_linear_bound_gaussianBayesEstimator Q
  rw [sum_padded n v (fun i ↦
    stage1PointwiseCost (1 / 5) (gaussianBayesEstimator Q) (knot (a - q) q i) (u i))]
  simp_rw [he]
  refine hb hm (fun i ↦ u (i + 1)) _ A B ?_ (monotone_gaussianBayesEstimator Q) hA hg
  intro i hi j hj hij
  change i < n at hi
  change j < n at hj
  apply hu _ (mem_range.mpr (by omega)) _ (mem_range.mpr (by omega))
  rw [he, he]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hq.le) a

end

end Frontier.Benchmark
