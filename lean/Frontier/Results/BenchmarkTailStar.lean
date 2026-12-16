/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.BenchmarkTailPair
public import Frontier.Results.BenchmarkTailWeights

/-!
# Four binary comparisons paid from one inner source point

For arbitrary signals and a common decoder, control cost pays for the
discrepancy between the source and signal distances. Each of the four
comparisons uses a fraction of the inner point, with total use at most one.
-/

@[expose] public section

open ProbabilityTheory Witsenhausen Real Finset

namespace Frontier.Benchmark.Tail

noncomputable section

private lemma distance (x x' u v a : ℝ) (ha : 0 < a) :
    a / (25 * (1 + a)) * (|x' - x| - |v - u|) ^ 2 ≤
    a * ((1 / 5) ^ 2 * (u - x) ^ 2) + (1 / 5) ^ 2 * (v - x') ^ 2 := by
  have h : (|x' - x| - |v - u|) ^ 2 ≤ (x' - x - (v - u)) ^ 2 := by
    rw [← sq_abs (|x' - x| - |v - u|), ← sq_abs (x' - x - (v - u))]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_abs_sub_abs_le_abs_sub _ _) _
  refine (mul_le_mul_of_nonneg_left h (by positivity :
    0 ≤ a / (25 * (1 + a)))).trans ?_
  field_simp
  linarith only [sq_nonneg (a * (u - x) + (v - x'))]

private lemma link {x x' u v a t b : ℝ} {g : ℝ → ℝ}
    (ha : 0 < a) (ht : t ≤ a) (h₁ : t ≤ 1)
    (h : b ≤ a / (25 * (1 + a)) * (|x' - x| - |v - u|) ^ 2 +
      t * (gaussianCondRisk g u + gaussianCondRisk g v)) :
    b ≤ a * stage1PointwiseCost (1 / 5) g x u + stage1PointwiseCost (1 / 5) g x' v := by
  unfold stage1PointwiseCost
  linarith only [h, distance x x' u v a ha,
    mul_le_mul_of_nonneg_right ht (gaussianCondRisk_nonneg g u),
    mul_le_mul_of_nonneg_right h₁ (gaussianCondRisk_nonneg g v)]

private lemma either_order {g : ℝ → ℝ} (hg : Measurable g)
    {A B : ℝ} (hA : 0 ≤ A) (hl : ∀ y, |g y| ≤ A * |y| + B) (u v : ℝ) :
    Adequate pitch |v - u| (gaussianCondRisk g u + gaussianCondRisk g v) := by
  rcases le_total u v with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact adequate_of_signals le_pitch pitch_le hg hA hl h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub, add_comm]
    exact adequate_of_signals le_pitch pitch_le hg hA hl h

/-- One-sided weighted bound. No relation between the five signals is required. -/
theorem one_side {z : ℝ} (hz : -(pitch / 2) ≤ z) (x s : ℕ → ℝ)
    (hx : ∀ j, |x j - x 0| = (j : ℝ) * pitch)
    {g : ℝ → ℝ} (hg : Measurable g) {A B : ℝ}
    (hA : 0 ≤ A) (hl : ∀ y, |g y| ≤ A * |y| + B) :
    bonus z ≤ ∑ j ∈ range 5, mass z j * stage1PointwiseCost (1 / 5) g (x j) (s j) := by
  let C (j : ℕ) := stage1PointwiseCost (1 / 5) g (x j) (s j)
  have he (j : ℕ) := either_order hg hA hl (s 0) (s j)
  have h₁ : 0.014 ≤ 3 / 5 * C 0 + C 1 := by
    apply link (t := 3 / 5) (by norm_num) le_rfl (by norm_num)
    rw [hx]
    have hu := (he 1).1
    norm_num at hu ⊢
    exact hu
  have h₂ : 0.100 ≤ 2 * C 0 + C 2 := by
    apply link (t := 1) (by norm_num) (by norm_num) le_rfl
    rw [hx]
    have hu := (he 2).2.1
    norm_num at hu ⊢
    exact hu
  have h₃ : 0.260 ≤ 7 / 2 * C 0 + C 3 := by
    apply link (t := 1) (by norm_num) (by norm_num) le_rfl
    rw [hx]
    have hu := (he 3).2.2.1
    norm_num at hu ⊢
    exact hu
  have h₄ : 0.140 ≤ 2 * C 0 + C 4 := by
    apply link (t := 1) (by norm_num) (by norm_num) le_rfl
    rw [hx]
    have hu := (he 4).2.2.2
    norm_num at hu ⊢
    exact hu
  have h₀ : 0 ≤ C 0 := stage1PointwiseCost_nonneg _ _ _ _
  change bonus z ≤ ∑ j ∈ range 5, mass z j * C j
  simp only [sum_range_succ, sum_range_zero, zero_add, bonus]
  linarith only [mul_le_mul_of_nonneg_right (budget hz) h₀,
    mul_le_mul_of_nonneg_right h₁ (mass_nonneg z 1),
    mul_le_mul_of_nonneg_right h₂ (mass_nonneg z 2),
    mul_le_mul_of_nonneg_right h₃ (mass_nonneg z 3),
    mul_le_mul_of_nonneg_right h₄ (mass_nonneg z 4)]

end

end Frontier.Benchmark.Tail
