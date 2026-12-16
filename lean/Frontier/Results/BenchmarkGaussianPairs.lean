/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.BenchmarkDecoder

/-!
# An upper bound for a single Gaussian interval increment

The likelihood at every intermediate signal exceeds the smaller of the two
endpoint likelihoods. One can thus bound an increment by a sum of just two
Gaussian densities, with a coefficient depending on the whole prior mass
of the interval. This is useful even for repeated and very remote levels.
-/

@[expose] public section

open Finset Real MeasureTheory ProbabilityTheory

namespace Frontier.Benchmark.Truncation

noncomputable section

/-- The prior mass of a closed interval of indices. -/
def spanMass (w : ℕ → ℝ) (i j : ℕ) := ∑ k ∈ Ico i (j + 1), w k

variable {w s : ℕ → ℝ} {n i j : ℕ}

theorem spanMass_pos (hw : ∀ k < n, 0 < w k) (h : i ≤ j) (hj : j < n) :
    0 < spanMass w i j :=
  sum_pos (fun k hk ↦ hw k (lt_of_lt_of_le (mem_Ico.mp hk).2 hj))
    ⟨i, mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_of_le h⟩⟩

private lemma split_mass (w : ℕ → ℝ) (h : i < j) :
    spanMass w i j = w i + (∑ k ∈ Ico (i + 1) j, w k) + w j := by
  unfold spanMass
  rw [sum_Ico_succ_top h.le, sum_Ico_eq_sub _ h.le, sum_Ico_eq_sub _ h, sum_range_succ]
  ring

/-- The upper bound on the quadratic factor does not require the levels to be ordered. -/
theorem charge_le_span {A B C g t : ℝ} (ha : 0 < A) (hb : 0 ≤ B) (hc : 0 < C) :
    charge A B C g t ≤ A * C / (A + B + C) * (g + t) ^ 2 := by
  unfold charge
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h₁ : A / (A + B) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have h₂ : C / (B + C) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg g),
    mul_le_mul_of_nonneg_right h₂ (sq_nonneg t)]

theorem increment_le_span (hw : ∀ k < n, 0 < w k) (s : ℕ → ℝ)
    (h : i < j) (hj : j < n) :
    increment w s i j ≤ w i * w j / spanMass w i j * (s j - s i) ^ 2 := by
  have hb : 0 ≤ ∑ k ∈ Ico (i + 1) j, w k :=
    sum_nonneg fun k hk ↦ (hw k ((mem_Ico.mp hk).2.trans hj)).le
  rw [increment_eq_charge hw h hj, split_mass w h]
  refine (charge_le_span (hw _ (h.trans hj)) hb (hw _ hj)).trans_eq ?_
  ring

private lemma between {a b c y : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    gaussianPDFReal 0 1 (y - a) * gaussianPDFReal 0 1 (y - c) ≤
      gaussianPDFReal 0 1 (y - b) *
        (gaussianPDFReal 0 1 (y - a) + gaussianPDFReal 0 1 (y - c)) := by
  have ha := gaussianPDFReal_nonneg 0 1 (y - a)
  have hb := gaussianPDFReal_nonneg 0 1 (y - b)
  have hc := gaussianPDFReal_nonneg 0 1 (y - c)
  have dec (x x' : ℝ) (h : x ^ 2 ≤ x' ^ 2) :
      gaussianPDFReal 0 1 x' ≤ gaussianPDFReal 0 1 x := by
    rw [gaussianPDFReal_zero_one_eq, gaussianPDFReal_zero_one_eq]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity)
  rcases le_total b y with h | h
  · have hx : (y - b) ^ 2 ≤ (y - a) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) _
    exact mul_le_mul (dec _ _ hx) (le_add_of_nonneg_left ha) hc hb
  · have hx : (y - b) ^ 2 ≤ (y - c) ^ 2 := by
      rw [← neg_sq (y - b), ← neg_sq (y - c)]
      exact pow_le_pow_left₀ (by linarith) (by linarith) _
    rw [mul_comm (gaussianPDFReal _ _ (y - a))]
    exact mul_le_mul (dec _ _ hx) (le_add_of_nonneg_right hc) ha hb

private lemma mass_compare (hw : ∀ k < n, 0 < w k) (hs : MonotoneOn s (Set.Iio n))
    (h : i < j) (hj : j < n) (y : ℝ) :
    spanMass w i j * (gaussianPDFReal 0 1 (y - s i) * gaussianPDFReal 0 1 (y - s j)) ≤
      spanMass (observation w s y) i j *
        (gaussianPDFReal 0 1 (y - s i) + gaussianPDFReal 0 1 (y - s j)) := by
  unfold spanMass
  rw [sum_mul, sum_mul]
  refine sum_le_sum fun k hk ↦ ?_
  obtain ⟨hik, hkj⟩ := mem_Ico.mp hk
  have hk' : k < n := hkj.trans_le hj
  rw [observation, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (between (hs (h.trans hj) hk' hik) (hs hk' hj (Nat.le_of_lt_succ hkj))) (hw k hk').le

/-- The comparison has the product of the two prior weights in the numerator.
The denominator uses all prior weights on the interval, without likelihoods. -/
theorem increment_le_ends (hw : ∀ k < n, 0 < w k) (hs : MonotoneOn s (Set.Iio n))
    (h : i < j) (hj : j < n) (y : ℝ) :
    increment (observation w s y) s i j ≤
      w i * w j / spanMass w i j * (s j - s i) ^ 2 *
        (gaussianPDFReal 0 1 (y - s i) + gaussianPDFReal 0 1 (y - s j)) := by
  have ho : ∀ k < n, 0 < observation w s y k := fun k hk ↦
    mul_pos (hw k hk) (gaussianPDFReal_pos _ _ _ one_ne_zero)
  have ha := spanMass_pos hw h.le hj
  have hb := spanMass_pos ho h.le hj
  refine (increment_le_span ho s h hj).trans ?_
  rw [mul_right_comm (w i * w j / _)]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hb ha]
  have hu := mul_le_mul_of_nonneg_left (mass_compare hw hs h hj y)
    (mul_pos (hw i (h.trans hj)) (hw j hj)).le
  rw [observation, observation]
  linarith only [hu]

end

end Frontier.Benchmark.Truncation
