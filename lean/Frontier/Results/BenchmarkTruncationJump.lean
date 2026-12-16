/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.BenchmarkTruncation
public import Frontier.Results.BenchmarkGaussianMiddle

/-!
# A Gaussian row attaining the linear factor in the truncation error

For T = 2q, all signals but the last are zero and the last is L = T/10.
The endpoint prior equals exp(−L²/2). On an observation interval of length
1/L immediately to the right of L, the two likelihoods differ by this
factor up to an absolute constant. The omitted increment is correspondingly
of order L² exp(−T²/100) throughout that interval.

The signal list is prescribed here. The assertion concerns the uniform
error over ordered lists, without optimizing over a common alphabet.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Real

namespace Frontier.Benchmark.Truncation

noncomputable section

/-- Only the last source atom of a row of length p+1 has a positive signal. -/
def lastSignal (p : ℕ) (L : ℝ) (i : ℕ) : ℝ := if i < p then 0 else L

variable {p q : ℕ} {m w : ℕ → ℝ} {L y : ℝ}

theorem lastSignal_monotone (p : ℕ) (hL : 0 ≤ L) : Monotone (lastSignal p L) := by
  intro i j hij
  unfold lastSignal
  split_ifs
  · exact le_rfl
  · exact hL
  · omega
  · exact le_rfl

private theorem last_increment (hm : ∀ i < p + 1, 0 < m i) (hp : 0 < p) (L : ℝ) :
    let B := ∑ i ∈ Ico 1 p, m i
    increment m (lastSignal p L) 0 p =
      m 0 * m p / (m 0 + B + m p) * (m p / (B + m p) * L ^ 2) := by
  have he : ∑ i ∈ Ico 1 p, m i * lastSignal p L i = 0 := by
    refine sum_eq_zero fun i hi ↦ ?_
    rw [lastSignal, ite_eq_left (mem_Ico.mp hi).2, mul_zero]
  have hz : interiorMean m (lastSignal p L) 0 p = 0 := by
    unfold interiorMean
    split_ifs
    · exact ite_eq_left hp
    · rw [he, zero_div]
  dsimp only
  rw [increment_eq_charge hm hp (Nat.lt_succ_self p), hz]
  simp [charge, lastSignal, hp]

private theorem last_estimate {A B C : ℝ} (ha : 0 ≤ A) (hc : 0 < C) (hac : A ≤ C)
    (hb : 0 ≤ B) (hbc : B ≤ 32 * C) (L : ℝ) :
    A / 1122 * L ^ 2 ≤ A * C / (A + B + C) * (C / (B + C) * L ^ 2) := by
  have h₁ : A / 34 ≤ A * C / (A + B + C) := by
    calc
      _ = A * C / (34 * C) := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have h₂ : 1 / 33 ≤ C / (B + C) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  calc
    _ = A / 34 * (1 / 33 * L ^ 2) := by ring
    _ ≤ _ := mul_le_mul h₁ (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _))
      (by positivity) (by positivity)

private theorem local_likelihood (hL : 1 ≤ L) (hy : y ∈ Set.Icc L (L + 1 / L)) :
    let ε := exp (-(L ^ 2 / 2))
    ε * exp (-1) * gaussianPDFReal 0 1 1 ≤ gaussianPDFReal 0 1 y ∧
      gaussianPDFReal 0 1 y ≤ ε * gaussianPDFReal 0 1 (y - L) := by
  have hL' := zero_lt_one.trans_le hL
  have hu : 0 ≤ y - L := sub_nonneg.mpr hy.1
  have hv : y - L ≤ 1 / L := by linarith only [hy.2]
  have ht : L * (y - L) ≤ 1 := by
    exact (mul_le_mul_of_nonneg_left hv hL'.le).trans_eq (mul_div_cancel₀ _ hL'.ne')
  have hs : (y - L) ^ 2 ≤ 1 := by
    have hh := hv.trans (div_le_self zero_le_one hL)
    simpa using pow_le_pow_left₀ hu hh 2
  dsimp only
  simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
  constructor
  · rw [← exp_add, mul_left_comm, ← exp_add]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
    linarith only [ht, hs]
  · rw [mul_left_comm, ← exp_add]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
    linarith only [mul_nonneg hL'.le hu]

/-- At the matching endpoint prior, a single long jump has a substantial mixed
increment on an entire interval. Only the total interior prior is needed. -/
theorem last_jump_pointwise (hw : ∀ i < p + 1, 0 < w i) (hp : 0 < p)
    (hL : 1 ≤ L) (h₀ : w 0 = exp (-(L ^ 2 / 2))) (he : w p = w 0)
    (hW : ∑ i ∈ Ico 1 p, w i ≤ 32) (hy : y ∈ Set.Icc L (L + 1 / L)) :
    (w 0) ^ 2 * exp (-1) * gaussianPDFReal 0 1 1 / 1122 * L ^ 2 ≤
      increment (observation w (lastSignal p L) y) (lastSignal p L) 0 p := by
  let m := observation w (lastSignal p L) y
  have hm (i : ℕ) (hi : i < p + 1) : 0 < m i :=
    mul_pos (hw i hi) (gaussianPDFReal_pos _ _ _ one_ne_zero)
  have hm₀ : m 0 = w 0 * gaussianPDFReal 0 1 y := by simp [m, observation, lastSignal, hp]
  have hm₁ : m p = w 0 * gaussianPDFReal 0 1 (y - L) := by simp [m, observation, lastSignal, he]
  have hε : w 0 ≤ 1 := h₀.le.trans (exp_le_one_iff.mpr (by linarith [sq_nonneg L]))
  obtain ⟨hl, hu⟩ := local_likelihood hL hy
  rw [← h₀] at hl hu
  rw [← hm₁] at hu
  have ha := hm 0 (Nat.zero_lt_succ _)
  have hc := hm p (Nat.lt_succ_self _)
  have hac : m 0 ≤ m p := by
    rw [hm₀]
    exact (mul_le_of_le_one_left (gaussianPDFReal_nonneg _ _ _) hε).trans hu
  have hb : 0 ≤ ∑ i ∈ Ico 1 p, m i :=
    sum_nonneg fun i hi ↦ (hm i ((mem_Ico.mp hi).2.trans (Nat.lt_succ_self _))).le
  have hbc : ∑ i ∈ Ico 1 p, m i ≤ 32 * m p := by
    calc
      _ = (∑ i ∈ Ico 1 p, w i) * gaussianPDFReal 0 1 y := by
        rw [sum_mul]
        refine sum_congr rfl fun i hi ↦ ?_
        simp [m, observation, lastSignal, (mem_Ico.mp hi).2]
      _ ≤ _ := mul_le_mul hW hu (gaussianPDFReal_nonneg _ _ _) (by norm_num)
  rw [last_increment hm hp]
  refine le_trans ?_ (last_estimate ha.le hc hac hb hbc L)
  refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by norm_num)) (sq_nonneg _)
  rw [hm₀]
  linarith only [mul_le_mul_of_nonneg_left hl (hw 0 (Nat.zero_lt_succ _)).le]

/-- The factor T in the uniform bound over prescribed ordered lists cannot
be removed. The source weights are exactly Gaussian and T = 2q. -/
theorem last_jump_lower {q : ℕ} (hq : 5 ≤ q) (D : ℝ) :
    let w := Exact.prior (-(q : ℝ)) 1
    let s := lastSignal (2 * q) ((q : ℝ) / 5)
    gaussianPDFReal 0 1 1 / (11220 * exp 1) * (2 * (q : ℝ)) *
        exp (-((2 * (q : ℝ)) ^ 2 / 100)) ≤
      fullRisk (2 * q + 1) w s - retainedRisk (2 * q + 1) (2 * q) D w s := by
  let p := 2 * q
  let w := Exact.prior (-(q : ℝ)) 1
  let L := (q : ℝ) / 5
  let s := lastSignal p L
  have hp : 0 < p := by unfold p; omega
  have hL : 1 ≤ L := by
    have hh : (5 : ℝ) ≤ q := by exact_mod_cast hq
    unfold L
    linarith
  have hL' := zero_lt_one.trans_le hL
  have hw (i : ℕ) (_ : i < p + 1) : 0 < w i := Exact.prior_pos _ _ _
  have h₀ : w 0 = exp (-(L ^ 2 / 2)) := by
    simp only [w, Exact.prior, Exact.site, L, Nat.cast_zero]
    congr 1
    ring
  have he : w p = w 0 := by
    simp only [w, Exact.prior, Exact.site, p, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero]
    congr 1
    ring
  have hW : ∑ i ∈ Ico 1 p, w i ≤ 32 := by
    calc
      _ ≤ ∑ i ∈ range (p + 1), w i :=
        sum_le_sum_of_subset_of_nonneg
          (fun i hi ↦ mem_range.mpr ((mem_Ico.mp hi).2.trans (Nat.lt_succ_self _)))
          fun i hi _ ↦ (hw i (mem_range.mp hi)).le
      _ ≤ _ := by
        simpa [w] using Exact.prior_le (-(q : ℝ)) (by norm_num : (0 : ℝ) < 1)
          (by norm_num) (p + 1)
  have hs : MonotoneOn s (Set.Iio (p + 1)) :=
    fun _ _ _ _ h ↦ lastSignal_monotone p hL'.le h
  have hab : L ≤ L + 1 / L := le_add_of_nonneg_right (by positivity)
  have hh := omitted_single (p := p) (D := D) hw hs hp (Nat.lt_succ_self p)
    (by omega) hab (fun _ hy ↦ last_jump_pointwise hw hp hL h₀ he hW hy)
  refine le_trans (le_of_eq ?_) hh
  have hsq : (w 0) ^ 2 = exp (-((2 * (q : ℝ)) ^ 2 / 100)) := by
    rw [h₀, sq (exp _), ← exp_add]
    unfold L
    congr 1
    ring
  have hq' : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  rw [hsq, exp_neg (1 : ℝ)]
  unfold L
  field_simp
  ring

end

end Frontier.Benchmark.Truncation
