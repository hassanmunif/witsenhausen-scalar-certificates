/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.BenchmarkScore

/-!
# Dilation and cancellation of the score

Mix the decoder with the identity before dilating the observation scale.
Once the score cancels, the remaining error from the density ratio is
controlled by a square and the second, fourth and sixth Gaussian moments.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Witsenhausen Real

namespace Frontier.Benchmark.Dyadic

noncomputable section

local notation "φ" => gaussianPDFReal 0 1

/-- Coefficient of the original decoder risk after dilation and mixing. -/
def eta (a k L : ℝ) : ℝ := (1 - a) ^ 2 + a * k * (1 - a) * L / 2

/-- Constant part of the estimate per unit of mass. It may be negative. -/
def offset (a k L : ℝ) : ℝ := -a ^ 2 + a * k * (3 * a + 15 * (1 - a) / (2 * L))

private lemma normal_difference {b : ℝ} (hb : 1 ≤ b) (z : ℝ) :
    0 ≤ φ z - φ (b * z) ∧ φ z - φ (b * z) ≤ (b ^ 2 - 1) * z ^ 2 * φ z / 2 := by
  have hk : 0 ≤ b ^ 2 - 1 := by nlinarith
  have he : φ (b * z) = φ z * exp (-(b ^ 2 - 1) * z ^ 2 / 2) := by
    simp only [gaussianPDFReal_zero_one_eq, mul_assoc, ← exp_add]
    ring_nf
  rw [he]
  have hp := gaussianPDFReal_nonneg 0 1 z
  constructor
  · have hh : -(b ^ 2 - 1) * z ^ 2 / 2 ≤ 0 := by
      linarith only [mul_nonneg hk (sq_nonneg z)]
    exact sub_nonneg.mpr (mul_le_of_le_one_right hp (exp_le_one_iff.mpr hh))
  · linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp (-(b ^ 2 - 1) * z ^ 2 / 2)) hp]

private lemma cubic_young (e z : ℝ) {L : ℝ} (hL : 0 < L) :
    z ^ 3 * e ≤ (L * e ^ 2 + z ^ 6 / L) / 2 := by
  field_simp
  nlinarith only [sq_nonneg (L * e - z ^ 3)]

private lemma normal_young {a b L : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 1 ≤ b)
    (hL : 0 < L) (e z : ℝ) :
    2 * (φ z - φ (b * z)) * (z * ((1 - a) * e + a * z)) ≤
      (b ^ 2 - 1) * φ z * ((1 - a) * ((L * e ^ 2 + z ^ 6 / L) / 2) + a * z ^ 4) := by
  have hk : 0 ≤ b ^ 2 - 1 := by nlinarith
  have hp := gaussianPDFReal_nonneg 0 1 z
  have hn := sub_nonneg.mpr ha'
  obtain ⟨hl, hh⟩ := normal_difference hb z
  rcases le_total (z * ((1 - a) * e + a * z)) 0 with h | h
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) h).trans (by positivity)
  have he := mul_le_mul_of_nonneg_left hh (show (0 : ℝ) ≤ 2 by norm_num)
  refine (mul_le_mul_of_nonneg_right he h).trans ?_
  have hu := mul_le_mul_of_nonneg_left (cubic_young e z hL) hn
  have ht := mul_le_mul_of_nonneg_left hu (mul_nonneg hk hp)
  linarith only [ht]

private lemma combined_point {a b L : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 1 ≤ b)
    (hL : 0 < L) (e z : ℝ) :
    let k := b ^ 2 - 1
    let m := (1 - a) * e + a * z
    φ z * m ^ 2 - 2 * a * (φ (b * z) * (z * m)) ≤
      eta a k L * (φ z * e ^ 2) + (-a ^ 2) * (φ z * z ^ 2) +
        a ^ 2 * k * (φ z * z ^ 4) + (a * k * (1 - a) / (2 * L)) * (φ z * z ^ 6) := by
  dsimp only [eta]
  have hn := mul_le_mul_of_nonneg_left (normal_young ha ha' hb hL e z) ha
  linear_combination hn

private def penalty (g : ℝ → ℝ) (s a k L z : ℝ) : ℝ :=
  eta a k L * (φ z * (s - g (s + z)) ^ 2) + (-a ^ 2) * (φ z * z ^ 2) +
    a ^ 2 * k * (φ z * z ^ 4) + (a * k * (1 - a) / (2 * L)) * (φ z * z ^ 6)

private lemma penalty_int {g : ℝ → ℝ} (hg : Admissible g) (s a k L : ℝ) :
    Integrable (penalty g s a k L) ∧ (∫ z, penalty g s a k L z) =
      eta a k L * gaussianCondRisk g s + offset a k L := by
  have hi : Integrable (fun z ↦ φ z * (s - g (s + z)) ^ 2) := shift_loss_int hg 0 0 s s
  have h₀ := hi.const_mul (eta a k L)
  have h₂ := (power_int 2).const_mul (-a ^ 2)
  have h₄ := (power_int 4).const_mul (a ^ 2 * k)
  have h₆ := (power_int 6).const_mul (a * k * (1 - a) / (2 * L))
  refine ⟨((h₀.add h₂).add h₄).add h₆, ?_⟩
  unfold penalty
  have h₃ : Integrable (fun z ↦ eta a k L * (φ z * (s - g (s + z)) ^ 2) +
      (-a ^ 2) * (φ z * z ^ 2)) := h₀.add h₂
  have h₅ : Integrable (fun z ↦ eta a k L * (φ z * (s - g (s + z)) ^ 2) +
      (-a ^ 2) * (φ z * z ^ 2) + a ^ 2 * k * (φ z * z ^ 4)) := h₃.add h₄
  rw [integral_add h₅ h₆, integral_add h₃ h₄,
    integral_add h₀ h₂, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, power_two, power_four, power_six, ← risk_zero 0, risk]
  simp only [density, offset]
  ring

/-- After changing the scale, the cost of the trial decoder minus its score
is bounded by a multiple of the original decoder risk and a constant. -/
theorem cancelled {g : ℝ → ℝ} (hg : Admissible g) {a b L : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 1 ≤ b) (hL : 0 < L) (s : ℝ) :
    b ^ 3 * gaussianCondRisk (mix g a) s - 2 * a * score (scale (mix g a) b) (b * s) ≤
      b ^ 3 * (eta a (b ^ 2 - 1) L * gaussianCondRisk g s + offset a (b ^ 2 - 1) L) := by
  have hb' : 0 < b := lt_of_lt_of_le zero_lt_one hb
  have hm := mix_ok hg ha ha'
  let G := scale (mix g a) b
  let F (z : ℝ) := φ z * (z * (G (b * s + z) - b * s))
  have hi : Integrable F := score_int (scale_ok hm hb') _ _
  have he : score G (b * s) = ∫ z, b * F (b * z) := by
    have H := Measure.integral_comp_mul_left F b
    rw [abs_of_pos (inv_pos.mpr hb'), smul_eq_mul] at H
    rw [integral_const_mul, H, ← mul_assoc, mul_inv_cancel₀ hb'.ne', one_mul]
    rfl
  have hr : Integrable (fun z ↦ φ z * (s - mix g a (s + z)) ^ 2) := shift_loss_int hm 0 0 s s
  have hsc : Integrable (fun z ↦ b * F (b * z)) :=
    ((integrable_comp_mul_left_iff F hb'.ne').mpr hi).const_mul _
  have hp := penalty_int hg s a (b ^ 2 - 1) L
  rw [← hp.2, he, ← risk_zero 0, risk]
  simp only [density]
  rw [← integral_const_mul, ← integral_const_mul (2 * a), ← integral_const_mul (b ^ 3),
    ← integral_sub (hr.const_mul _) (hsc.const_mul _)]
  refine integral_mono ((hr.const_mul _).sub (hsc.const_mul _)) (hp.1.const_mul _) (fun z ↦ ?_)
  change b ^ 3 * (φ z * (s - mix g a (s + z)) ^ 2) - 2 * a * (b * F (b * z)) ≤
    b ^ 3 * penalty g s a (b ^ 2 - 1) L z
  have hx : (b * s + b * z) / b = s + z := by field_simp
  have H := mul_le_mul_of_nonneg_left (combined_point ha ha' hb hL (g (s + z) - s) z)
    (show 0 ≤ b ^ 3 by positivity)
  dsimp only [F, G, scale]
  rw [hx]
  unfold mix penalty
  convert H using 1 <;> ring

end

end Frontier.Benchmark.Dyadic
