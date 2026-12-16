/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.BenchmarkScore
import Frontier.Results.BenchmarkQuarticAlgebra

/-!
# Translation inequalities for the Gaussian score

Both estimates use the same constant under the two translated integrals.
Monotonicity then supplies the correct sign on either half-line.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real

namespace Frontier.Benchmark.Dyadic

noncomputable section

local notation "φ" => gaussianPDFReal 0 1

private lemma translate_pair (z d : ℝ) :
    φ (z - d) = φ z * exp (-(d ^ 2) / 2) * exp (d * z) ∧
    φ (z + d) = φ z * exp (-(d ^ 2) / 2) * exp (-(d * z)) := by
  simp only [gaussianPDFReal_zero_one_eq, mul_assoc, ← exp_add]
  constructor <;> ring_nf

private lemma sinh_bounds {g : ℝ → ℝ} (hg : Monotone g) (u z : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    d * z * (g (u + z) - g u) ≤ sinh (d * z) * (g (u + z) - g u) ∧
    sinh (d * z) * (g (u + z) - g u) ≤ d * z * cosh (d * z) * (g (u + z) - g u) := by
  rcases le_total 0 z with h | h
  · have H := sub_nonneg.mpr (hg (le_add_of_nonneg_right (a := u) h))
    exact ⟨mul_le_mul_of_nonneg_right (self_le_sinh_iff.mpr (mul_nonneg hd h)) H,
      mul_le_mul_of_nonneg_right (Quartic.sinh_tangent (mul_nonneg hd h)) H⟩
  · have H := sub_nonpos.mpr (hg (add_le_of_nonpos_right (a := u) h))
    have ht := Quartic.sinh_tangent (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hd h))
    rw [sinh_neg, cosh_neg, neg_mul, neg_le_neg_iff] at ht
    exact ⟨mul_le_mul_of_nonpos_right
      (sinh_le_self_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hd h)) H,
      mul_le_mul_of_nonpos_right ht H⟩

private lemma score_pair_point {g : ℝ → ℝ} (hg : Monotone g) (u z : ℝ)
    {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1) :
    (1 - 2 * d ^ 2) * (φ z * (z * (g (u + z) - g u))) ≤
      (φ (z - d) * ((z - d) * (g (u + z) - g u)) +
        φ (z + d) * ((z + d) * (g (u + z) - g u))) / 2 := by
  let e := g (u + z) - g u
  have he : 0 ≤ z * e := by
    rcases le_total 0 z with h | h
    · exact mul_nonneg h (sub_nonneg.mpr (hg (le_add_of_nonneg_right h)))
    · exact mul_nonneg_of_nonpos_of_nonpos h (sub_nonpos.mpr (hg (add_le_of_nonpos_right h)))
  have ht : 0 ≤ 1 - d ^ 2 := by nlinarith
  have hm : 1 - 2 * d ^ 2 ≤ exp (-(d ^ 2) / 2) * (1 - d ^ 2) := by
    have H := mul_le_mul_of_nonneg_right (add_one_le_exp (-(d ^ 2) / 2)) ht
    nlinarith only [H, sq_nonneg d, sq_nonneg (d ^ 2)]
  have hs : (1 - d ^ 2) * (z * e) ≤ z * e * cosh (d * z) - d * (sinh (d * z) * e) := by
    have H := mul_le_mul_of_nonneg_left (one_le_cosh (d * z)) (mul_nonneg ht he)
    have h := mul_le_mul_of_nonneg_left (sinh_bounds hg u z hd).2 hd
    unfold e at *
    linarith only [H, h]
  calc
    _ ≤ exp (-(d ^ 2) / 2) * (1 - d ^ 2) * (φ z * (z * e)) :=
      mul_le_mul_of_nonneg_right hm (mul_nonneg (gaussianPDFReal_nonneg _ _ _) he)
    _ = φ z * exp (-(d ^ 2) / 2) * ((1 - d ^ 2) * (z * e)) := by ring
    _ ≤ φ z * exp (-(d ^ 2) / 2) *
        (z * e * cosh (d * z) - d * (sinh (d * z) * e)) :=
      mul_le_mul_of_nonneg_left hs (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (exp_pos _).le)
    _ = _ := by
      rw [(translate_pair z d).1, (translate_pair z d).2, cosh_eq, sinh_eq]
      unfold e
      ring

/-- Average scores at two nearby signals, without changing the decoder. -/
theorem score_pair {g : ℝ → ℝ} (hg : Admissible g) (u : ℝ) {d : ℝ}
    (hd : 0 ≤ d) (hd' : d ≤ 1) :
    (1 - 2 * d ^ 2) * score g u ≤ (score g (u + d) + score g (u - d)) / 2 := by
  let F (a z : ℝ) := φ z * (z * (g (a + z) - g u))
  have hi (a : ℝ) : Integrable (F a) := score_int hg _ _
  rw [score_center hg u (g u), score_center hg (u + d) (g u),
    score_center hg (u - d) (g u)]
  change (1 - 2 * d ^ 2) * (∫ z, F u z) ≤ ((∫ z, F (u + d) z) + (∫ z, F (u - d) z)) / 2
  rw [← integral_sub_right_eq_self (F (u + d)) d, ← integral_add_right_eq_self (F (u - d)) d]
  have hl := (hi (u + d)).comp_sub_right d
  have hr := (hi (u - d)).comp_add_right d
  rw [← integral_add hl hr, ← integral_div, ← integral_const_mul]
  refine integral_mono ((hi u).const_mul _) ((hl.add hr).div_const _) (fun z ↦ ?_)
  change (1 - 2 * d ^ 2) * F u z ≤ (F (u + d) (z - d) + F (u - d) (z + d)) / 2
  unfold F
  rw [show u + d + (z - d) = u + z by ring, show u - d + (z + d) = u + z by ring]
  exact score_pair_point hg.1 u z hd hd'

/-- The expected forward difference under dyadic noise. -/
def response (g : ℝ → ℝ) (h : ℝ) (j : ℕ) (u d : ℝ) : ℝ :=
  ∫ z, density h j z * (g (u + d + z) - g (u - d + z))

theorem density_linear_int {g : ℝ → ℝ} (hg : Admissible g) (h : ℝ) (j : ℕ) (u v : ℝ) :
    Integrable (fun z ↦ density h j z * (g (u + z) - v)) := by
  have hf := ((shift_loss_int hg h j v u).sub (shift_loss_int hg h j (v + 1) u)).add
    (density_integrable h j)
  convert hf.div_const (2 : ℝ) using 1
  ext z
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

theorem response_int {g : ℝ → ℝ} (hg : Admissible g) (h : ℝ) (j : ℕ) (u d : ℝ) :
    Integrable (fun z ↦ density h j z * (g (u + d + z) - g (u - d + z))) := by
  simp only [mul_sub]
  have hl := density_linear_int hg h j (u + d) 0
  have hr := density_linear_int hg h j (u - d) 0
  simp only [sub_zero] at hl hr
  exact hl.sub hr

private lemma response_base_point {g : ℝ → ℝ} (hg : Monotone g) (u z : ℝ)
    {d : ℝ} (hd : 0 ≤ d) :
    2 * d * (1 - d ^ 2 / 2) * (φ z * (z * (g (u + z) - g u))) ≤
      φ (z - d) * (g (u + z) - g u) - φ (z + d) * (g (u + z) - g u) := by
  have he : 0 ≤ z * (g (u + z) - g u) := by
    rcases le_total 0 z with h | h
    · exact mul_nonneg h (sub_nonneg.mpr (hg (le_add_of_nonneg_right h)))
    · exact mul_nonneg_of_nonpos_of_nonpos h (sub_nonpos.mpr (hg (add_le_of_nonpos_right h)))
  have hp := gaussianPDFReal_nonneg 0 1 z
  have hx : 1 - d ^ 2 / 2 ≤ exp (-(d ^ 2) / 2) := by
    linarith only [add_one_le_exp (-(d ^ 2) / 2)]
  have H := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx
    (show 0 ≤ 2 * d by positivity)) (mul_nonneg hp he)
  have hs := mul_le_mul_of_nonneg_left (sinh_bounds hg u z hd).1
    (show 0 ≤ 2 * φ z * exp (-(d ^ 2) / 2) by positivity)
  rw [(translate_pair z d).1, (translate_pair z d).2]
  rw [sinh_eq] at hs
  linarith only [H, hs]

private lemma response_base {g : ℝ → ℝ} (hg : Admissible g) (h u : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    2 * d * (1 - d ^ 2 / 2) * score g u ≤ response g h 0 u d := by
  let F (a z : ℝ) := φ z * (g (a + z) - g u)
  have hi (a : ℝ) : Integrable (F a) := density_linear_int hg h 0 a _
  have he : response g h 0 u d = (∫ z, F (u + d) z) - ∫ z, F (u - d) z := by
    rw [response, ← integral_sub (hi _) (hi _)]
    apply integral_congr_ae
    filter_upwards with z
    simp only [F, density]
    ring
  rw [he, score_center hg u (g u), ← integral_const_mul,
    ← integral_sub_right_eq_self (F (u + d)) d, ← integral_add_right_eq_self (F (u - d)) d]
  have hl := (hi (u + d)).comp_sub_right d
  have hr := (hi (u - d)).comp_add_right d
  rw [← integral_sub hl hr]
  refine integral_mono ((score_int hg u (g u)).const_mul _) (hl.sub hr) (fun z ↦ ?_)
  change 2 * d * (1 - d ^ 2 / 2) * (φ z * (z * (g (u + z) - g u))) ≤
    F (u + d) (z - d) - F (u - d) (z + d)
  unfold F
  rw [show u + d + (z - d) = u + z by ring, show u - d + (z + d) = u + z by ring]
  exact response_base_point hg.1 u z hd

private lemma response_succ {g : ℝ → ℝ} (hg : Admissible g) (h : ℝ) (j : ℕ) (u d : ℝ) :
    response g h (j + 1) u d =
      (response g h j (u + step h j / 4) d + response g h j (u - step h j / 4) d) / 2 := by
  let e := step h j / 4
  let F (a z : ℝ) := density h j z * (g (a + d + z) - g (a - d + z))
  have hi (a : ℝ) : Integrable (F a) := response_int hg h j a d
  change _ = ((∫ z, F (u + e) z) + (∫ z, F (u - e) z)) / 2
  rw [← integral_sub_right_eq_self (F (u + e)) e, ← integral_add_right_eq_self (F (u - e)) e,
    ← integral_add ((hi _).comp_sub_right _) ((hi _).comp_add_right _), ← integral_div, response]
  apply integral_congr_ae
  filter_upwards with z
  simp only [density, F, show u + e + d + (z - e) = u + d + z by ring,
    show u + e - d + (z - e) = u - d + z by ring,
    show u - e + d + (z + e) = u + d + z by ring,
    show u - e - d + (z + e) = u - d + z by ring]
  unfold e
  ring

theorem step_bound {h : ℝ} (hh : 0 < h) (j : ℕ) :
    0 ≤ step h j / 4 ∧ step h j / 4 ≤ h / 4 := by
  have he : step h j ≤ h :=
    mul_le_of_le_one_right hh.le (pow_le_one₀ (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 1))
  exact ⟨by unfold step; positivity, by gcongr⟩

/-- A positive fraction of the Gaussian score survives every dyadic smoothing. -/
theorem score_le_response {g : ℝ → ℝ} (hg : Admissible g)
    {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1) (j : ℕ) (u : ℝ) {d : ℝ}
    (hd : 0 ≤ d) (hd' : d ≤ h / 4) :
    2 * d * (1 - d ^ 2 / 2 - 2 * spread h j) * score g u ≤ response g h j u d := by
  induction j generalizing u with
  | zero => simpa [spread, step] using response_base hg h u hd
  | succ j ih =>
    let e := step h j / 4
    have H := spread_nonneg h j
    have H' := spread_le h j
    have he := step_bound hh j
    have he' : e ≤ 1 := by unfold e; linarith [he.2]
    have hc : 0 ≤ 1 - d ^ 2 / 2 - 2 * spread h j := by
      nlinarith [show d ≤ 1 / 4 by linarith]
    have ht : 1 - d ^ 2 / 2 - 2 * spread h (j + 1) ≤
        (1 - d ^ 2 / 2 - 2 * spread h j) * (1 - 2 * e ^ 2) := by
      rw [spread_succ]
      change 1 - d ^ 2 / 2 - 2 * (spread h j + e ^ 2) ≤ _
      linarith only [mul_nonneg (sq_nonneg d) (sq_nonneg e), mul_nonneg H (sq_nonneg e)]
    have hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht
      (show 0 ≤ 2 * d by positivity)) (score_nonneg hg u)
    have hm := mul_le_mul_of_nonneg_left (score_pair hg u he.1 he')
      (show 0 ≤ 2 * d * (1 - d ^ 2 / 2 - 2 * spread h j) by positivity)
    rw [response_succ hg]
    unfold e at *
    linarith only [hb, hm, ih (u + step h j / 4), ih (u - step h j / 4)]

end

end Frontier.Benchmark.Dyadic
