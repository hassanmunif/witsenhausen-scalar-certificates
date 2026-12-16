/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import control_lean.Witsenhausen.Variational
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Shared estimates for dyadic signal rounding

Refining a lattice by a factor of two introduces two opposite shifts.
Their accumulated variance is explicit. The Gaussian envelope records
both the coefficient in the exponent and its constant attenuation.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Witsenhausen Finset Real Filter Topology

namespace Frontier.Benchmark.Dyadic

noncomputable section

/-- Spacing after a given number of dyadic refinements. -/
def step (h : ℝ) (j : ℕ) : ℝ := h * (1 / 2 : ℝ) ^ j

/-- Total variance of the symmetric shifts already introduced. -/
def spread (h : ℝ) (j : ℕ) : ℝ := (h ^ 2 - step h j ^ 2) / 12

theorem step_succ (h : ℝ) (j : ℕ) : step h (j + 1) = step h j / 2 := by
  rw [step, pow_succ, step]
  ring

theorem spread_succ (h : ℝ) (j : ℕ) :
    spread h (j + 1) = spread h j + (step h j / 4) ^ 2 := by
  rw [spread, step_succ, spread]
  ring

theorem spread_nonneg (h : ℝ) (j : ℕ) : 0 ≤ spread h j := by
  induction j with
  | zero => simp [spread, step]
  | succ j ih => rw [spread_succ]; exact add_nonneg ih (sq_nonneg _)

theorem spread_le (h : ℝ) (j : ℕ) : spread h j ≤ h ^ 2 / 12 := by
  unfold spread
  gcongr
  exact sub_le_self _ (sq_nonneg _)

-- The mixture changes the observation noise while keeping the estimation target fixed.
/-- Gaussian density averaged over all dyadic shifts through the current stage. -/
def density (h : ℝ) : ℕ → ℝ → ℝ
  | 0 => gaussianPDFReal 0 1
  | j + 1 => fun z ↦
    (density h j (z - step h j / 4) + density h j (z + step h j / 4)) / 2

theorem density_nonneg (h : ℝ) (j : ℕ) (z : ℝ) : 0 ≤ density h j z := by
  induction j generalizing z with
  | zero => exact gaussianPDFReal_nonneg _ _ _
  | succ j ih => exact div_nonneg (add_nonneg (ih _) (ih _)) (by norm_num)

theorem density_integrable (h : ℝ) (j : ℕ) : Integrable (density h j) := by
  induction j with
  | zero => exact integrable_gaussianPDFReal 0 1
  | succ j ih =>
    exact ((ih.comp_sub_right _).add (ih.comp_add_right _)).div_const _

theorem integral_density (h : ℝ) (j : ℕ) : (∫ z, density h j z) = 1 := by
  induction j with
  | zero => exact integral_gaussianPDFReal_eq_one _ one_ne_zero
  | succ j ih =>
    have hd := density_integrable h j
    simp only [density]
    rw [integral_div, integral_add (hd.comp_sub_right _) (hd.comp_add_right _),
      integral_sub_right_eq_self, integral_add_right_eq_self, ih]
    norm_num

/-- The extra constant factor from comparing the two Gaussian translates. -/
def damping (h t : ℝ) : ℝ := exp (-(1 - h ^ 2 / 12) * t / 2)

private def envelope (h t z : ℝ) : ℝ :=
  (√(2 * π))⁻¹ * exp (-(1 - t) * z ^ 2 / 2 - (1 - h ^ 2 / 12) * t / 2)

private lemma envelope_pair {h t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (ht'' : t ≤ h ^ 2 / 12) (z d : ℝ) :
    (envelope h t (z - d) + envelope h t (z + d)) / 2 ≤ envelope h (t + d ^ 2) z := by
  have he : (envelope h t (z - d) + envelope h t (z + d)) / 2 =
      (√(2 * π))⁻¹ * exp (-(1 - t) * (z ^ 2 + d ^ 2) / 2 -
        (1 - h ^ 2 / 12) * t / 2) *
        cosh ((1 - t) * z * d) := by
    unfold envelope
    rw [cosh_eq, ← mul_div_assoc, mul_add]
    simp only [mul_assoc, ← exp_add]
    ring_nf
  rw [he]
  refine (mul_le_mul_of_nonneg_left (cosh_le_exp_half_sq _) (by positivity)).trans ?_
  rw [mul_assoc, ← exp_add]
  unfold envelope
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  have hp := mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ht')) (sq_nonneg (z * d))
  nlinarith only [hp, mul_nonneg ht (sq_nonneg (z*d)),
    mul_nonneg (sub_nonneg.mpr ht'') (sq_nonneg d)]

private lemma density_bound {h : ℝ} (hh : h ^ 2 / 12 ≤ 1) (j : ℕ) (z : ℝ) :
    density h j z ≤ envelope h (spread h j) z := by
  induction j generalizing z with
  | zero =>
    simp [density, gaussianPDFReal_zero_one_eq, spread, step, envelope]
  | succ j ih =>
    rw [density, spread_succ]
    exact (div_le_div_of_nonneg_right (add_le_add (ih _) (ih _)) (by norm_num)).trans
      (envelope_pair (spread_nonneg h j) ((spread_le h j).trans hh) (spread_le h j) _ _)

private lemma density_scaled {h b : ℝ} (hb' : 1 ≤ b ^ 2 * (1 - h ^ 2 / 12))
    (j : ℕ) (z : ℝ) : density h j (b * z) ≤ damping h (spread h j) * gaussianPDFReal 0 1 z := by
  have hh : h ^ 2 / 12 ≤ 1 := by
    by_contra! h'
    linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg b) (sub_nonpos.mpr h'.le)]
  refine (density_bound hh _ _).trans ?_
  rw [envelope, gaussianPDFReal_zero_one_eq, mul_left_comm (damping _ _), damping, ← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  have hs : 1 ≤ b ^ 2 * (1 - spread h j) :=
    hb'.trans (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl (spread_le h j)) (sq_nonneg b))
  nlinarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg z)]

/-- Monotone decoder of at most linear growth. -/
def Admissible (g : ℝ → ℝ) : Prop :=
  Monotone g ∧ ∃ A B : ℝ, 0 ≤ A ∧ ∀ y, |g y| ≤ A * |y| + B

/-- Translate the input by d and subtract k from the output. -/
def shift (g : ℝ → ℝ) (d k y : ℝ) : ℝ := g (y + d) - k

theorem shift_ok {g : ℝ → ℝ} (hg : Admissible g) (d k : ℝ) :
    Admissible (shift g d k) := by
  obtain ⟨hm, A, B, hA, hg⟩ := hg
  refine ⟨fun x y h ↦ sub_le_sub (hm (add_le_add h (le_refl d))) le_rfl,
    A, B + A * |d| + |k|, hA, fun y ↦ ?_⟩
  unfold shift
  have hu := mul_le_mul_of_nonneg_left (abs_add_le y d) hA
  linarith only [abs_sub (g (y + d)) k, hg (y + d), hu]

theorem shift_loss_int {g : ℝ → ℝ} (hg : Admissible g) (h : ℝ) (j : ℕ)
    (u v : ℝ) : Integrable (fun z ↦ density h j z * (u - g (v + z)) ^ 2) := by
  induction j generalizing v with
  | zero =>
    obtain ⟨hm, A, B, hA, hb⟩ := shift_ok hg (v - u) 0
    have H := integrable_sq_sub_comp_add_of_linear_bound hm.measurable hA hb u
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, integrable_withDensity_iff
      (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at H
    convert H using 1
    ext z
    simp only [density, shift, toReal_gaussianPDF, sub_zero, show u + z + (v - u) = v + z by ring]
    exact mul_comm _ _
  | succ j ih =>
    let d := step h j / 4
    have H := (((ih (v + d)).comp_sub_right d).add
      ((ih (v - d)).comp_add_right d)).div_const (2 : ℝ)
    convert H using 1
    ext z
    rw [density]
    simp only [Pi.add_apply, show v + d + (z - d) = v + z by ring,
      show v - d + (z + d) = v + z by ring]
    unfold d
    ring

/-- Squared loss at a fixed level for a dyadic mixture of the observation noise. -/
def risk (h : ℝ) (j : ℕ) (g : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ z, density h j z * (u - g (u + z)) ^ 2

theorem risk_zero (h : ℝ) (g : ℝ → ℝ) (u : ℝ) :
    risk h 0 g u = gaussianCondRisk g u := by
  rw [risk, gaussianCondRisk, integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [density, smul_eq_mul]

theorem risk_succ {g : ℝ → ℝ} (hg : Admissible g) (h : ℝ) (j : ℕ) (u : ℝ) :
    (risk h j (shift g (step h j / 4) 0) u +
      risk h j (shift g (-(step h j / 4)) 0) u) / 2 = risk h (j + 1) g u := by
  let d := step h j / 4
  let F (a z : ℝ) := density h j z * (u - shift g a 0 (u + z)) ^ 2
  have hF (a : ℝ) : Integrable (F a) := shift_loss_int (shift_ok hg _ _) _ _ _ _
  change ((∫ z, F d z) + (∫ z, F (-d) z)) / 2 = _
  rw [← integral_sub_right_eq_self (F d) d, ← integral_add_right_eq_self (F (-d)) d,
    ← integral_add ((hF d).comp_sub_right d) ((hF (-d)).comp_add_right d), ← integral_div]
  unfold risk
  apply integral_congr_ae
  filter_upwards with z
  simp only [F, shift, sub_zero, show u + (z - d) + d = u + z by ring,
    show u + (z + d) + -d = u + z by ring]
  rw [density]
  unfold d
  ring

theorem shift_recenter (g : ℝ → ℝ) (h : ℝ) (j : ℕ) (u d l : ℝ) :
    risk h j (shift g d ((1 + l) * d)) (u - 2 * d) =
      risk h j (shift g (-d) ((1 - l) * -d)) u := by
  unfold risk
  apply integral_congr_ae
  filter_upwards with z
  unfold shift
  rw [show u - 2 * d + z + d = u + z + -d by ring]
  ring

/-- Location on the grid with origin r after j refinements. -/
def knot (h r : ℝ) (j : ℕ) (k : ℤ) := r + (k : ℝ) * step h j

theorem knot_mono {h : ℝ} (hh : 0 < h) (r : ℝ) (j : ℕ) :
    Monotone (knot h r j) := by
  intro i k hik
  unfold knot
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hik)
    (by unfold step; positivity))

theorem knot_parents (h r : ℝ) (j : ℕ) (k : ℤ) :
    let u := knot h r (j + 1) k
    let d := step h j / 4
    (knot h r j (k / 2) = u ∧ knot h r j ((k + 1) / 2) = u) ∨
    (knot h r j (k / 2) = u - 2 * d ∧ knot h r j ((k + 1) / 2) = u - 2 * -d) := by
  have H : (k = 2 * (k / 2) ∧ k = 2 * ((k + 1) / 2)) ∨
      (k = 2 * (k / 2) + 1 ∧ k = 2 * ((k + 1) / 2) - 1) := by omega
  unfold knot
  rw [step_succ]
  rcases H with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · have hl' := congrArg (Int.cast : ℤ → ℝ) hl
    have hr' := congrArg (Int.cast : ℤ → ℝ) hr
    push_cast at hl' hr'
    left
    constructor
    · linear_combination -(step h j / 2) * hl'
    · linear_combination -(step h j / 2) * hr'
  · have hl' := congrArg (Int.cast : ℤ → ℝ) hl
    have hr' := congrArg (Int.cast : ℤ → ℝ) hr
    push_cast at hl' hr'
    right
    constructor
    · linear_combination -(step h j / 2) * hl'
    · linear_combination -(step h j / 2) * hr'

/-- Change both the input and output units of a decoder by the positive factor b. -/
def scale (g : ℝ → ℝ) (b y : ℝ) : ℝ := b * g (y / b)

theorem scale_ok {g : ℝ → ℝ} (hg : Admissible g) {b : ℝ} (hb : 0 < b) :
    Admissible (scale g b) := by
  obtain ⟨hm, A, B, hA, hg⟩ := hg
  refine ⟨fun _ _ h ↦ mul_le_mul_of_nonneg_left (hm (div_le_div_of_nonneg_right h hb.le)) hb.le,
    A, b * B, hA, fun y ↦ ?_⟩
  rw [scale, abs_mul, abs_of_pos hb]
  refine (mul_le_mul_of_nonneg_left (hg _) hb.le).trans ?_
  rw [abs_div, abs_of_pos hb]
  exact le_of_eq (by field_simp)

/-- Retain the attenuation of the Gaussian mixture in the scaled risk bound. -/
theorem risk_scaled_precise {g : ℝ → ℝ} (hg : Admissible g) {h b : ℝ}
    (hb : 0 < b) (hb' : 1 ≤ b ^ 2 * (1 - h ^ 2 / 12)) (j : ℕ) (u : ℝ) :
    risk h j (scale g b) u ≤
      b ^ 3 * damping h (spread h j) * gaussianCondRisk g (u / b) := by
  let F (z : ℝ) := density h j z * (u - scale g b (u + z)) ^ 2
  have hc := Measure.integral_comp_mul_left F b
  rw [abs_of_pos (inv_pos.mpr hb), smul_eq_mul] at hc
  have hsub : risk h j (scale g b) u = ∫ z, b * F (b * z) := by
    rw [integral_const_mul, hc, ← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul]
    rfl
  rw [hsub, ← risk_zero h g, risk, ← integral_const_mul]
  have hi := shift_loss_int hg h 0 (u / b) (u / b)
  refine integral_mono_of_nonneg ?_ (hi.const_mul _) ?_
  · filter_upwards with z
    exact mul_nonneg hb.le (mul_nonneg (density_nonneg _ _ _) (sq_nonneg _))
  · filter_upwards with z
    change b * F (b * z) ≤ b ^ 3 * damping h (spread h j) *
      (density h 0 z * (u / b - g (u / b + z)) ^ 2)
    have H := density_scaled hb' j z
    have hu : u - scale g b (u + b * z) = b * (u / b - g (u / b + z)) := by
      rw [scale, add_div, mul_div_cancel_left₀ _ hb.ne']
      field_simp
    unfold F
    rw [hu]
    simp only [density]
    calc
      _ = b ^ 3 * (density h j (b * z) * (u / b - g (u / b + z)) ^ 2) := by ring
      _ ≤ b ^ 3 * (damping h (spread h j) * gaussianPDFReal 0 1 z *
          (u / b - g (u / b + z)) ^ 2) := by gcongr
      _ = _ := by ring

/-- Drop the attenuation for the elementary version of the argument. -/
theorem risk_scaled {g : ℝ → ℝ} (hg : Admissible g) {h b : ℝ}
    (hb : 0 < b) (hb' : 1 ≤ b ^ 2 * (1 - h ^ 2 / 12)) (j : ℕ) (u : ℝ) :
    risk h j (scale g b) u ≤ b ^ 3 * gaussianCondRisk g (u / b) := by
  have hh : h ^ 2 / 12 ≤ 1 := by
    by_contra! h'
    linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg b) (sub_nonpos.mpr h'.le)]
  have he : damping h (spread h j) ≤ 1 := by
    apply exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr hh))
        (spread_nonneg h j)) (by norm_num)
  exact (risk_scaled_precise hg hb hb' j u).trans
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) he)
      (gaussianCondRisk_nonneg _ _))

/-- Round down to an integer label on the refined grid. -/
def idx (h r z : ℝ) (j : ℕ) : ℤ := ⌊(z - r) / step h j⌋

theorem tendsto_knot {h : ℝ} (hh : 0 < h) (r z : ℝ) :
    Tendsto (fun j ↦ knot h r j (idx h r z j)) atTop (𝓝 z) := by
  have hp : Tendsto (step h) atTop (𝓝 0) := by
    change Tendsto (fun j : ℕ ↦ h * (1 / 2 : ℝ) ^ j) atTop (𝓝 0)
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul h
  have hlow : Tendsto (fun j ↦ z - step h j) atTop (𝓝 z) := by
    simpa only [sub_zero] using tendsto_const_nhds (x := z) |>.sub hp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds ?_ ?_
  · intro j
    have hs : 0 < step h j := by unfold step; positivity
    have he := (div_lt_iff₀ hs).mp (Int.lt_floor_add_one ((z - r) / step h j))
    unfold knot idx
    linarith
  · intro j
    have hs : 0 < step h j := by unfold step; positivity
    have he := (le_div_iff₀ hs).mp (Int.floor_le ((z - r) / step h j))
    unfold knot idx
    linarith

end

end Frontier.Benchmark.Dyadic
