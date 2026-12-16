/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.BenchmarkRoundKernel
import control_lean.Probability.GaussianHermite

/-!
# Gaussian score of a decoder

The score is the covariance of the standard noise with the decoded output.
It is continuous even at jumps of a monotone decoder. An affine mixture with
the identity expresses it in terms of two ordinary Gaussian risks.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Witsenhausen Real

namespace Frontier.Benchmark.Dyadic

noncomputable section

/-- An affine combination with a fixed, observable decoder. -/
def mix (g : ℝ → ℝ) (a y : ℝ) : ℝ := (1 - a) * g y + a * y

theorem mix_ok {g : ℝ → ℝ} (hg : Admissible g) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    Admissible (mix g a) := by
  obtain ⟨hm, A, B, hA, hg⟩ := hg
  have hn := sub_nonneg.mpr ha'
  refine ⟨fun _ _ h ↦ add_le_add (mul_le_mul_of_nonneg_left (hm h) hn)
    (mul_le_mul_of_nonneg_left h ha), (1 - a) * A + a, (1 - a) * B, by positivity, fun y ↦ ?_⟩
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hn]
  linarith only [mul_le_mul_of_nonneg_left (hg y) hn]

private lemma weighted_integrable {f : ℝ → ℝ} (hm : Measurable f) (hf : HasPolyGrowth f) :
    Integrable (fun z ↦ gaussianPDFReal 0 1 z * f z) := by
  have H := hf.integrable hm 0 1
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, integrable_withDensity_iff
    (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at H
  simpa only [toReal_gaussianPDF, mul_comm] using H

theorem power_int (n : ℕ) :
    Integrable (fun z ↦ gaussianPDFReal 0 1 z * z ^ n) :=
  weighted_integrable (by fun_prop) (HasPolyGrowth.pow n)

private lemma power_next (n : ℕ) :
    (∫ z, gaussianPDFReal 0 1 z * z ^ (n + 2)) =
      (n + 1 : ℝ) * (∫ z, gaussianPDFReal 0 1 z * z ^ n) := by
  have hd (x : ℝ) :
      HasDerivAt (fun z : ℝ ↦ z ^ (n + 1)) ((n + 1 : ℝ) * x ^ n) x := by
    simpa using (hasDerivAt_pow (n + 1) x)
  have he := integral_mul_gaussianReal_eq_integral_deriv hd (HasPolyGrowth.pow _)
    (((HasPolyGrowth.pow n).const_mul _).integrable (by fun_prop) 0 1)
    ((HasPolyGrowth.id.mul (HasPolyGrowth.pow _)).integrable (by fun_prop) 0 1)
  rw [integral_const_mul, integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero] at he
  simp only [smul_eq_mul] at he
  rw [← he]
  exact integral_congr_ae (ae_of_all _ fun z ↦ by ring)

theorem power_two : (∫ z, gaussianPDFReal 0 1 z * z ^ 2) = 1 := by
  simpa [integral_gaussianPDFReal_eq_one _ one_ne_zero] using power_next 0

theorem power_four : (∫ z, gaussianPDFReal 0 1 z * z ^ 4) = 3 := by
  have hp := power_next 2
  norm_num [power_two] at hp
  exact hp

theorem power_six : (∫ z, gaussianPDFReal 0 1 z * z ^ 6) = 15 := by
  have hp := power_next 4
  norm_num [power_four] at hp
  exact hp

/-- Covariance of the decoded output with standard normal noise. -/
def score (g : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ z, gaussianPDFReal 0 1 z * (z * (g (u + z) - u))

theorem score_int {g : ℝ → ℝ} (hg : Admissible g) (u v : ℝ) :
    Integrable (fun z ↦ gaussianPDFReal 0 1 z * (z * (g (u + z) - v))) := by
  obtain ⟨hm, A, B, _, hg⟩ := hg
  have hp : HasPolyGrowth g := HasPolyGrowth.of_abs_le_linear (A := B) (B := A)
    (fun z ↦ by rw [add_comm]; exact hg z)
  have hu : HasPolyGrowth (fun z ↦ g (u + z)) := by
    simpa only [add_comm] using hp.comp_add_const u
  exact weighted_integrable (by have := hm.measurable; fun_prop)
    (HasPolyGrowth.id.mul (hu.sub (HasPolyGrowth.const v)))

/-- Subtracting a constant in the integrand leaves the covariance unchanged. -/
theorem score_center {g : ℝ → ℝ} (hg : Admissible g) (u v : ℝ) :
    score g u = ∫ z, gaussianPDFReal 0 1 z * (z * (g (u + z) - v)) := by
  have h0 : (∫ z, gaussianPDFReal 0 1 z * z) = 0 := by
    have H := integral_id_gaussianReal (μ := 0) (v := 1)
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero] at H
    simpa only [smul_eq_mul] using H
  have hi := weighted_integrable (by fun_prop) HasPolyGrowth.id
  have he : (∫ z, gaussianPDFReal 0 1 z * (z * (g (u + z) - u))) =
      ∫ z, gaussianPDFReal 0 1 z * (z * (g (u + z) - v)) +
        (v - u) * (gaussianPDFReal 0 1 z * z) :=
    integral_congr_ae (ae_of_all _ fun z ↦ by ring)
  rw [score, he, integral_add (score_int hg u v) (hi.const_mul _), integral_const_mul, h0]
  ring

theorem score_nonneg {g : ℝ → ℝ} (hg : Admissible g) (u : ℝ) :
    0 ≤ score g u := by
  rw [score_center hg u (g u)]
  apply integral_nonneg
  intro z
  refine mul_nonneg (gaussianPDFReal_nonneg _ _ _) ?_
  rcases le_total 0 z with h | h
  · exact mul_nonneg h (sub_nonneg.mpr (hg.1 (le_add_of_nonneg_right h)))
  · exact mul_nonneg_of_nonpos_of_nonpos h (sub_nonpos.mpr (hg.1 (add_le_of_nonpos_right h)))

theorem score_shift {g : ℝ → ℝ} (hg : Admissible g) (u d k : ℝ) :
    score (shift g d k) u = score g (u + d) := by
  rw [score_center (shift_ok hg _ _) _ (u + d - k), score]
  apply integral_congr_ae
  filter_upwards with z
  rw [shift, add_right_comm u z d]
  ring

theorem mix_risk {g : ℝ → ℝ} (hg : Admissible g) (a u : ℝ) :
    gaussianCondRisk (mix g a) u = (1 - a) ^ 2 * gaussianCondRisk g u +
      2 * a * (1 - a) * score g u + a ^ 2 := by
  have hi : Integrable (fun z ↦ gaussianPDFReal 0 1 z * (u - g (u + z)) ^ 2) :=
    shift_loss_int hg 0 0 u u
  let A (z : ℝ) := (1 - a) ^ 2 * (gaussianPDFReal 0 1 z * (u - g (u + z)) ^ 2)
  let B (z : ℝ) := 2 * a * (1 - a) * (gaussianPDFReal 0 1 z * (z * (g (u + z) - u)))
  have ha : Integrable A := hi.const_mul _
  have hb : Integrable B := (score_int hg u u).const_mul _
  rw [← risk_zero 0, ← risk_zero 0 g, risk, risk, score]
  simp only [density]
  calc
    _ = ∫ z, A z + B z + a ^ 2 * (gaussianPDFReal 0 1 z * z ^ 2) := by
      exact integral_congr_ae (ae_of_all _ fun z ↦ by unfold A B mix; ring)
    _ = _ := by
      have hab : Integrable (fun z ↦ A z + B z) := ha.add hb
      rw [integral_add hab ((power_int 2).const_mul _), integral_add ha hb]
      unfold A B
      rw [integral_const_mul, integral_const_mul, integral_const_mul, power_two, mul_one]

theorem continuous_risk {g : ℝ → ℝ} (hg : Admissible g) :
    Continuous (gaussianCondRisk g) := by
  obtain ⟨hm, A, B, hA, hg⟩ := hg
  exact ((analyticOnNhd_gaussianCondRisk_of_linear_bound hm.measurable hA hg).contDiff
    (n := ⊤)).continuous

/-- Continuity follows by polarizing the Gaussian risk at a half mixture. -/
theorem continuous_score {g : ℝ → ℝ} (hg : Admissible g) :
    Continuous (score g) := by
  have hn := continuous_risk hg
  have hm := continuous_risk (mix_ok hg (a := 1 / 2) (by norm_num) (by norm_num))
  have he : score g = fun u ↦
      2 * gaussianCondRisk (mix g (1 / 2)) u - gaussianCondRisk g u / 2 - 1 / 2 := by
    ext u
    rw [mix_risk hg]
    ring
  rw [he]
  fun_prop

end

end Frontier.Benchmark.Dyadic
