/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# A fourth-difference correction to the Gaussian noise table

The reciprocal of a standard Gaussian density is a positive mixture of
exponentials. Its centered fourth difference is therefore nonnegative.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real

namespace Frontier.Benchmark.Quartic

noncomputable section

/-- Reciprocal of the standard normal density. -/
def inversePhi (x : ℝ) : ℝ := (gaussianPDFReal 0 1 x)⁻¹

/-- Centered fourth difference on the observation grid. -/
def fourth (e x : ℝ) : ℝ :=
  inversePhi (x - 2 * e) - 4 * inversePhi (x - e) + 6 * inversePhi x -
    4 * inversePhi (x + e) + inversePhi (x + 2 * e)

/-- Corrected weight for each sample of the observation density. -/
def rho (e x : ℝ) : ℝ := (inversePhi x + fourth e x / 48)⁻¹

/-- Exponential integrand representing the reciprocal density. -/
def kernel (x z : ℝ) : ℝ := √(2 * π) * exp (x * z)

/-- Fourth difference of the integrand in the displacement variable. -/
def kernelFourth (e x z : ℝ) : ℝ :=
  kernel (x - 2 * e) z - 4 * kernel (x - e) z + 6 * kernel x z -
    4 * kernel (x + e) z + kernel (x + 2 * e) z

theorem kernel_pos (x z : ℝ) : 0 < kernel x z := by
  unfold kernel
  positivity

theorem kernel_integrable (x : ℝ) : Integrable (kernel x) (gaussianReal 0 1) :=
  (integrable_exp_mul_gaussianReal x).const_mul _

theorem kernel_integral (x : ℝ) :
    ∫ z, kernel x z ∂gaussianReal 0 1 = inversePhi x := by
  unfold kernel
  rw [integral_const_mul]
  change √(2 * π) * mgf (fun y ↦ y) (gaussianReal 0 1) x = _
  rw [mgf_fun_id_gaussianReal]
  simp only [inversePhi, gaussianPDFReal, NNReal.coe_one, zero_mul, one_mul, zero_add,
    sub_zero, mul_one, neg_div, exp_neg, mul_inv_rev, inv_inv]
  ring

private lemma kernel_diff (e x z : ℝ) :
    kernel (x - e) z - 2 * kernel x z + kernel (x + e) z =
      4 * kernel x z * sinh (e * z / 2) ^ 2 := by
  have hc : exp (e * z) + exp (-(e * z)) = 2 + 4 * sinh (e * z / 2) ^ 2 := by
    have hh := Real.cosh_two_mul (e * z / 2)
    rw [show 2 * (e * z / 2) = e * z by ring, Real.cosh_sq, Real.cosh_eq] at hh
    linarith only [hh]
  unfold kernel
  rw [sub_mul, add_mul, sub_eq_add_neg (x * z) (e * z), exp_add, exp_add]
  linear_combination √(2 * π) * exp (x * z) * hc

theorem kernelFourth_eq (e x z : ℝ) :
    kernelFourth e x z = 16 * kernel x z * sinh (e * z / 2) ^ 4 := by
  have hm := kernel_diff e (x - e) z
  have hp := kernel_diff e (x + e) z
  rw [sub_add_cancel, show x - e - e = x - 2 * e by ring] at hm
  rw [add_sub_cancel_right, show x + e + e = x + 2 * e by ring] at hp
  unfold kernelFourth
  linear_combination hm + hp + (4 * sinh (e * z / 2) ^ 2 - 2) * kernel_diff e x z

theorem kernelFourth_integrable (e x : ℝ) :
    Integrable (kernelFourth e x) (gaussianReal 0 1) :=
  ((((kernel_integrable _).sub ((kernel_integrable _).const_mul 4)).add
    ((kernel_integrable _).const_mul 6)).sub ((kernel_integrable _).const_mul 4)).add
      (kernel_integrable _)

theorem kernelFourth_integral (e x : ℝ) :
    ∫ z, kernelFourth e x z ∂gaussianReal 0 1 = fourth e x := by
  have h₁ : Integrable (fun z ↦ kernel (x - 2 * e) z - 4 * kernel (x - e) z)
      (gaussianReal 0 1) :=
    (kernel_integrable _).sub ((kernel_integrable _).const_mul 4)
  have h₂ : Integrable (fun z ↦ kernel (x - 2 * e) z - 4 * kernel (x - e) z +
      6 * kernel x z) (gaussianReal 0 1) :=
    h₁.add ((kernel_integrable _).const_mul 6)
  have h₃ : Integrable (fun z ↦ kernel (x - 2 * e) z - 4 * kernel (x - e) z +
      6 * kernel x z - 4 * kernel (x + e) z) (gaussianReal 0 1) :=
    h₂.sub ((kernel_integrable _).const_mul 4)
  unfold kernelFourth
  rw [integral_add h₃ (kernel_integrable _), integral_sub h₂ ((kernel_integrable _).const_mul 4),
    integral_add h₁ ((kernel_integrable _).const_mul 6),
    integral_sub (kernel_integrable _) ((kernel_integrable _).const_mul 4)]
  simp only [integral_const_mul, kernel_integral, fourth]

theorem fourth_nonneg (e x : ℝ) : 0 ≤ fourth e x := by
  rw [← kernelFourth_integral]
  refine integral_nonneg fun z ↦ ?_
  rw [kernelFourth_eq]
  have := kernel_pos x z
  positivity

theorem rho_pos (e x : ℝ) : 0 < rho e x := by
  have hi : 0 < inversePhi x := inv_pos.mpr (gaussianPDFReal_pos _ _ _ one_ne_zero)
  have hf := fourth_nonneg e x
  unfold rho
  positivity

theorem inversePhi_neg (x : ℝ) : inversePhi (-x) = inversePhi x := by
  simp only [inversePhi, gaussianPDFReal, sub_zero, neg_sq]

theorem rho_neg (e x : ℝ) : rho e (-x) = rho e x := by
  unfold rho fourth
  rw [show -x - 2 * e = -(x + 2 * e) by ring, show -x - e = -(x + e) by ring,
    show -x + e = -(x - e) by ring, show -x + 2 * e = -(x - 2 * e) by ring]
  simp only [inversePhi_neg]
  ring

end

end Frontier.Benchmark.Quartic
