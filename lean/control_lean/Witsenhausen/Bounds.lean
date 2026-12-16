/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import control_lean.Witsenhausen.Model

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import control_lean.Witsenhausen.Counterexample

/-!
# Witsenhausen's Counterexample: Universal Information-Theoretic Lower Bounds

This file proves universal lower bounds on the optimal Witsenhausen cost `J*(k, σ)` valid across
all measurable nonlinear policies `(f, g)`.

## Strategy

1. **Gaussian Rate-Distortion / Data-Processing Inequality via Gibbs's Inequality:**
   For any `σ > 0` and any square-integrable measurable policies `(f, g)`, comparing the joint
   density `p_{X₀, Y}(x, y) = φ_{0, σ²}(x) φ_{0, 1}(y - f(x))` with the auxiliary Gaussian density
   `q(x, y) = φ_{m₁, 1 + Var(f(X₀))}(y) φ_{0, D}(x - g(y))` via `log(q / p) ≤ q / p - 1` yields
   the exact information-theoretic end-to-end MSE lower bound:
   `σ² / (1 + Var(f(X₀))) ≤ E[(X₀ - g(f(X₀) + V))²]`,
   and hence `σ² / (1 + E[f(X₀)²]) ≤ E[(X₀ - g(f(X₀) + V))²]`.
2. **Grover–Sahai Information-Theoretic Lower Bound (1D):**
   Combining the end-to-end bound with the `L²` triangle inequalities
   `√E[f(X₀)²] ≤ σ + √P` and `√D₀ ≤ √P + √D₂` (where `P = E[(f(X₀) - X₀)²]`) yields the
   one-dimensional specialization of Grover & Sahai's (2010) power/rate-distortion bound
   (distinct from Witsenhausen's 1968 Theorem 3 two-point bound `E[V_k(X₀)]`):
   `J*(k, σ) ≥ ⨅ P ≥ 0, (k² P + (max 0 (σ / √(1 + (σ + √P)²) - √P))²)`.
3. **Closed-Form Positive Lower Bound & Benchmark Bracket:**
   - For every threshold `t ≥ 0`:
     `min (k² t²) ((max 0 (σ / √(1 + (σ + t)²) - t))²) ≤ J*(k, σ)`.
   - Parameter-free positive floor:
     `min (k ^ 2) 1 * (σ ^ 2 / (4 * (1 + 4 * σ ^ 2))) ≤ J*(k, σ)` for all `k : ℝ` and `σ > 0`,
     hence `0 < optimalCost k σ` whenever `k ≠ 0` and `σ > 0`.
   - Concrete certified bracket at the classic benchmark `(k, σ) = (1/5, 5)`:
     `49 / 2500 ≤ optimalCost (1/5) 5 < 9 / 16 ≤ optimalAffineCost (1/5) 5`.

## Main Results

- `Witsenhausen.endToEnd_mse_ge_div_one_add_variance`:
  `σ² / (1 + Var(f(X₀))) ≤ E[(X₀ - g(f(X₀) + V))²]`.
- `Witsenhausen.groverSahaiLowerBound_le_optimalCost`:
  Grover–Sahai 1D universal lower bound on `optimalCost k σ`.
- `Witsenhausen.threshold_le_groverSahaiLowerBound`, `Witsenhausen.threshold_le_optimalCost`,
  `Witsenhausen.closedForm_le_optimalCost`: explicit closed-form lower bounds.
- `Witsenhausen.optimalCost_pos`: strict positivity `0 < optimalCost k σ` for `k ≠ 0, σ > 0`.
- `Witsenhausen.witsenhausen_benchmark_lowerBound`: `49 / 2500 ≤ optimalCost (1 / 5) 5`.
- `Witsenhausen.witsenhausen_benchmark_bracket`:
  `49 / 2500 ≤ optimalCost (1 / 5) 5 < 9 / 16 ≤ optimalAffineCost (1 / 5) 5`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real

namespace Witsenhausen

/-! ### L² Triangle Inequality Helper -/

/-- Elementary `L²` Cauchy–Schwarz / triangle inequality on a probability space:
`√(∫ (u + v)²) ≤ √(∫ u²) + √(∫ v²)`. -/
private lemma sqrt_integral_add_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u v : Ω → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    √(∫ ω, (u ω + v ω) ^ 2 ∂μ) ≤ √(∫ ω, (u ω) ^ 2 ∂μ) + √(∫ ω, (v ω) ^ 2 ∂μ) := by
  have hu2 : 0 ≤ ∫ ω, (u ω) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hv2 : 0 ≤ ∫ ω, (v ω) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hcs : ∫ ω, u ω * v ω ∂μ ≤ √(∫ ω, (u ω) ^ 2 ∂μ) * √(∫ ω, (v ω) ^ 2 ∂μ) := by
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * (∫ ω, (u ω) ^ 2 ∂μ) +
        2 * t * (∫ ω, u ω * v ω ∂μ) + ∫ ω, (v ω) ^ 2 ∂μ := by
      intro t
      have h1 : Integrable (fun ω ↦ t ^ 2 * (u ω) ^ 2) μ := hu.integrable_sq.const_mul _
      have h2 : Integrable (fun ω ↦ (2 * t) * (u ω * v ω)) μ :=
        (memLp_one_iff_integrable.mp (hu.mul hv)).const_mul _
      have h3 : Integrable (fun ω ↦ (v ω) ^ 2) μ := hv.integrable_sq
      have h12 : Integrable (fun ω ↦ t ^ 2 * (u ω) ^ 2 + (2 * t) * (u ω * v ω)) μ := h1.add h2
      have heq : (fun ω ↦ (t * u ω + v ω) ^ 2) =
          fun ω ↦ t ^ 2 * (u ω) ^ 2 + (2 * t) * (u ω * v ω) + (v ω) ^ 2 := by
        ext ω; ring
      have hnn : 0 ≤ ∫ ω, (t * u ω + v ω) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
      rw [heq, integral_add h12 h3, integral_add h1 h2, integral_const_mul, integral_const_mul]
        at hnn
      linarith
    by_cases hU : ∫ ω, (u ω) ^ 2 ∂μ = 0
    · have h0 : ∫ ω, u ω * v ω ∂μ = 0 := by
        by_contra hne
        have hspec := hquad (-(∫ ω, (v ω) ^ 2 ∂μ + 1) / (2 * ∫ ω, u ω * v ω ∂μ))
        rw [hU, mul_zero, zero_add] at hspec
        have hmul : 2 * (-(∫ ω, (v ω) ^ 2 ∂μ + 1) / (2 * ∫ ω, u ω * v ω ∂μ)) *
            ∫ ω, u ω * v ω ∂μ = -(∫ ω, (v ω) ^ 2 ∂μ + 1) := by
          field_simp
        linarith
      rw [h0, hU, Real.sqrt_zero, zero_mul]
    · have hUpos : 0 < ∫ ω, (u ω) ^ 2 ∂μ := lt_of_le_of_ne hu2 (Ne.symm hU)
      have hspec := hquad (-(∫ ω, u ω * v ω ∂μ) / ∫ ω, (u ω) ^ 2 ∂μ)
      have hdisc : (∫ ω, u ω * v ω ∂μ) ^ 2 ≤ (∫ ω, (u ω) ^ 2 ∂μ) * (∫ ω, (v ω) ^ 2 ∂μ) := by
        have halg :
            (-(∫ ω, u ω * v ω ∂μ) / ∫ ω, (u ω) ^ 2 ∂μ) ^ 2 * (∫ ω, (u ω) ^ 2 ∂μ) +
              2 * (-(∫ ω, u ω * v ω ∂μ) / ∫ ω, (u ω) ^ 2 ∂μ) * (∫ ω, u ω * v ω ∂μ) +
              ∫ ω, (v ω) ^ 2 ∂μ =
            ((∫ ω, (u ω) ^ 2 ∂μ) * (∫ ω, (v ω) ^ 2 ∂μ) - (∫ ω, u ω * v ω ∂μ) ^ 2) /
              ∫ ω, (u ω) ^ 2 ∂μ := by
          field_simp
          ring
        rw [halg, div_nonneg_iff] at hspec
        rcases hspec with ⟨hnum, _⟩ | ⟨_, hden⟩
        · linarith
        · linarith
      have hsq : (∫ ω, u ω * v ω ∂μ) ^ 2 ≤
          (√(∫ ω, (u ω) ^ 2 ∂μ) * √(∫ ω, (v ω) ^ 2 ∂μ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hu2, Real.sq_sqrt hv2]
        exact hdisc
      have hnonneg : 0 ≤ √(∫ ω, (u ω) ^ 2 ∂μ) * √(∫ ω, (v ω) ^ 2 ∂μ) := by positivity
      nlinarith [sq_abs (∫ ω, u ω * v ω ∂μ), le_abs_self (∫ ω, u ω * v ω ∂μ)]
  have hexpand : ∫ ω, (u ω + v ω) ^ 2 ∂μ =
      (∫ ω, (u ω) ^ 2 ∂μ) + 2 * (∫ ω, u ω * v ω ∂μ) + ∫ ω, (v ω) ^ 2 ∂μ := by
    have h1 : Integrable (fun ω ↦ (u ω) ^ 2) μ := hu.integrable_sq
    have h2 : Integrable (fun ω ↦ 2 * (u ω * v ω)) μ :=
      (memLp_one_iff_integrable.mp (hu.mul hv)).const_mul 2
    have h3 : Integrable (fun ω ↦ (v ω) ^ 2) μ := hv.integrable_sq
    have h12 : Integrable (fun ω ↦ (u ω) ^ 2 + 2 * (u ω * v ω)) μ := h1.add h2
    have heq : (fun ω ↦ (u ω + v ω) ^ 2) = fun ω ↦ (u ω) ^ 2 + 2 * (u ω * v ω) + (v ω) ^ 2 := by
      ext ω; ring
    rw [heq, integral_add h12 h3, integral_add h1 h2, integral_const_mul]
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [hexpand, add_sq, Real.sq_sqrt hu2, Real.sq_sqrt hv2]
  linarith

/-! ### Gaussian Channel Rate-Distortion / Data-Processing Lower Bound -/

/-- Auxiliary Gibbs inequality step: for any `σ > 0`, `D > 0`, measurable `f ∈ L²(N(0, σ²))`,
and measurable `g` with `g(f(X₀) + V) ∈ L²`:
`log (σ² / (D * (1 + Var(f(X₀))))) + 1 - E[(X₀ - g(f(X₀) + V))²] / D ≤ 0`. -/
private lemma gibbs_rateDistortion_ineq {σ D : ℝ} (hσ : 0 < σ) (hD : 0 < D)
    {f g : ℝ → ℝ} (hfm : Measurable f) (hgm : Measurable g)
    (hf : MemLp f 2 (stateMeasure σ))
    (hg : MemLp (fun p ↦ g (observation f p)) 2 (jointMeasure σ)) :
    Real.log (σ ^ 2 / (D * (1 + Var[f; stateMeasure σ]))) + 1 -
      (∫ p, (p.1 - g (observation f p)) ^ 2 ∂(jointMeasure σ)) / D ≤ 0 := by
  set P := jointMeasure σ
  set m₁ := ∫ x, f x ∂(stateMeasure σ)
  set v₁ := Var[f; stateMeasure σ]
  have hv₁ : 0 ≤ v₁ := variance_nonneg f (stateMeasure σ)
  set vY_real := 1 + v₁
  have hvY_pos : 0 < vY_real := by linarith
  set vX : ℝ≥0 := .mk (σ ^ 2) (sq_nonneg σ)
  set vY : ℝ≥0 := .mk vY_real hvY_pos.le
  set vD : ℝ≥0 := .mk D hD.le
  have hvX_ne : vX ≠ 0 := by
    intro h; have : σ ^ 2 = 0 := congr_arg NNReal.toReal h; linarith [sq_pos_of_pos hσ]
  have hvY_ne : vY ≠ 0 := by
    intro h; have : vY_real = 0 := congr_arg NNReal.toReal h; linarith
  have hvD_ne : vD ≠ 0 := by
    intro h; have : D = 0 := congr_arg NNReal.toReal h; linarith
  -- Auxiliary density ratio R(x, v) = q(x, f(x) + v) / p(x, f(x) + v)
  set R : ℝ × ℝ → ℝ := fun p ↦
    (gaussianPDFReal m₁ vY (f p.1 + p.2) * gaussianPDFReal 0 vD (p.1 - g (f p.1 + p.2))) /
      (gaussianPDFReal 0 vX p.1 * gaussianPDFReal 0 1 p.2)
  have hR_pos : ∀ p : ℝ × ℝ, 0 < R p := fun p ↦
    div_pos
      (mul_pos (gaussianPDFReal_pos m₁ vY _ hvY_ne) (gaussianPDFReal_pos 0 vD _ hvD_ne))
      (mul_pos (gaussianPDFReal_pos 0 vX _ hvX_ne) (gaussianPDFReal_pos 0 1 _ one_ne_zero))
  have hR_meas : Measurable R := by
    unfold R
    refine Measurable.div ?_ ?_
    · exact ((measurable_gaussianPDFReal m₁ vY).comp
          ((hfm.comp measurable_fst).add measurable_snd)).mul
        ((measurable_gaussianPDFReal 0 vD).comp
          (measurable_fst.sub (hgm.comp ((hfm.comp measurable_fst).add measurable_snd))))
    · exact ((measurable_gaussianPDFReal 0 vX).comp measurable_fst).mul
        ((measurable_gaussianPDFReal 0 1).comp measurable_snd)
  -- Step 1: ∫⁻ R dP = 1 (hence R is integrable on P with ∫ R dP = 1)
  have hlintegral_R : ∫⁻ p, ENNReal.ofReal (R p) ∂P = 1 := by
    rw [show P = (stateMeasure σ).prod noiseMeasure from rfl,
      lintegral_prod _ hR_meas.ennreal_ofReal.aemeasurable]
    have hinner : ∀ x : ℝ,
        ∫⁻ v, ENNReal.ofReal (R (x, v)) ∂noiseMeasure =
          (gaussianPDF 0 vX x)⁻¹ *
            ∫⁻ y, gaussianPDF m₁ vY y * gaussianPDF 0 vD (x - g y) := by
      intro x
      rw [noiseMeasure, gaussianReal_of_var_ne_zero 0 one_ne_zero,
        lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1)
          (by fun_prop)]
      have hsimp : ∀ v : ℝ,
          (gaussianPDF 0 1 * fun v ↦ ENNReal.ofReal (R (x, v))) v =
            (gaussianPDF 0 vX x)⁻¹ *
              (gaussianPDF m₁ vY (f x + v) * gaussianPDF 0 vD (x - g (f x + v))) := by
        intro v
        simp only [Pi.mul_apply, R, gaussianPDF]
        have hp1 := gaussianPDFReal_pos 0 vX x hvX_ne
        have hp2 := gaussianPDFReal_pos 0 1 v one_ne_zero
        have hq1 := gaussianPDFReal_pos m₁ vY (f x + v) hvY_ne
        have hq2 := gaussianPDFReal_pos 0 vD (x - g (f x + v)) hvD_ne
        rw [← ENNReal.ofReal_mul hp2.le, ← ENNReal.ofReal_inv_of_pos hp1,
          ← ENNReal.ofReal_mul hq1.le, ← ENNReal.ofReal_mul (inv_nonneg.mpr hp1.le)]
        congr 1
        field_simp
      simp_rw [hsimp]
      rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (gaussianPDF_pos 0 hvX_ne x).ne')]
      congr 1
      have hshift := lintegral_add_left_eq_self (μ := volume)
        (fun y ↦ gaussianPDF m₁ vY y * gaussianPDF 0 vD (x - g y)) (f x)
      exact hshift
    simp_rw [hinner]
    rw [stateMeasure, gaussianReal_of_var_ne_zero 0 hvX_ne,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 vX)
        (by
          refine Measurable.mul (Measurable.inv (measurable_gaussianPDF 0 vX)) ?_
          have hm : Measurable (fun p : ℝ × ℝ ↦
              gaussianPDF m₁ vY p.2 * gaussianPDF 0 vD (p.1 - g p.2)) :=
            ((measurable_gaussianPDF m₁ vY).comp measurable_snd).mul
              ((measurable_gaussianPDF 0 vD).comp (measurable_fst.sub (hgm.comp measurable_snd)))
          exact hm.lintegral_prod_right')]
    have hcancel : ∀ x : ℝ,
        (gaussianPDF 0 vX * fun x ↦ (gaussianPDF 0 vX x)⁻¹ *
          ∫⁻ y, gaussianPDF m₁ vY y * gaussianPDF 0 vD (x - g y)) x =
          ∫⁻ y, gaussianPDF m₁ vY y * gaussianPDF 0 vD (x - g y) := by
      intro x
      simp only [Pi.mul_apply]
      rw [← mul_assoc, ENNReal.mul_inv_cancel (gaussianPDF_pos 0 hvX_ne x).ne' gaussianPDF_ne_top,
        one_mul]
    simp_rw [hcancel]
    have hswap_meas : Measurable (fun p : ℝ × ℝ ↦
        gaussianPDF m₁ vY p.2 * gaussianPDF 0 vD (p.1 - g p.2)) :=
      ((measurable_gaussianPDF m₁ vY).comp measurable_snd).mul
        ((measurable_gaussianPDF 0 vD).comp (measurable_fst.sub (hgm.comp measurable_snd)))
    rw [lintegral_lintegral_swap hswap_meas.aemeasurable]
    have hinner_y : ∀ y : ℝ,
        ∫⁻ x, gaussianPDF m₁ vY y * gaussianPDF 0 vD (x - g y) = gaussianPDF m₁ vY y := by
      intro y
      rw [lintegral_const_mul' _ _ gaussianPDF_ne_top]
      have hshift : ∫⁻ x, gaussianPDF 0 vD (x - g y) = ∫⁻ x, gaussianPDF 0 vD x :=
        lintegral_sub_right_eq_self (μ := volume) (gaussianPDF 0 vD) (g y)
      rw [hshift, lintegral_gaussianPDF_eq_one 0 hvD_ne, mul_one]
    simp_rw [hinner_y]
    exact lintegral_gaussianPDF_eq_one m₁ hvY_ne
  have hR_int : Integrable R P := by
    refine ⟨hR_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have heq : (fun p ↦ ‖R p‖ₑ) = fun p ↦ ENNReal.ofReal (R p) := by
      ext p; rw [Real.eNorm_eq_ofReal (hR_pos p).le]
    rw [heq, hlintegral_R]
    exact ENNReal.one_lt_top
  have hR_integral : ∫ p, R p ∂P = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun p ↦ (hR_pos p).le)
      hR_meas.aestronglyMeasurable, hlintegral_R, ENNReal.toReal_one]
  -- Step 2: Explicit quadratic formula for log(R p)
  have hlogR_eq : ∀ p : ℝ × ℝ,
      Real.log (R p) =
        (1 / 2) * Real.log (σ ^ 2 / (D * vY_real)) +
          p.1 ^ 2 / (2 * σ ^ 2) + p.2 ^ 2 / 2 -
          (f p.1 + p.2 - m₁) ^ 2 / (2 * vY_real) -
          (p.1 - g (f p.1 + p.2)) ^ 2 / (2 * D) := by
    intro p
    have hpi : 0 < π := Real.pi_pos
    have h1 : 0 < √(2 * π * vY_real) := by positivity
    have h2 : 0 < √(2 * π * D) := by positivity
    have h3 : 0 < √(2 * π * σ ^ 2) := by positivity
    have h4 : 0 < √(2 * π) := by positivity
    have hR_simp : R p =
        (√(σ ^ 2 / (D * vY_real))) *
          rexp (p.1 ^ 2 / (2 * σ ^ 2) + p.2 ^ 2 / 2 -
            (f p.1 + p.2 - m₁) ^ 2 / (2 * vY_real) -
            (p.1 - g (f p.1 + p.2)) ^ 2 / (2 * D)) := by
      simp only [R, gaussianPDFReal, vX, vY, vD, NNReal.coe_mk, NNReal.coe_one, mul_one, sub_zero]
      have hsqrt_eq :
          ((√(2 * π * vY_real))⁻¹ * (√(2 * π * D))⁻¹) /
            ((√(2 * π * σ ^ 2))⁻¹ * (√(2 * π))⁻¹) =
          √(σ ^ 2 / (D * vY_real)) := by
        rw [Real.sqrt_div (sq_nonneg σ), Real.sqrt_mul hD.le,
          Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π) vY_real,
          Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π) D,
          Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π) (σ ^ 2)]
        have hsD : √D ≠ 0 := by positivity
        have hsvY : √vY_real ≠ 0 := by positivity
        have hsσ : √(σ ^ 2) ≠ 0 := by positivity
        have hspi : √(2 * π) ≠ 0 := by positivity
        field_simp
      rw [← hsqrt_eq]
      have hexp_eq :
          (rexp (-(f p.1 + p.2 - m₁) ^ 2 / (2 * vY_real)) *
            rexp (-(p.1 - g (f p.1 + p.2)) ^ 2 / (2 * D))) /
            (rexp (-p.1 ^ 2 / (2 * σ ^ 2)) * rexp (-p.2 ^ 2 / 2)) =
          rexp (p.1 ^ 2 / (2 * σ ^ 2) + p.2 ^ 2 / 2 -
            (f p.1 + p.2 - m₁) ^ 2 / (2 * vY_real) -
            (p.1 - g (f p.1 + p.2)) ^ 2 / (2 * D)) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]
        congr 1
        ring
      rw [← hexp_eq]
      ring
    rw [hR_simp, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_sqrt (by positivity),
      Real.log_exp]
    ring
  -- Step 3: Integrability and exact expectation of log(R p) under P
  have hX2 : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 P := memLp_fst_jointMeasure σ 2
  have hV2 : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 P := memLp_snd_jointMeasure σ 2
  have hfP : MemLp (fun p : ℝ × ℝ ↦ f p.1) 2 P := hf.comp_fst noiseMeasure
  have hfmV : MemLp (fun p : ℝ × ℝ ↦ f p.1 + p.2 - m₁) 2 P :=
    (hfP.add hV2).sub (memLp_const m₁)
  have hXg : MemLp (fun p : ℝ × ℝ ↦ p.1 - g (f p.1 + p.2)) 2 P := hX2.sub hg
  have hc0 : Integrable (fun _ : ℝ × ℝ ↦ (1 / 2) * Real.log (σ ^ 2 / (D * vY_real))) P :=
    integrable_const _
  have hc1 : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2 / (2 * σ ^ 2)) P :=
    hX2.integrable_sq.div_const _
  have hc2 : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2 / 2) P :=
    hV2.integrable_sq.div_const _
  have hc3 : Integrable (fun p : ℝ × ℝ ↦ (f p.1 + p.2 - m₁) ^ 2 / (2 * vY_real)) P :=
    hfmV.integrable_sq.div_const _
  have hc4 : Integrable (fun p : ℝ × ℝ ↦ (p.1 - g (f p.1 + p.2)) ^ 2 / (2 * D)) P :=
    hXg.integrable_sq.div_const _
  have hc01 : Integrable (fun p : ℝ × ℝ ↦
      (1 / 2) * Real.log (σ ^ 2 / (D * vY_real)) + p.1 ^ 2 / (2 * σ ^ 2)) P := hc0.add hc1
  have hc012 : Integrable (fun p : ℝ × ℝ ↦
      (1 / 2) * Real.log (σ ^ 2 / (D * vY_real)) + p.1 ^ 2 / (2 * σ ^ 2) + p.2 ^ 2 / 2) P :=
    hc01.add hc2
  have hc0123 : Integrable (fun p : ℝ × ℝ ↦
      (1 / 2) * Real.log (σ ^ 2 / (D * vY_real)) + p.1 ^ 2 / (2 * σ ^ 2) + p.2 ^ 2 / 2 -
        (f p.1 + p.2 - m₁) ^ 2 / (2 * vY_real)) P := hc012.sub hc3
  have hc01234 : Integrable (fun p : ℝ × ℝ ↦
      (1 / 2) * Real.log (σ ^ 2 / (D * vY_real)) + p.1 ^ 2 / (2 * σ ^ 2) + p.2 ^ 2 / 2 -
        (f p.1 + p.2 - m₁) ^ 2 / (2 * vY_real) -
        (p.1 - g (f p.1 + p.2)) ^ 2 / (2 * D)) P := hc0123.sub hc4
  have hlogR_int : Integrable (fun p ↦ Real.log (R p)) P := by
    simpa only [hlogR_eq] using hc01234
  -- Apply Gibbs's inequality: ∫ log(R) ≤ ∫ (R - 1) = 0
  have hgibbs : ∫ p, Real.log (R p) ∂P ≤ 0 := by
    have hle : ∫ p, Real.log (R p) ∂P ≤ ∫ p, (R p - 1) ∂P :=
      integral_mono hlogR_int (hR_int.sub (integrable_const 1)) fun p ↦
        Real.log_le_sub_one_of_pos (hR_pos p)
    rw [integral_sub hR_int (integrable_const 1), hR_integral, integral_const, probReal_univ,
      one_smul, sub_self] at hle
    exact hle
  -- Compute each quadratic expectation on the LHS
  have hEX2 : ∫ p : ℝ × ℝ, p.1 ^ 2 ∂P = σ ^ 2 := by
    rw [show P = (stateMeasure σ).prod noiseMeasure from rfl, integral_prod _ hX2.integrable_sq]
    simp [integral_sq_stateMeasure]
  have hEV2 : ∫ p : ℝ × ℝ, p.2 ^ 2 ∂P = 1 := by
    rw [show P = (stateMeasure σ).prod noiseMeasure from rfl, integral_prod _ hV2.integrable_sq]
    simp [integral_sq_noiseMeasure]
  have hEY2 : ∫ p : ℝ × ℝ, (f p.1 + p.2 - m₁) ^ 2 ∂P = vY_real := by
    have hfPm : MemLp (fun p : ℝ × ℝ ↦ f p.1 - m₁) 2 P := hfP.sub (memLp_const m₁)
    have h1 : Integrable (fun p : ℝ × ℝ ↦ (f p.1 - m₁) ^ 2) P := hfPm.integrable_sq
    have h2 : Integrable (fun p : ℝ × ℝ ↦ 2 * ((f p.1 - m₁) * p.2)) P :=
      (memLp_one_iff_integrable.mp (hfPm.mul hV2)).const_mul 2
    have h3 : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2) P := hV2.integrable_sq
    have h12 : Integrable (fun p : ℝ × ℝ ↦ (f p.1 - m₁) ^ 2 + 2 * ((f p.1 - m₁) * p.2)) P :=
      h1.add h2
    have hexp : (fun p : ℝ × ℝ ↦ (f p.1 + p.2 - m₁) ^ 2) =
        fun p ↦ (f p.1 - m₁) ^ 2 + 2 * ((f p.1 - m₁) * p.2) + p.2 ^ 2 := by
      ext p; ring
    have hEf : ∫ p : ℝ × ℝ, (f p.1 - m₁) ^ 2 ∂P = v₁ := by
      rw [show P = (stateMeasure σ).prod noiseMeasure from rfl, integral_prod _ h1]
      simp only [integral_const, probReal_univ, one_smul]
      dsimp only [v₁, m₁]
      rw [variance_eq_integral hfm.aemeasurable]
    have hEcross : ∫ p : ℝ × ℝ, (f p.1 - m₁) * p.2 ∂P = 0 := by
      have h := integral_prod_mul (μ := stateMeasure σ) (ν := noiseMeasure)
        (f := fun x : ℝ ↦ f x - m₁) (g := fun v : ℝ ↦ v)
      simpa [P, jointMeasure, integral_id_noiseMeasure] using h
    rw [hexp, integral_add h12 h3, integral_add h1 h2, integral_const_mul, hEf, hEcross, hEV2]
    dsimp only [vY_real]
    ring
  simp_rw [hlogR_eq] at hgibbs
  rw [integral_sub hc0123 hc4, integral_sub hc012 hc3, integral_add hc01 hc2, integral_add hc0 hc1,
    integral_const, probReal_univ, one_smul, integral_div, integral_div, integral_div,
    integral_div, hEX2, hEV2, hEY2] at hgibbs
  have hσ2 : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
  have hvY_ne' : vY_real ≠ 0 := hvY_pos.ne'
  have hD_ne : D ≠ 0 := hD.ne'
  have hclean :
      (1 / 2) * Real.log (σ ^ 2 / (D * vY_real)) + σ ^ 2 / (2 * σ ^ 2) + 1 / 2 -
        vY_real / (2 * vY_real) -
        (∫ p, (p.1 - g (f p.1 + p.2)) ^ 2 ∂P) / (2 * D) =
      (1 / 2) * (Real.log (σ ^ 2 / (D * vY_real)) + 1 -
        (∫ p, (p.1 - g (f p.1 + p.2)) ^ 2 ∂P) / D) := by
    field_simp
    ring
  rw [hclean] at hgibbs
  linarith

/-- **Gaussian Channel Data-Processing / Rate-Distortion Lower Bound (variance form):**
for `σ > 0`, measurable `f ∈ L²(N(0, σ²))`, and measurable `g` with `g(f(X₀) + V) ∈ L²`:
`σ² / (1 + Var(f(X₀))) ≤ E[(X₀ - g(f(X₀) + V))²]`. -/
theorem endToEnd_mse_ge_div_one_add_variance {σ : ℝ} (hσ : 0 < σ)
    {f g : ℝ → ℝ} (hfm : Measurable f) (hgm : Measurable g)
    (hf : MemLp f 2 (stateMeasure σ))
    (hg : MemLp (fun p ↦ g (observation f p)) 2 (jointMeasure σ)) :
    σ ^ 2 / (1 + Var[f; stateMeasure σ]) ≤
      ∫ p, (p.1 - g (observation f p)) ^ 2 ∂(jointMeasure σ) := by
  set D₀ := ∫ p, (p.1 - g (observation f p)) ^ 2 ∂(jointMeasure σ)
  set vY := 1 + Var[f; stateMeasure σ]
  have hvY : 0 < vY := by linarith [variance_nonneg f (stateMeasure σ)]
  have hD₀_nonneg : 0 ≤ D₀ := integral_nonneg fun _ ↦ sq_nonneg _
  have hD₀_pos : 0 < D₀ := by
    by_contra hnot
    have hD₀_zero : D₀ = 0 := le_antisymm (le_of_not_gt hnot) hD₀_nonneg
    have hgibbs := gibbs_rateDistortion_ineq hσ (D := σ ^ 2 / vY) (by positivity) hfm hgm hf hg
    have harg : σ ^ 2 / (σ ^ 2 / vY * vY) = 1 := by field_simp
    rw [harg, Real.log_one, show (∫ p, (p.1 - g (observation f p)) ^ 2 ∂(jointMeasure σ)) = D₀
      from rfl, hD₀_zero, zero_div] at hgibbs
    linarith
  have hgibbs := gibbs_rateDistortion_ineq hσ hD₀_pos hfm hgm hf hg
  have hdiv : (∫ p, (p.1 - g (observation f p)) ^ 2 ∂(jointMeasure σ)) / D₀ = 1 :=
    div_self hD₀_pos.ne'
  rw [hdiv, add_sub_cancel_right] at hgibbs
  have hle1 : σ ^ 2 / (D₀ * vY) ≤ 1 := by
    have h := Real.exp_le_exp.mpr hgibbs
    rwa [Real.exp_log (by positivity), Real.exp_zero] at h
  rw [div_le_one (by positivity)] at hle1
  rw [div_le_iff₀ hvY]
  linarith

/-- **Gaussian Channel Rate-Distortion Lower Bound (second-moment form):**
`σ² / (1 + E[f(X₀)²]) ≤ E[(X₀ - g(f(X₀) + V))²]`. -/
theorem endToEnd_mse_ge_div_one_add_secondMoment {σ : ℝ} (hσ : 0 < σ)
    {f g : ℝ → ℝ} (hfm : Measurable f) (hgm : Measurable g)
    (hf : MemLp f 2 (stateMeasure σ))
    (hg : MemLp (fun p ↦ g (observation f p)) 2 (jointMeasure σ)) :
    σ ^ 2 / (1 + ∫ x, (f x) ^ 2 ∂(stateMeasure σ)) ≤
      ∫ p, (p.1 - g (observation f p)) ^ 2 ∂(jointMeasure σ) := by
  have hvar_le : Var[f; stateMeasure σ] ≤ ∫ x, (f x) ^ 2 ∂(stateMeasure σ) :=
    variance_le_expectation_sq hf.aestronglyMeasurable
  have hden1 : 0 < 1 + Var[f; stateMeasure σ] := by linarith [variance_nonneg f (stateMeasure σ)]
  have hden2 : 0 < 1 + ∫ x, (f x) ^ 2 ∂(stateMeasure σ) := by linarith
  refine le_trans ?_ (endToEnd_mse_ge_div_one_add_variance hσ hfm hgm hf hg)
  exact div_le_div_of_nonneg_left (sq_nonneg σ) hden1 (by linarith)

/-! ### Grover–Sahai (1D) Universal Information-Theoretic Lower Bound -/

/-- Grover–Sahai (2010) 1D lower-bound objective as a function of Stage 1 power `P ≥ 0`
(intended for `σ > 0`; evaluates to `k² P` when `σ ≤ 0`):
`k² P + (max 0 (σ / √(1 + (σ + √P)²) - √P))²`. -/
noncomputable def groverSahaiLowerObj (k σ P : ℝ) : ℝ :=
  k ^ 2 * P + (max 0 (σ / √(1 + (σ + √P) ^ 2) - √P)) ^ 2

/-- Grover–Sahai (2010) 1D universal lower bound on the optimal Witsenhausen cost `J*(k, σ)`
(intended for `σ > 0`; collapses to `0` for `σ ≤ 0`). -/
noncomputable def groverSahaiLowerBound (k σ : ℝ) : ℝ :=
  ⨅ P : { P : ℝ // 0 ≤ P }, groverSahaiLowerObj k σ P.1

lemma groverSahaiLowerObj_nonneg (k σ : ℝ) {P : ℝ} (hP : 0 ≤ P) :
    0 ≤ groverSahaiLowerObj k σ P := by
  unfold groverSahaiLowerObj
  positivity

lemma groverSahaiLowerBound_nonneg (k σ : ℝ) : 0 ≤ groverSahaiLowerBound k σ :=
  Real.iInf_nonneg fun P ↦ groverSahaiLowerObj_nonneg k σ P.2

lemma groverSahaiLowerBound_le (k σ : ℝ) {P : ℝ} (hP : 0 ≤ P) :
    groverSahaiLowerBound k σ ≤ groverSahaiLowerObj k σ P := by
  unfold groverSahaiLowerBound
  exact ciInf_le (f := fun Q : { Q : ℝ // 0 ≤ Q } ↦ groverSahaiLowerObj k σ Q.1)
    ⟨0, fun _ ⟨Q, hQ⟩ ↦ hQ ▸ groverSahaiLowerObj_nonneg k σ Q.2⟩ ⟨P, hP⟩

/-- Pointwise Grover–Sahai 1D lower bound for any square-integrable policy pair `(f, g)`. -/
theorem groverSahaiLowerObj_le_witsenhausenCost (k : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {f g : ℝ → ℝ} (hfm : Measurable f) (hgm : Measurable g)
    (hf : MemLp f 2 (stateMeasure σ))
    (hg : MemLp (fun p ↦ g (observation f p)) 2 (jointMeasure σ)) :
    groverSahaiLowerObj k σ (∫ x, (f x - x) ^ 2 ∂(stateMeasure σ)) ≤
      witsenhausenCost k σ f g := by
  set P := ∫ x, (f x - x) ^ 2 ∂(stateMeasure σ)
  set D₂ := stage2Cost σ f g
  set D₀ := ∫ p, (p.1 - g (observation f p)) ^ 2 ∂(jointMeasure σ)
  have hP0 : 0 ≤ P := integral_nonneg fun _ ↦ sq_nonneg _
  have hD₂0 : 0 ≤ D₂ := stage2Cost_nonneg σ f g
  have hD₀0 : 0 ≤ D₀ := integral_nonneg fun _ ↦ sq_nonneg _
  -- Triangle inequality 1: √(E[f(X₀)²]) ≤ σ + √P
  have htri1 : √(∫ x, (f x) ^ 2 ∂(stateMeasure σ)) ≤ σ + √P := by
    have hX := memLp_id_stateMeasure σ 2
    have h := sqrt_integral_add_sq_le hX (hf.sub hX)
    have hsum : (fun x : ℝ ↦ (x + (f x - x)) ^ 2) = fun x ↦ (f x) ^ 2 := by
      ext x; ring
    have hXsq : √(∫ x : ℝ, x ^ 2 ∂(stateMeasure σ)) = σ := by
      simp [integral_sq_stateMeasure, Real.sqrt_sq hσ.le]
    simpa only [Pi.sub_apply, id_eq, hsum, hXsq] using h
  have hf2_le : ∫ x, (f x) ^ 2 ∂(stateMeasure σ) ≤ (σ + √P) ^ 2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) htri1 2
    rwa [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at h
  -- End-to-end MSE lower bound: σ² / (1 + (σ + √P)²) ≤ D₀
  have hD₀_ge : σ ^ 2 / (1 + (σ + √P) ^ 2) ≤ D₀ := by
    refine le_trans ?_ (endToEnd_mse_ge_div_one_add_secondMoment hσ hfm hgm hf hg)
    have hden1 : 0 < 1 + ∫ x, (f x) ^ 2 ∂(stateMeasure σ) := by
      linarith [integral_nonneg (μ := stateMeasure σ) fun x ↦ sq_nonneg (f x)]
    exact div_le_div_of_nonneg_left (sq_nonneg σ) hden1 (by linarith)
  have hsqrt_D₀_ge : σ / √(1 + (σ + √P) ^ 2) ≤ √D₀ := by
    have h := Real.sqrt_le_sqrt hD₀_ge
    rwa [Real.sqrt_div (sq_nonneg σ), Real.sqrt_sq hσ.le] at h
  -- Triangle inequality 2: √D₀ ≤ √P + √D₂
  have htri2 : √D₀ ≤ √P + √D₂ := by
    have hX := memLp_fst_jointMeasure σ 2
    have hfP : MemLp (fun p : ℝ × ℝ ↦ f p.1) 2 (jointMeasure σ) := hf.comp_fst noiseMeasure
    have h := sqrt_integral_add_sq_le (hX.sub hfP) (hfP.sub hg)
    have hsum : (fun p : ℝ × ℝ ↦ ((p.1 - f p.1) + (f p.1 - g (observation f p))) ^ 2) =
        fun p ↦ (p.1 - g (observation f p)) ^ 2 := by
      ext p; ring
    have h1 : ∫ p : ℝ × ℝ, (p.1 - f p.1) ^ 2 ∂(jointMeasure σ) = P := by
      have hint : Integrable (fun p : ℝ × ℝ ↦ (p.1 - f p.1) ^ 2) (jointMeasure σ) :=
        (hX.sub hfP).integrable_sq
      rw [jointMeasure, integral_prod _ hint]
      simp only [integral_const, probReal_univ, one_smul]
      congr 1; ext x; ring
    have h2 : ∫ p : ℝ × ℝ, (f p.1 - g (observation f p)) ^ 2 ∂(jointMeasure σ) = D₂ :=
      (stage2Cost_eq_integral σ hfm hgm).symm
    simpa only [Pi.sub_apply, hsum, h1, h2] using h
  -- Deduce (max 0 (σ / √(1 + (σ + √P)²) - √P))² ≤ D₂
  have hD₂_ge : (max 0 (σ / √(1 + (σ + √P) ^ 2) - √P)) ^ 2 ≤ D₂ := by
    have hmax : max 0 (σ / √(1 + (σ + √P) ^ 2) - √P) ≤ √D₂ :=
      max_le (Real.sqrt_nonneg D₂) (by linarith)
    have hsq := pow_le_pow_left₀ (le_max_left 0 _) hmax 2
    rwa [Real.sq_sqrt hD₂0] at hsq
  -- Assemble Stage 1 + Stage 2
  rw [witsenhausenCost_eq_add_of_memLp k σ hfm hf hg, stage1Cost_eq_integral k σ hfm,
    groverSahaiLowerObj]
  linarith

/-- **Grover–Sahai (2010) Universal Lower Bound (1D):** for all `k : ℝ` and `σ > 0`,
`groverSahaiLowerBound k σ ≤ optimalCost k σ`. -/
theorem groverSahaiLowerBound_le_optimalCost (k : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    groverSahaiLowerBound k σ ≤ optimalCost k σ := by
  by_cases hk : k = 0
  · subst hk
    have h0 : groverSahaiLowerBound 0 σ = 0 := by
      refine le_antisymm ?_ (groverSahaiLowerBound_nonneg 0 σ)
      refine (groverSahaiLowerBound_le 0 σ (P := 1) zero_le_one).trans_eq ?_
      have hsub : σ / √(1 + (σ + 1) ^ 2) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have hsq : σ ^ 2 ≤ 1 + (σ + 1) ^ 2 := by nlinarith
        have h := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq hσ.le] at h
      simp [groverSahaiLowerObj, hsub]
    rw [h0]
    exact optimalCost_nonneg 0 σ
  · rw [← ENNReal.ofReal_le_ofReal_iff (optimalCost_nonneg k σ), ofReal_optimalCost]
    refine le_iInf₂ fun f hfm ↦ le_iInf₂ fun g hgm ↦ ?_
    by_cases hfin : witsenhausenECost k σ f g = ⊤
    · rw [hfin]; exact le_top
    · obtain ⟨hf, hg⟩ := memLp_of_witsenhausenECost_ne_top hk hfm hgm hfin
      rw [← ofReal_witsenhausenCost hfin]
      refine ENNReal.ofReal_le_ofReal ?_
      exact (groverSahaiLowerBound_le k σ (integral_nonneg fun _ ↦ sq_nonneg _)).trans
        (groverSahaiLowerObj_le_witsenhausenCost k hσ hfm hgm hf hg)

/-! ### Explicit Closed-Form Positive Lower Bounds and Benchmark Certificate -/

/-- Threshold lower bound: for any `t ≥ 0`,
`min (k² t²) ((max 0 (σ / √(1 + (σ + t)²) - t))²) ≤ groverSahaiLowerBound k σ`. -/
theorem threshold_le_groverSahaiLowerBound (k : ℝ) {σ : ℝ} (hσ : 0 < σ) {t : ℝ} (ht : 0 ≤ t) :
    min (k ^ 2 * t ^ 2) ((max 0 (σ / √(1 + (σ + t) ^ 2) - t)) ^ 2) ≤
      groverSahaiLowerBound k σ := by
  refine le_ciInf fun ⟨P, hP⟩ ↦ ?_
  unfold groverSahaiLowerObj
  by_cases h : t ≤ √P
  · refine min_le_of_left_le ?_
    have ht2 : t ^ 2 ≤ P := by
      have hsq := pow_le_pow_left₀ ht h 2
      rwa [Real.sq_sqrt hP] at hsq
    have h1 : k ^ 2 * t ^ 2 ≤ k ^ 2 * P := mul_le_mul_of_nonneg_left ht2 (sq_nonneg k)
    have h2 : 0 ≤ (max 0 (σ / √(1 + (σ + √P) ^ 2) - √P)) ^ 2 := sq_nonneg _
    linarith
  · refine min_le_of_right_le ?_
    have hlt : √P < t := lt_of_not_ge h
    have hden_le : √(1 + (σ + √P) ^ 2) ≤ √(1 + (σ + t) ^ 2) := by
      apply Real.sqrt_le_sqrt
      have hsq : (σ + √P) ^ 2 ≤ (σ + t) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      linarith
    have hfrac : σ / √(1 + (σ + t) ^ 2) ≤ σ / √(1 + (σ + √P) ^ 2) :=
      div_le_div_of_nonneg_left hσ.le (by positivity) hden_le
    have hmax_le : max 0 (σ / √(1 + (σ + t) ^ 2) - t) ≤
        max 0 (σ / √(1 + (σ + √P) ^ 2) - √P) :=
      max_le_max_left 0 (by linarith)
    have hsq_le : (max 0 (σ / √(1 + (σ + t) ^ 2) - t)) ^ 2 ≤
        (max 0 (σ / √(1 + (σ + √P) ^ 2) - √P)) ^ 2 :=
      pow_le_pow_left₀ (le_max_left 0 _) hmax_le 2
    have h1 : 0 ≤ k ^ 2 * P := mul_nonneg (sq_nonneg k) hP
    linarith

/-- Threshold lower bound on the globally optimal Witsenhausen cost `J*(k, σ)`. -/
theorem threshold_le_optimalCost (k : ℝ) {σ : ℝ} (hσ : 0 < σ) {t : ℝ} (ht : 0 ≤ t) :
    min (k ^ 2 * t ^ 2) ((max 0 (σ / √(1 + (σ + t) ^ 2) - t)) ^ 2) ≤ optimalCost k σ :=
  (threshold_le_groverSahaiLowerBound k hσ ht).trans (groverSahaiLowerBound_le_optimalCost k hσ)

/-- Parameter-free closed-form universal lower bound on `J*(k, σ)`:
`min (k ^ 2) 1 * (σ ^ 2 / (4 * (1 + 4 * σ ^ 2))) ≤ optimalCost k σ` for all `k : ℝ`, `σ > 0`. -/
theorem closedForm_le_optimalCost (k : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    min (k ^ 2) 1 * (σ ^ 2 / (4 * (1 + 4 * σ ^ 2))) ≤ optimalCost k σ := by
  set t := σ / (2 * √(1 + 4 * σ ^ 2))
  have ht_pos : 0 < t := by positivity
  have hsqrt_ge_one : 1 ≤ √(1 + 4 * σ ^ 2) := by
    conv_lhs => rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have ht_le_σ : t ≤ σ := by
    dsimp only [t]
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hden_le : √(1 + (σ + t) ^ 2) ≤ √(1 + 4 * σ ^ 2) := by
    apply Real.sqrt_le_sqrt
    nlinarith [sq_nonneg σ]
  have hfrac_ge : 2 * t ≤ σ / √(1 + (σ + t) ^ 2) := by
    have h2t : 2 * t = σ / √(1 + 4 * σ ^ 2) := by
      dsimp only [t]
      have hne : √(1 + 4 * σ ^ 2) ≠ 0 := by positivity
      field_simp
    rw [h2t]
    exact div_le_div_of_nonneg_left hσ.le (by positivity) hden_le
  have hmax_ge : t ≤ max 0 (σ / √(1 + (σ + t) ^ 2) - t) :=
    le_trans (by linarith) (le_max_right 0 _)
  have ht2 : t ^ 2 = σ ^ 2 / (4 * (1 + 4 * σ ^ 2)) := by
    dsimp only [t]
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hbound : min (k ^ 2) 1 * t ^ 2 ≤
      min (k ^ 2 * t ^ 2) ((max 0 (σ / √(1 + (σ + t) ^ 2) - t)) ^ 2) := by
    refine le_min ?_ ?_
    · exact mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg t)
    · calc
        min (k ^ 2) 1 * t ^ 2 ≤ 1 * t ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg t)
        _ = t ^ 2 := one_mul _
        _ ≤ (max 0 (σ / √(1 + (σ + t) ^ 2) - t)) ^ 2 :=
          pow_le_pow_left₀ ht_pos.le hmax_ge 2
  rw [← ht2]
  exact hbound.trans (threshold_le_optimalCost k hσ ht_pos.le)

/-- Strict positivity of the optimal Witsenhausen cost for all `k ≠ 0` and `σ > 0`. -/
theorem optimalCost_pos {k σ : ℝ} (hk : k ≠ 0) (hσ : 0 < σ) :
    0 < optimalCost k σ := by
  have h1 : 0 < min (k ^ 2) 1 := lt_min (sq_pos_of_ne_zero hk) zero_lt_one
  have h2 : 0 < σ ^ 2 / (4 * (1 + 4 * σ ^ 2)) := by positivity
  exact lt_of_lt_of_le (mul_pos h1 h2) (closedForm_le_optimalCost k hσ)

/-- Certified concrete lower bound at the benchmark `(k, σ) = (1 / 5, 5)`:
`49 / 2500 ≤ optimalCost (1 / 5) 5` (`0.0196 ≤ J*(0.2, 5)`). -/
theorem witsenhausen_benchmark_lowerBound :
    (49 / 2500 : ℝ) ≤ optimalCost (1 / 5) 5 := by
  have h := threshold_le_optimalCost (1 / 5) (σ := 5) (by norm_num) (t := 7 / 10) (by norm_num)
  have hsqrt : √(1 + (5 + (7 / 10 : ℝ)) ^ 2) ≤ 58 / 10 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 58 / 10)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hfrac : (5 : ℝ) / (58 / 10) ≤ 5 / √(1 + (5 + (7 / 10 : ℝ)) ^ 2) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hsqrt
  have hdiff : (7 / 50 : ℝ) ≤ max 0 (5 / √(1 + (5 + (7 / 10 : ℝ)) ^ 2) - 7 / 10) := by
    refine le_trans ?_ (le_max_right 0 _)
    linarith
  have hright : (49 / 2500 : ℝ) ≤ (max 0 (5 / √(1 + (5 + (7 / 10 : ℝ)) ^ 2) - 7 / 10)) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 7 / 50) hdiff 2
    linarith
  have hleft : (49 / 2500 : ℝ) ≤ (1 / 5 : ℝ) ^ 2 * (7 / 10) ^ 2 := by norm_num
  exact (le_min hleft hright).trans h

/-- Certified two-sided bracket at the benchmark `(k, σ) = (1 / 5, 5)`:
`49 / 2500 ≤ optimalCost (1 / 5) 5 < 9 / 16 ≤ optimalAffineCost (1 / 5) 5`. -/
theorem witsenhausen_benchmark_bracket :
    (49 / 2500 : ℝ) ≤ optimalCost (1 / 5) 5 ∧
      optimalCost (1 / 5) 5 < 9 / 16 ∧
      (9 / 16 : ℝ) ≤ optimalAffineCost (1 / 5) 5 :=
  ⟨witsenhausen_benchmark_lowerBound, optimalCost_benchmark_lt,
    nine_sixteenths_le_optimalAffineCost_benchmark⟩

end Witsenhausen
