/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import control_lean.Witsenhausen.Bounds

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import control_lean.Witsenhausen.Counterexample

/-!
# Witsenhausen's Counterexample: Sharp 1D Lower Bounds via Alternating Translation-Pairing

This file establishes genuinely 1-dimensional universal lower bounds on the optimal Witsenhausen
cost `J*(k, σ)` that break dramatically past the Grover–Sahai vector-tensorizing ceiling
(`≈ 0.0276` at `(k, σ) = (1 / 5, 5)`) with zero dynamic-programming tables and zero numerical
quadrature.

## Mathematical Strategy

1. **Two-Point Witsenhausen Value Function:**
   For any `k, s : ℝ`, define the exact and elementary symmetric two-point lower-bound objectives
   `twoPointValObj k s d = k² (d - s)² + mmse((1/2) δ_d + (1/2) δ_{-d})` and
   `twoPointElemValObj k s d = k² (d - s)² + d² / √(1 + d²) * exp (-d² / 2)`,
   with infima `twoPointVal k s` and `twoPointElemVal k s` over `d ≥ 0`.
   For ANY measurable policy pair `(f, g)` (without assuming monotonicity, symmetry, or `L²`
   regularity), pairing `x` with `x + L` gives the pointwise inequality
   `twoPointVal k (L / 2) ≤ (1/2) (H(x) + H(x + L))`, where `H(x)` is the pointwise conditional
   total cost at `x`.

2. **General Translation-Pairing Master Theorem:**
   For any `σ ≠ 0`, `L ≥ 0`, `k : ℝ`, and any nonnegative measurable weight function `p : ℝ → ℝ`
   satisfying the shift-packing budget `p(x) + p(x - L) ≤ 2 φ_σ(x)` everywhere on `ℝ`:
   `(∫ x, p x) * twoPointVal k (L / 2) ≤ optimalCost k σ`.

3. **Simple 1-Line Translation-Pairing:**
   Choosing `p(x) = min (φ_σ(x)) (φ_σ(x + L))` yields `∫ p = 2 Φ(-L / (2 σ))` and the closed-form
   bound `2 Φ(-L / (2 σ)) * twoPointVal k (L / 2) ≤ optimalCost k σ`, which already certifies
   `77 / 1000 ≤ optimalCost (1 / 5) 5`.

4. **Alternating Translation-Pairing Theorem (Finite Truncation & Full Jacobi-Theta Series):**
   Using the Jacobi-theta / Poisson-summation positivity of the alternating Gaussian lattice sum
   `Δ_∞(x) = ∑' n : ℤ, (-1)^n φ_σ(x + n L) ≥ 0` for `|x| ≤ L / 2` (and hence every even finite
   truncation `Δ_{2N}(x) ≥ Δ_∞(x) ≥ 0`), the alternating weight function
   - `p_N(x) = 2 ∑_{m=0}^{2N-1} (-1)^m φ_σ(x - m L)` for `x < -L / 2`,
   - `p_N(x) = 2 ∑_{m=1}^{2N} (-1)^{m-1} φ_σ(x + m L)` for `x ≥ -L / 2`
   satisfies `p_N(x) ≥ 0` and `p_N(x) + p_N(x - L) ≤ 2 φ_σ(x)` everywhere, with exact mass
   `alternatingPairingMassFin N σ L = 4 ∑_{m=0}^{2N-1} (-1)^m Φ(-(2m + 1) L / (2 σ))`.
   Taking `N → ∞` yields the full Jacobi-theta alternating pairing bound
   `alternatingPairingMass σ L * twoPointVal k (L / 2) ≤ optimalCost k σ`.

5. **Certified Benchmark Bounds at `(k, σ) = (1 / 5, 5)`:**
   Combining a 5-region analytic certificate for
   `twoPointElemVal (1 / 5) (329 / 200) ≥ 1038 / 10000`
   (using quasiconcavity on `[0, ∞)` and a single supporting tangent line on `[2, ∞)`) with
   alternating Taylor and midpoint-convexity bounds for
   `alternatingPairingMassFin 2 5 (329 / 100) ≥ 994 / 1000` (`K = 4`) and
   `alternatingPairingMass 5 (329 / 100) ≥ alternatingPairingMassFin 3 5 (329 / 100) ≥ 999 / 1000`
   certifies:
   - `103 / 1000 ≤ optimalCost (1 / 5) 5` via the `K = 4` finite truncation,
   - `1036 / 10000 ≤ optimalCost (1 / 5) 5` via the full Jacobi-theta alternating pairing series
     (strictly exceeding `3.75×` the `groverSahaiLowerBound (1 / 5) 5` tensorizing ceiling, which
     is simultaneously certified `< 2761 / 100000`),
   - the tightened global benchmark bracket
     `1036 / 10000 ≤ optimalCost (1 / 5) 5 < 9 / 16 ≤ optimalAffineCost (1 / 5) 5`.

## Main Results

- `Witsenhausen.translationPairing_le_optimalCost`: master shift-packing lower bound.
- `Witsenhausen.simpleTranslationPairing_le_optimalCost`: 1-line closed-form pairing bound.
- `Witsenhausen.alternating_gaussianPDFReal_tsum_nonneg`: Jacobi-theta / Poisson-summation
  positivity of `∑' n : ℤ, (-1)^n φ_σ(x + n L)` on `[-L / 2, L / 2]`.
- `Witsenhausen.alternatingTranslationPairing_fin_le_optimalCost`,
  `Witsenhausen.alternatingTranslationPairing_le_optimalCost`: finite even-truncation and full
  infinite Alternating Translation-Pairing Theorems.
- `Witsenhausen.alternatingWeight`, `Witsenhausen.integral_alternatingWeight`,
  `Witsenhausen.integral_le_alternatingPairingMass`: admissibility, exact attainment, and
  maximality of the infinite alternating shift-packing weight `p_∞` with total mass `M_∞(σ, L)`.
- `Witsenhausen.closedForm_posPart_alternatingTranslationPairing_chain`: nonnegative-prefactor
  closed-form lower-bound chain using `max 0 (1 - (4 / π) * exp (-π² σ² / (2 L²)))`.
- `Witsenhausen.simpleTranslationPairing_benchmark_lowerBound`:
  `77 / 1000 ≤ optimalCost (1 / 5) 5`.
- `Witsenhausen.witsenhausen_benchmark_sharp_lowerBound`:
  `103 / 1000 ≤ optimalCost (1 / 5) 5` (`K = 4` finite truncation).
- `Witsenhausen.witsenhausen_benchmark_jacobi_lowerBound`:
  `1036 / 10000 ≤ optimalCost (1 / 5) 5` (full Jacobi-theta alternating series).
- `Witsenhausen.groverSahaiLowerBound_benchmark_lt`,
  `Witsenhausen.witsenhausen_benchmark_sharp_beats_groverSahai`:
  `groverSahaiLowerBound (1 / 5) 5 < 2761 / 100000` and
  `(375 / 100) * groverSahaiLowerBound (1 / 5) 5 < 1036 / 10000 ≤ optimalCost (1 / 5) 5`.
- `Witsenhausen.witsenhausen_benchmark_sharp_bracket`:
  `1036 / 10000 ≤ optimalCost (1 / 5) 5 < 9 / 16 ≤ optimalAffineCost (1 / 5) 5`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Real

namespace Witsenhausen

/-! ### Part 1: Two-Point Witsenhausen Value Functions -/

/-- Exact symmetric two-point Witsenhausen objective at Stage 1 weight `k`, half-separation `s`,
and output half-separation `d`: `k² (d - s)² + mmse((1/2) δ_d + (1/2) δ_{-d})`. -/
noncomputable def twoPointValObj (k s d : ℝ) : ℝ :=
  k ^ 2 * (d - s) ^ 2 + gaussianMMSE (symTwoPointMeasure d)

/-- Exact symmetric two-point Witsenhausen value function
`V₂(k, s) = ⨅ d ≥ 0, (k² (d - s)² + mmse((1/2) δ_d + (1/2) δ_{-d}))`. -/
noncomputable def twoPointVal (k s : ℝ) : ℝ :=
  ⨅ d : { d : ℝ // 0 ≤ d }, twoPointValObj k s d.1

/-- Elementary closed-form two-point Witsenhausen objective
`k² (d - s)² + d² / √(1 + d²) * exp (-d² / 2)`. -/
noncomputable def twoPointElemValObj (k s d : ℝ) : ℝ :=
  k ^ 2 * (d - s) ^ 2 + twoPointMMSELower d

/-- Elementary closed-form two-point Witsenhausen value function
`V₂_elem(k, s) = ⨅ d ≥ 0, (k² (d - s)² + d² / √(1 + d²) * exp (-d² / 2))`. -/
noncomputable def twoPointElemVal (k s : ℝ) : ℝ :=
  ⨅ d : { d : ℝ // 0 ≤ d }, twoPointElemValObj k s d.1

lemma twoPointValObj_nonneg (k s d : ℝ) : 0 ≤ twoPointValObj k s d :=
  add_nonneg (mul_nonneg (sq_nonneg k) (sq_nonneg _)) (gaussianMMSE_nonneg _)

lemma twoPointVal_nonneg (k s : ℝ) : 0 ≤ twoPointVal k s :=
  Real.iInf_nonneg fun d ↦ twoPointValObj_nonneg k s d.1

lemma twoPointElemValObj_nonneg (k s d : ℝ) : 0 ≤ twoPointElemValObj k s d :=
  add_nonneg (mul_nonneg (sq_nonneg k) (sq_nonneg _)) (twoPointMMSELower_nonneg _)

lemma twoPointElemVal_nonneg (k s : ℝ) : 0 ≤ twoPointElemVal k s :=
  Real.iInf_nonneg fun d ↦ twoPointElemValObj_nonneg k s d.1

lemma twoPointElemValObj_le_twoPointValObj (k s d : ℝ) :
    twoPointElemValObj k s d ≤ twoPointValObj k s d := by
  unfold twoPointElemValObj twoPointValObj
  linarith [twoPointMMSELower_le_gaussianMMSE_symTwoPointMeasure d]

lemma twoPointElemVal_le_twoPointVal (k s : ℝ) :
    twoPointElemVal k s ≤ twoPointVal k s := by
  refine le_ciInf fun d ↦ ?_
  exact (ciInf_le (f := fun x : { x : ℝ // 0 ≤ x } ↦ twoPointElemValObj k s x.1)
    ⟨0, fun _ ⟨x, hx⟩ ↦ hx ▸ twoPointElemValObj_nonneg k s x.1⟩ d).trans
    (twoPointElemValObj_le_twoPointValObj k s d.1)

lemma twoPointVal_le (k s : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    twoPointVal k s ≤ twoPointValObj k s d :=
  ciInf_le (f := fun x : { x : ℝ // 0 ≤ x } ↦ twoPointValObj k s x.1)
    ⟨0, fun _ ⟨x, hx⟩ ↦ hx ▸ twoPointValObj_nonneg k s x.1⟩ ⟨d, hd⟩

lemma twoPointElemVal_le (k s : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    twoPointElemVal k s ≤ twoPointElemValObj k s d :=
  ciInf_le (f := fun x : { x : ℝ // 0 ≤ x } ↦ twoPointElemValObj k s x.1)
    ⟨0, fun _ ⟨x, hx⟩ ↦ hx ▸ twoPointElemValObj_nonneg k s x.1⟩ ⟨d, hd⟩

lemma le_twoPointVal {k s c : ℝ} (hc : ∀ d : ℝ, 0 ≤ d → c ≤ twoPointValObj k s d) :
    c ≤ twoPointVal k s :=
  le_ciInf fun d ↦ hc d.1 d.2

lemma le_twoPointElemVal {k s c : ℝ} (hc : ∀ d : ℝ, 0 ≤ d → c ≤ twoPointElemValObj k s d) :
    c ≤ twoPointElemVal k s :=
  le_ciInf fun d ↦ hc d.1 d.2

@[simp]
lemma twoPointVal_neg_left (k s : ℝ) : twoPointVal (-k) s = twoPointVal k s := by
  simp [twoPointVal, twoPointValObj]

@[simp]
lemma twoPointElemVal_neg_left (k s : ℝ) : twoPointElemVal (-k) s = twoPointElemVal k s := by
  simp [twoPointElemVal, twoPointElemValObj]

@[simp]
lemma twoPointVal_zero_left (s : ℝ) : twoPointVal 0 s = 0 :=
  le_antisymm ((twoPointVal_le 0 s le_rfl).trans_eq (by simp [twoPointValObj]))
    (twoPointVal_nonneg 0 s)

@[simp]
lemma twoPointElemVal_zero_left (s : ℝ) : twoPointElemVal 0 s = 0 :=
  le_antisymm ((twoPointElemVal_le 0 s le_rfl).trans_eq (by simp [twoPointElemValObj]))
    (twoPointElemVal_nonneg 0 s)

@[simp]
lemma twoPointVal_zero_right (k : ℝ) : twoPointVal k 0 = 0 :=
  le_antisymm ((twoPointVal_le k 0 le_rfl).trans_eq (by simp [twoPointValObj]))
    (twoPointVal_nonneg k 0)

@[simp]
lemma twoPointElemVal_zero_right (k : ℝ) : twoPointElemVal k 0 = 0 :=
  le_antisymm ((twoPointElemVal_le k 0 le_rfl).trans_eq (by simp [twoPointElemValObj]))
    (twoPointElemVal_nonneg k 0)

/-- Pointwise extended-real two-point lower bound: for EVERY measurable estimator `g : ℝ → ℝ`,
`L ≥ 0`, and any `x, u₁, u₂ : ℝ` (with NO monotonicity assumption on `u₁, u₂`),
`V₂(k, L / 2) ≤ (1/2) ((k² (u₁ - x)² + ψ_g(u₁)) + (k² (u₂ - (x + L))² + ψ_g(u₂)))`. -/
lemma ofReal_twoPointVal_le_avg_cost (k : ℝ) {L : ℝ} (hL : 0 ≤ L)
    {g : ℝ → ℝ} (hg : Measurable g) (x u₁ u₂ : ℝ) :
    ENNReal.ofReal (twoPointVal k (L / 2)) ≤
      (1 / 2 : ℝ≥0∞) *
        ((ENNReal.ofReal (k ^ 2 * (u₁ - x) ^ 2) + gaussianECondRisk g u₁) +
          (ENNReal.ofReal (k ^ 2 * (u₂ - (x + L)) ^ 2) + gaussianECondRisk g u₂)) := by
  set ds : ℝ := (u₂ - u₁) / 2
  set d : ℝ := |u₂ - u₁| / 2
  have hd_nn : 0 ≤ d := by dsimp only [d]; positivity
  have hd_eq : d = |ds| := by
    dsimp only [d, ds]
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hstage1 : k ^ 2 * (d - L / 2) ^ 2 ≤
      (1 / 2 : ℝ) * (k ^ 2 * (u₁ - x) ^ 2 + k ^ 2 * (u₂ - (x + L)) ^ 2) := by
    have h1 : (d - L / 2) ^ 2 ≤ (ds - L / 2) ^ 2 := by
      have hsq : d ^ 2 = ds ^ 2 := by rw [hd_eq, sq_abs]
      have hle : ds ≤ d := by rw [hd_eq]; exact le_abs_self ds
      nlinarith
    have h2 : (ds - L / 2) ^ 2 ≤ ((u₁ - x) ^ 2 + (u₂ - (x + L)) ^ 2) / 2 := by
      have hident : ((u₁ - x) ^ 2 + (u₂ - (x + L)) ^ 2) / 2 - (ds - L / 2) ^ 2 =
          ((u₁ + u₂) / 2 - (x + L / 2)) ^ 2 := by
        dsimp only [ds]; ring
      nlinarith [sq_nonneg ((u₁ + u₂) / 2 - (x + L / 2))]
    have h3 : (d - L / 2) ^ 2 ≤ ((u₁ - x) ^ 2 + (u₂ - (x + L)) ^ 2) / 2 := h1.trans h2
    have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg k)
    linarith
  have hstage1_e : ENNReal.ofReal (k ^ 2 * (d - L / 2) ^ 2) ≤
      (1 / 2 : ℝ≥0∞) *
        (ENNReal.ofReal (k ^ 2 * (u₁ - x) ^ 2) + ENNReal.ofReal (k ^ 2 * (u₂ - (x + L)) ^ 2)) := by
    calc
      ENNReal.ofReal (k ^ 2 * (d - L / 2) ^ 2)
        ≤ ENNReal.ofReal ((1 / 2 : ℝ) * (k ^ 2 * (u₁ - x) ^ 2 + k ^ 2 * (u₂ - (x + L)) ^ 2)) :=
          ENNReal.ofReal_le_ofReal hstage1
      _ = ENNReal.ofReal (1 / 2 : ℝ) *
            ENNReal.ofReal (k ^ 2 * (u₁ - x) ^ 2 + k ^ 2 * (u₂ - (x + L)) ^ 2) :=
          ENNReal.ofReal_mul (by norm_num)
      _ = (1 / 2 : ℝ≥0∞) *
            (ENNReal.ofReal (k ^ 2 * (u₁ - x) ^ 2) +
              ENNReal.ofReal (k ^ 2 * (u₂ - (x + L)) ^ 2)) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          simp
  have hstage2_e : ENNReal.ofReal (gaussianMMSE (symTwoPointMeasure d)) ≤
      (1 / 2 : ℝ≥0∞) * (gaussianECondRisk g u₁ + gaussianECondRisk g u₂) := by
    rw [ofReal_gaussianMMSEWithVar (symTwoPointMeasure d) 1]
    exact gaussianEMMSE_symTwoPointMeasure_abs_le_avg_gaussianECondRisk hg u₁ u₂
  calc
    ENNReal.ofReal (twoPointVal k (L / 2))
      ≤ ENNReal.ofReal (twoPointValObj k (L / 2) d) :=
        ENNReal.ofReal_le_ofReal (twoPointVal_le k (L / 2) hd_nn)
    _ = ENNReal.ofReal (k ^ 2 * (d - L / 2) ^ 2) +
          ENNReal.ofReal (gaussianMMSE (symTwoPointMeasure d)) :=
        ENNReal.ofReal_add (by positivity) (gaussianMMSE_nonneg _)
    _ ≤ (1 / 2 : ℝ≥0∞) *
            (ENNReal.ofReal (k ^ 2 * (u₁ - x) ^ 2) +
              ENNReal.ofReal (k ^ 2 * (u₂ - (x + L)) ^ 2)) +
          (1 / 2 : ℝ≥0∞) * (gaussianECondRisk g u₁ + gaussianECondRisk g u₂) :=
        add_le_add hstage1_e hstage2_e
    _ = (1 / 2 : ℝ≥0∞) *
          ((ENNReal.ofReal (k ^ 2 * (u₁ - x) ^ 2) + gaussianECondRisk g u₁) +
            (ENNReal.ofReal (k ^ 2 * (u₂ - (x + L)) ^ 2) + gaussianECondRisk g u₂)) := by
        rw [← mul_add]
        congr 1
        ac_rfl

/-! ### Part 2: General Translation-Pairing Master Theorem -/

/-- Extended Witsenhausen cost decomposed as a Lebesgue integral of the pointwise conditional
total cost against the Gaussian state density `φ_σ`. -/
private lemma witsenhausenECost_eq_lintegral_gaussianPDF (k : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    witsenhausenECost k σ f g =
      ∫⁻ x, gaussianPDF 0 (.mk (σ ^ 2) (sq_nonneg σ)) x *
        (ENNReal.ofReal (k ^ 2 * (f x - x) ^ 2) + gaussianECondRisk g (f x)) := by
  set vX : ℝ≥0 := .mk (σ ^ 2) (sq_nonneg σ)
  have hvX : vX ≠ 0 := by
    intro h
    have : σ ^ 2 = 0 := congr_arg NNReal.toReal h
    linarith [sq_pos_of_ne_zero hσ]
  have hmeas_int : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (k ^ 2 * (f p.1 - p.1) ^ 2 + (f p.1 - g (observation f p)) ^ 2)) := by
    fun_prop
  have hmeas_H : Measurable (fun x : ℝ ↦
      ENNReal.ofReal (k ^ 2 * (f x - x) ^ 2) + gaussianECondRisk g (f x)) := by
    have h1 : Measurable (fun x : ℝ ↦ ENNReal.ofReal (k ^ 2 * (f x - x) ^ 2)) :=
      (measurable_const.mul ((hf.sub measurable_id).pow_const 2)).ennreal_ofReal
    have hm : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal ((p.1 - g (p.1 + p.2)) ^ 2)) :=
      ((measurable_fst.sub (hg.comp (measurable_fst.add measurable_snd))).pow_const
        2).ennreal_ofReal
    exact h1.add ((hm.lintegral_prod_right').comp hf)
  rw [witsenhausenECost, jointMeasure, lintegral_prod _ hmeas_int.aemeasurable]
  have hinner : ∀ x : ℝ,
      ∫⁻ v, ENNReal.ofReal (k ^ 2 * (f x - x) ^ 2 + (f x - g (observation f (x, v))) ^ 2)
          ∂noiseMeasure =
        ENNReal.ofReal (k ^ 2 * (f x - x) ^ 2) + gaussianECondRisk g (f x) := by
    intro x
    have hsplit : ∀ v : ℝ,
        ENNReal.ofReal (k ^ 2 * (f x - x) ^ 2 + (f x - g (f x + v)) ^ 2) =
          ENNReal.ofReal (k ^ 2 * (f x - x) ^ 2) + ENNReal.ofReal ((f x - g (f x + v)) ^ 2) :=
      fun v ↦ ENNReal.ofReal_add (by positivity) (by positivity)
    simp_rw [observation, hsplit]
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    rfl
  simp_rw [hinner]
  rw [stateMeasure, gaussianReal_of_var_ne_zero 0 hvX,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 vX) hmeas_H]
  rfl

/-- **Master Translation-Pairing Theorem (extended-real policy form):**
for any `σ ≠ 0`, `L ≥ 0`, `k : ℝ`, any nonnegative measurable weight function `p : ℝ → ℝ`
satisfying `p(x) + p(x - L) ≤ 2 φ_σ(x)` everywhere, and EVERY measurable policy pair `(f, g)`
(with NO monotonicity, symmetry, or `L²` assumption):
`ENNReal.ofReal ((∫ x, p x) * twoPointVal k (L / 2)) ≤ witsenhausenECost k σ f g`. -/
theorem translationPairing_le_witsenhausenECost (k : ℝ) {σ L : ℝ} (hσ : σ ≠ 0) (hL : 0 ≤ L)
    {p : ℝ → ℝ} (hp_meas : Measurable p) (hp_nonneg : ∀ x, 0 ≤ p x)
    (hp_budget : ∀ x, p x + p (x - L) ≤ 2 * gaussianPDFReal 0 (.mk (σ ^ 2) (sq_nonneg σ)) x)
    {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    ENNReal.ofReal ((∫ x, p x) * twoPointVal k (L / 2)) ≤ witsenhausenECost k σ f g := by
  set vX : ℝ≥0 := .mk (σ ^ 2) (sq_nonneg σ)
  have hp_int : Integrable p volume := by
    refine ((integrable_gaussianPDFReal 0 vX).const_mul 2).mono' hp_meas.aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hp_nonneg x)]
    linarith [hp_budget x, hp_nonneg (x - L)]
  set H : ℝ → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal (k ^ 2 * (f x - x) ^ 2) + gaussianECondRisk g (f x)
  have hH_meas : Measurable H := by
    have h1 : Measurable (fun x : ℝ ↦ ENNReal.ofReal (k ^ 2 * (f x - x) ^ 2)) :=
      (measurable_const.mul ((hf.sub measurable_id).pow_const 2)).ennreal_ofReal
    have hm : Measurable (fun q : ℝ × ℝ ↦ ENNReal.ofReal ((q.1 - g (q.1 + q.2)) ^ 2)) :=
      ((measurable_fst.sub (hg.comp (measurable_fst.add measurable_snd))).pow_const
        2).ennreal_ofReal
    exact h1.add ((hm.lintegral_prod_right').comp hf)
  have hlint_p : ENNReal.ofReal (∫ x, p x) = ∫⁻ x, ENNReal.ofReal (p x) :=
    ofReal_integral_eq_lintegral_ofReal hp_int (ae_of_all _ hp_nonneg)
  have hshift :
      ∫⁻ x, ENNReal.ofReal (p x) * H (x + L) = ∫⁻ x, ENNReal.ofReal (p (x - L)) * H x := by
    have h := lintegral_add_right_eq_self (μ := volume)
      (fun x : ℝ ↦ ENNReal.ofReal (p (x - L)) * H x) L
    simpa [add_sub_cancel_right] using h
  rw [witsenhausenECost_eq_lintegral_gaussianPDF k hσ hf hg]
  calc
    ENNReal.ofReal ((∫ x, p x) * twoPointVal k (L / 2))
      = ENNReal.ofReal (∫ x, p x) * ENNReal.ofReal (twoPointVal k (L / 2)) :=
        ENNReal.ofReal_mul (integral_nonneg hp_nonneg)
    _ = (∫⁻ x, ENNReal.ofReal (p x)) * ENNReal.ofReal (twoPointVal k (L / 2)) := by
        rw [hlint_p]
    _ = ∫⁻ x, ENNReal.ofReal (p x) * ENNReal.ofReal (twoPointVal k (L / 2)) :=
        (lintegral_mul_const _ hp_meas.ennreal_ofReal).symm
    _ ≤ ∫⁻ x, ENNReal.ofReal (p x) * ((1 / 2 : ℝ≥0∞) * (H x + H (x + L))) := by
        refine lintegral_mono fun x ↦ ?_
        gcongr
        exact ofReal_twoPointVal_le_avg_cost k hL hg x (f x) (f (x + L))
    _ = ∫⁻ x, ((1 / 2 : ℝ≥0∞) * (ENNReal.ofReal (p x) * H x) +
          (1 / 2 : ℝ≥0∞) * (ENNReal.ofReal (p x) * H (x + L))) := by
        refine lintegral_congr fun x ↦ ?_
        rw [mul_add, mul_add]
        ac_rfl
    _ = (∫⁻ x, (1 / 2 : ℝ≥0∞) * (ENNReal.ofReal (p x) * H x)) +
          ∫⁻ x, (1 / 2 : ℝ≥0∞) * (ENNReal.ofReal (p x) * H (x + L)) :=
        lintegral_add_left (measurable_const.mul (hp_meas.ennreal_ofReal.mul hH_meas)) _
    _ = (1 / 2 : ℝ≥0∞) * (∫⁻ x, ENNReal.ofReal (p x) * H x) +
          (1 / 2 : ℝ≥0∞) * (∫⁻ x, ENNReal.ofReal (p x) * H (x + L)) := by
        rw [lintegral_const_mul' (1 / 2 : ℝ≥0∞) _ (by simp),
          lintegral_const_mul' (1 / 2 : ℝ≥0∞) _ (by simp)]
    _ = (1 / 2 : ℝ≥0∞) * (∫⁻ x, ENNReal.ofReal (p x) * H x) +
          (1 / 2 : ℝ≥0∞) * (∫⁻ x, ENNReal.ofReal (p (x - L)) * H x) := by
        rw [hshift]
    _ = (∫⁻ x, (1 / 2 : ℝ≥0∞) * (ENNReal.ofReal (p x) * H x)) +
          ∫⁻ x, (1 / 2 : ℝ≥0∞) * (ENNReal.ofReal (p (x - L)) * H x) := by
        rw [lintegral_const_mul' (1 / 2 : ℝ≥0∞) _ (by simp),
          lintegral_const_mul' (1 / 2 : ℝ≥0∞) _ (by simp)]
    _ = ∫⁻ x, ((1 / 2 : ℝ≥0∞) * (ENNReal.ofReal (p x) * H x) +
          (1 / 2 : ℝ≥0∞) * (ENNReal.ofReal (p (x - L)) * H x)) :=
        (lintegral_add_left (measurable_const.mul (hp_meas.ennreal_ofReal.mul hH_meas)) _).symm
    _ = ∫⁻ x, ((1 / 2 : ℝ≥0∞) * (ENNReal.ofReal (p x) + ENNReal.ofReal (p (x - L)))) * H x := by
        refine lintegral_congr fun x ↦ ?_
        rw [← mul_assoc, ← mul_assoc, ← add_mul, ← mul_add]
    _ ≤ ∫⁻ x, gaussianPDF 0 vX x * H x := by
        refine lintegral_mono fun x ↦ ?_
        gcongr
        rw [← ENNReal.ofReal_add (hp_nonneg x) (hp_nonneg (x - L)),
          show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) by simp,
          ← ENNReal.ofReal_mul (by norm_num), gaussianPDF]
        refine ENNReal.ofReal_le_ofReal ?_
        linarith [hp_budget x]

/-- **Master Translation-Pairing Theorem:** for any `σ ≠ 0`, `L ≥ 0`, `k : ℝ`, and any
nonnegative measurable weight `p : ℝ → ℝ` with `p(x) + p(x - L) ≤ 2 φ_σ(x)` everywhere,
`(∫ x, p x) * twoPointVal k (L / 2) ≤ optimalCost k σ`. -/
theorem translationPairing_le_optimalCost (k : ℝ) {σ L : ℝ} (hσ : σ ≠ 0) (hL : 0 ≤ L)
    {p : ℝ → ℝ} (hp_meas : Measurable p) (hp_nonneg : ∀ x, 0 ≤ p x)
    (hp_budget : ∀ x, p x + p (x - L) ≤ 2 * gaussianPDFReal 0 (.mk (σ ^ 2) (sq_nonneg σ)) x) :
    (∫ x, p x) * twoPointVal k (L / 2) ≤ optimalCost k σ := by
  rw [← ENNReal.ofReal_le_ofReal_iff (optimalCost_nonneg k σ), ofReal_optimalCost]
  refine le_iInf₂ fun f hf ↦ le_iInf₂ fun g hg ↦ ?_
  exact translationPairing_le_witsenhausenECost k hσ hL hp_meas hp_nonneg hp_budget hf hg

/-- Elementary-MMSE specialization of the Master Translation-Pairing Theorem. -/
theorem translationPairing_elem_le_optimalCost (k : ℝ) {σ L : ℝ} (hσ : σ ≠ 0) (hL : 0 ≤ L)
    {p : ℝ → ℝ} (hp_meas : Measurable p) (hp_nonneg : ∀ x, 0 ≤ p x)
    (hp_budget : ∀ x, p x + p (x - L) ≤ 2 * gaussianPDFReal 0 (.mk (σ ^ 2) (sq_nonneg σ)) x) :
    (∫ x, p x) * twoPointElemVal k (L / 2) ≤ optimalCost k σ :=
  (mul_le_mul_of_nonneg_left (twoPointElemVal_le_twoPointVal k (L / 2))
    (integral_nonneg hp_nonneg)).trans
    (translationPairing_le_optimalCost k hσ hL hp_meas hp_nonneg hp_budget)

/-- Every admissible shift-packing weight `p` is integrable with total mass at most `1`. -/
lemma translationPairing_integral_le_one {σ L : ℝ} (hσ : σ ≠ 0)
    {p : ℝ → ℝ} (hp_meas : Measurable p) (hp_nonneg : ∀ x, 0 ≤ p x)
    (hp_budget : ∀ x, p x + p (x - L) ≤ 2 * gaussianPDFReal 0 (.mk (σ ^ 2) (sq_nonneg σ)) x) :
    Integrable p volume ∧ ∫ x, p x ≤ 1 := by
  set vX : ℝ≥0 := .mk (σ ^ 2) (sq_nonneg σ)
  have hvX : vX ≠ 0 := by
    intro h
    have : σ ^ 2 = 0 := congr_arg NNReal.toReal h
    linarith [sq_pos_of_ne_zero hσ]
  have hp_int : Integrable p volume := by
    refine ((integrable_gaussianPDFReal 0 vX).const_mul 2).mono' hp_meas.aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hp_nonneg x)]
    linarith [hp_budget x, hp_nonneg (x - L)]
  refine ⟨hp_int, ?_⟩
  have hp_shift : Integrable (fun x : ℝ ↦ p (x - L)) volume := hp_int.comp_sub_right L
  have hle : ∫ x, (p x + p (x - L)) ≤ ∫ x, 2 * gaussianPDFReal 0 vX x :=
    integral_mono (hp_int.add hp_shift) ((integrable_gaussianPDFReal 0 vX).const_mul 2) hp_budget
  rw [integral_add hp_int hp_shift, integral_sub_right_eq_self p L,
    integral_const_mul, integral_gaussianPDFReal_eq_one 0 hvX, mul_one] at hle
  linarith

/-! ### Part 3: Simple 1-Line Translation-Pairing -/

/-- Exact integral of the 1-line translation-pairing weight `min (φ_σ(x)) (φ_σ(x + L))`:
`∫ x, min (φ_σ(x)) (φ_σ(x + L)) = 2 * stdNormalTail (L / (2 * σ))`. -/
lemma integral_min_gaussianPDFReal_shift {σ L : ℝ} (hσ : 0 < σ) (hL : 0 ≤ L) :
    ∫ x, min (gaussianPDFReal 0 (.mk (σ ^ 2) (sq_nonneg σ)) x)
        (gaussianPDFReal 0 (.mk (σ ^ 2) (sq_nonneg σ)) (x + L)) =
      2 * stdNormalTail (L / (2 * σ)) := by
  set vX : ℝ≥0 := .mk (σ ^ 2) (sq_nonneg σ)
  set p : ℝ → ℝ := fun x ↦ min (gaussianPDFReal 0 vX x) (gaussianPDFReal 0 vX (x + L))
  have hp_int : Integrable p volume := by
    refine (integrable_gaussianPDFReal 0 vX).mono'
      (((measurable_gaussianPDFReal 0 vX).min
        ((measurable_gaussianPDFReal 0 vX).comp (by fun_prop))).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (gaussianPDFReal_nonneg 0 vX x)
      (gaussianPDFReal_nonneg 0 vX (x + L)))]
    exact min_le_left _ _
  rw [← integral_add_compl measurableSet_Iic (s := Set.Iic (-L / 2)) hp_int]
  have hleft : ∫ x in Set.Iic (-L / 2), p x = stdNormalTail (L / (2 * σ)) := by
    have hcongr : ∫ x in Set.Iic (-L / 2), p x =
        ∫ x in Set.Iic (-L / 2), gaussianPDFReal 0 vX x := by
      refine setIntegral_congr_fun measurableSet_Iic fun x hx ↦ ?_
      have hx_le : x ≤ -L / 2 := hx
      have hsq : (x + L) ^ 2 ≤ x ^ 2 := by nlinarith
      have hpdf : gaussianPDFReal 0 vX x ≤ gaussianPDFReal 0 vX (x + L) := by
        simp only [gaussianPDFReal, vX, NNReal.coe_mk, sub_zero]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have hden : 0 < 2 * σ ^ 2 := by positivity
        rw [div_le_div_iff_of_pos_right hden]
        linarith
      exact min_eq_left hpdf
    rw [hcongr, integral_Iic_gaussianPDFReal_zero hσ (-L / 2)]
    congr 1; ring
  have hright : ∫ x in (Set.Iic (-L / 2))ᶜ, p x = stdNormalTail (L / (2 * σ)) := by
    rw [Set.compl_Iic]
    have hcongr : ∫ x in Set.Ioi (-L / 2), p x =
        ∫ x in Set.Ioi (-L / 2), gaussianPDFReal 0 vX (x + L) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      have hx_gt : -L / 2 < x := hx
      have hsq : x ^ 2 ≤ (x + L) ^ 2 := by nlinarith
      have hpdf : gaussianPDFReal 0 vX (x + L) ≤ gaussianPDFReal 0 vX x := by
        simp only [gaussianPDFReal, vX, NNReal.coe_mk, sub_zero]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have hden : 0 < 2 * σ ^ 2 := by positivity
        rw [div_le_div_iff_of_pos_right hden]
        linarith
      exact min_eq_right hpdf
    rw [hcongr, ← integral_indicator measurableSet_Ioi,
      ← integral_sub_right_eq_self (μ := volume)
        (fun x : ℝ ↦ (Set.Ioi (-L / 2)).indicator (fun y ↦ gaussianPDFReal 0 vX (y + L)) x) L]
    have hrew : (fun x : ℝ ↦ (Set.Ioi (-L / 2)).indicator
        (fun y ↦ gaussianPDFReal 0 vX (y + L)) (x - L)) =
        (Set.Ioi (L / 2)).indicator (gaussianPDFReal 0 vX) := by
      ext x
      have hiff : -L / 2 < x - L ↔ L / 2 < x := by constructor <;> intro h <;> linarith
      by_cases hx : L / 2 < x
      · have h1 : -L / 2 < x - L := hiff.mpr hx
        simp [Set.indicator, hx, h1]
      · have h1 : ¬ -L / 2 < x - L := mt hiff.mp hx
        simp [Set.indicator, hx, h1]
    rw [hrew, integral_indicator measurableSet_Ioi, integral_Ioi_gaussianPDFReal_zero hσ (L / 2)]
    congr 1; ring
  rw [hleft, hright]
  ring

/-- **Simple 1-Line Translation-Pairing Theorem:** for all `k : ℝ`, `σ > 0`, and `L ≥ 0`,
`2 * Φ(-L / (2 σ)) * V₂(k, L / 2) ≤ optimalCost k σ`. -/
theorem simpleTranslationPairing_le_optimalCost (k : ℝ) {σ L : ℝ} (hσ : 0 < σ) (hL : 0 ≤ L) :
    2 * stdNormalTail (L / (2 * σ)) * twoPointVal k (L / 2) ≤ optimalCost k σ := by
  set vX : ℝ≥0 := .mk (σ ^ 2) (sq_nonneg σ)
  set p : ℝ → ℝ := fun x ↦ min (gaussianPDFReal 0 vX x) (gaussianPDFReal 0 vX (x + L))
  have hp_meas : Measurable p :=
    (measurable_gaussianPDFReal 0 vX).min
      ((measurable_gaussianPDFReal 0 vX).comp (by fun_prop))
  have hp_nonneg : ∀ x, 0 ≤ p x := fun x ↦
    le_min (gaussianPDFReal_nonneg 0 vX x) (gaussianPDFReal_nonneg 0 vX (x + L))
  have hp_budget : ∀ x, p x + p (x - L) ≤ 2 * gaussianPDFReal 0 vX x := fun x ↦ by
    have h1 : p x ≤ gaussianPDFReal 0 vX x := min_le_left _ _
    have h2 : p (x - L) ≤ gaussianPDFReal 0 vX x := by
      simp [p, sub_add_cancel]
    linarith
  have h := translationPairing_le_optimalCost k hσ.ne' hL hp_meas hp_nonneg hp_budget
  rwa [integral_min_gaussianPDFReal_shift hσ hL] at h

/-- Elementary-MMSE specialization of `simpleTranslationPairing_le_optimalCost`. -/
theorem simpleTranslationPairing_elem_le_optimalCost (k : ℝ) {σ L : ℝ} (hσ : 0 < σ) (hL : 0 ≤ L) :
    2 * stdNormalTail (L / (2 * σ)) * twoPointElemVal k (L / 2) ≤ optimalCost k σ :=
  (mul_le_mul_of_nonneg_left (twoPointElemVal_le_twoPointVal k (L / 2))
    (mul_nonneg (by norm_num) (stdNormalTail_nonneg _))).trans
    (simpleTranslationPairing_le_optimalCost k hσ hL)

/-! ### Part 4: Jacobi-Theta / Poisson-Summation Positivity of the Alternating Gaussian Sum -/

/-- Elementary Bernoulli-type exponential bound: for `c ≥ 1` and `t ≥ 0`,
`1 - exp (-c * t) ≤ c * (1 - exp (-t))`. -/
private lemma one_sub_exp_neg_mul_le {c t : ℝ} (hc : 1 ≤ c) (ht : 0 ≤ t) :
    1 - rexp (-c * t) ≤ c * (1 - rexp (-t)) := by
  set g : ℝ → ℝ := fun u ↦ c * (1 - rexp (-u)) - (1 - rexp (-c * u))
  have hderiv : ∀ u : ℝ, HasDerivAt g (c * (rexp (-u) - rexp (-c * u))) u := by
    intro u
    have h1 : HasDerivAt (fun x : ℝ ↦ c * (1 - rexp (-x))) (c * rexp (-u)) u := by
      have he : HasDerivAt (fun x : ℝ ↦ rexp (-x)) (-rexp (-u)) u := by
        simpa using (hasDerivAt_neg u).exp
      convert ((hasDerivAt_const u (1 : ℝ)).sub he).const_mul c using 1
      ring
    have h2 : HasDerivAt (fun x : ℝ ↦ 1 - rexp (-c * x)) (c * rexp (-c * u)) u := by
      have hm : HasDerivAt (fun x : ℝ ↦ -c * x) (-c) u := by
        simpa using (hasDerivAt_id u).const_mul (-c)
      convert (hasDerivAt_const u (1 : ℝ)).sub hm.exp using 1
      ring
    convert h1.sub h2 using 1
    ring
  have hdiff : Differentiable ℝ g := fun u ↦ (hderiv u).differentiableAt
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hdiff.continuous.continuousOn
      hdiff.differentiableOn fun u hu ↦ ?_
    rw [interior_Ici] at hu
    rw [(hderiv u).deriv]
    have hu_nn : 0 ≤ u := le_of_lt hu
    have hexp : rexp (-c * u) ≤ rexp (-u) := Real.exp_le_exp.mpr (by nlinarith)
    exact mul_nonneg (by linarith) (by linarith)
  have h0 : g 0 = 0 := by simp [g]
  have hle := hmono Set.self_mem_Ici ht ht
  dsimp only [g] at hle h0
  linarith

/-- Chebyshev-type cosine ratio bound: for all `k : ℕ` and `θ : ℝ` with `0 ≤ cos θ`,
`|cos ((2 k + 1) * θ)| ≤ (2 k + 1) * cos θ`. -/
private lemma abs_cos_odd_mul_le (k : ℕ) {θ : ℝ} (hcos : 0 ≤ Real.cos θ) :
    |Real.cos ((2 * k + 1 : ℕ) * θ)| ≤ (2 * k + 1 : ℝ) * Real.cos θ := by
  induction k with
  | zero =>
    simp [abs_of_nonneg hcos]
  | succ k ih =>
    have htrig : Real.cos ((2 * (k + 1) + 1 : ℕ) * θ) =
        2 * Real.cos ((2 * k + 2 : ℝ) * θ) * Real.cos θ -
          Real.cos ((2 * k + 1 : ℕ) * θ) := by
      have hA : ((2 * (k + 1) + 1 : ℕ) : ℝ) * θ = (2 * k + 2 : ℝ) * θ + θ := by push_cast; ring
      have hB : ((2 * k + 1 : ℕ) : ℝ) * θ = (2 * k + 2 : ℝ) * θ - θ := by push_cast; ring
      rw [hA, hB, Real.cos_add, Real.cos_sub]
      ring
    rw [htrig]
    have h1 : |2 * Real.cos ((2 * k + 2 : ℝ) * θ) * Real.cos θ| ≤ 2 * Real.cos θ := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hcos]
      have hc := Real.abs_cos_le_one ((2 * k + 2 : ℝ) * θ)
      nlinarith
    have htri := abs_sub (2 * Real.cos ((2 * k + 2 : ℝ) * θ) * Real.cos θ)
      (Real.cos ((2 * k + 1 : ℕ) * θ))
    push_cast at htrig htri ih ⊢
    linarith

/-- Sign helper: `(-1 : ℝ) ^ (-n) = (-1 : ℝ) ^ n` for all `n : ℤ`. -/
private lemma neg_one_zpow_neg (n : ℤ) : (-1 : ℝ) ^ (-n) = (-1 : ℝ) ^ n := by
  have hsq : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul, zpow_mul]
    norm_num
  rw [zpow_neg]
  exact inv_eq_of_mul_eq_one_right hsq

/-- Rapid summability of shifted Gaussian terms `n ↦ exp (-α * (n + s)²)` over `ℤ`. -/
private lemma summable_exp_neg_mul_add_sq' {α : ℝ} (hα : 0 < α) (s : ℝ) :
    Summable (fun n : ℤ ↦ rexp (-α * (n + s) ^ 2)) := by
  have hnat : ∀ c : ℝ, Summable (fun n : ℕ ↦ rexp (-α * (n + c) ^ 2)) := by
    intro c
    have hbound : ∀ n : ℕ, rexp (-α * (n + c) ^ 2) ≤
        rexp (α * c ^ 2) * (rexp (-(α / 2))) ^ n := by
      intro n
      have hsq : (n : ℝ) ≤ 2 * (n + c) ^ 2 + 2 * c ^ 2 := by
        have h1 : (n : ℝ) ^ 2 ≤ 2 * (n + c) ^ 2 + 2 * c ^ 2 := by
          nlinarith [sq_nonneg ((n : ℝ) + 2 * c)]
        have h2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
          rcases Nat.eq_zero_or_pos n with rfl | hn
          · simp
          · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            nlinarith
        linarith
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      nlinarith
    have hgeom : Summable (fun n : ℕ ↦ rexp (α * c ^ 2) * (rexp (-(α / 2))) ^ n) :=
      (summable_geometric_of_lt_one (Real.exp_nonneg _)
        (Real.exp_lt_one_iff.mpr (by linarith))).mul_left _
    exact Summable.of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) hbound hgeom
  refine Summable.of_nat_of_neg (hnat s) ?_
  simpa only [Int.cast_neg, Int.cast_natCast, show ∀ n : ℕ, (-(n : ℝ) + s) ^ 2 = (n + (-s)) ^ 2
    from fun n ↦ by ring] using hnat (-s)

private lemma summable_alt_exp_neg_mul_add_sq {α : ℝ} (hα : 0 < α) (s : ℝ) :
    Summable (fun n : ℤ ↦ (-1 : ℝ) ^ n * rexp (-α * (n + s) ^ 2)) := by
  refine (summable_exp_neg_mul_add_sq' hα s).of_norm_bounded fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
    abs_of_nonneg (Real.exp_nonneg _)]

/-- Helper: split a summable `ℤ`-indexed series into pairs `(k, -(k + 1))` over `ℕ`. -/
private lemma tsum_int_eq_tsum_nat_add_neg_succ {f : ℤ → ℝ} (hf : Summable f) :
    ∑' n : ℤ, f n = ∑' k : ℕ, (f k + f (-(k + 1 : ℤ))) := by
  have h1 : Summable (fun k : ℕ ↦ f k) :=
    hf.comp_injective Int.ofNat_injective
  have h2 : Summable (fun k : ℕ ↦ f (-(k + 1 : ℤ))) :=
    hf.comp_injective fun a b hab ↦ by omega
  rw [tsum_of_nat_of_neg_add_one h1 h2, ← h1.tsum_add h2]

/-- Helper: group a summable `ℕ`-indexed series into even-odd pairs `(2j, 2j + 1)`. -/
private lemma tsum_nat_eq_tsum_even_add_odd {a : ℕ → ℝ} (ha : Summable a) :
    ∑' k : ℕ, a k = ∑' j : ℕ, (a (2 * j) + a (2 * j + 1)) := by
  have h0 : Summable (fun j : ℕ ↦ a (2 * j)) :=
    ha.comp_injective fun _ _ h ↦ by omega
  have h1 : Summable (fun j : ℕ ↦ a (2 * j + 1)) :=
    ha.comp_injective fun _ _ h ↦ by omega
  rw [← tsum_even_add_odd h0 h1, ← h0.tsum_add h1]

/-- Poisson-summation / Jacobi-theta cosine identity for the alternating Gaussian sum:
`∑' n : ℤ, (-1)^n exp (-α (n + s)²) = 2 √(π / α) ∑' k : ℕ, cos ((2k+1) π s) exp (-π²/(4α) (2k+1)²)`.
-/
private lemma alternating_exp_neg_sq_tsum_eq_cosine {α : ℝ} (hα : 0 < α) (s : ℝ) :
    ∑' n : ℤ, (-1 : ℝ) ^ n * rexp (-α * (n + s) ^ 2) =
      2 * √(π / α) *
        ∑' k : ℕ, Real.cos ((2 * k + 1 : ℕ) * (π * s)) *
          rexp (-(π ^ 2 / (4 * α)) * ((2 * k + 1 : ℕ) : ℝ) ^ 2) := by
  set a : ℂ := ((α / π : ℝ) : ℂ)
  set b : ℂ := ((-(α * s / π) : ℝ) : ℂ) + (1 / 2 : ℂ) * Complex.I
  have ha : 0 < a.re := by
    dsimp only [a]
    rw [Complex.ofReal_re]
    exact div_pos hα Real.pi_pos
  have hpois := Complex.tsum_exp_neg_quadratic ha b
  -- Multiply both sides by cexp (-(α * s ^ 2))
  have hmul := congr_arg (fun z : ℂ ↦ Complex.exp (-((α * s ^ 2 : ℝ) : ℂ)) * z) hpois
  rw [← tsum_mul_left] at hmul
  have hlhs_term : ∀ n : ℤ,
      Complex.exp (-((α * s ^ 2 : ℝ) : ℂ)) *
        Complex.exp (-↑π * a * (n : ℂ) ^ 2 + 2 * ↑π * b * (n : ℂ)) =
      (((-1 : ℝ) ^ n * rexp (-α * (n + s) ^ 2) : ℝ) : ℂ) := by
    intro n
    rw [← Complex.exp_add]
    have harg : -((α * s ^ 2 : ℝ) : ℂ) + (-↑π * a * (n : ℂ) ^ 2 + 2 * ↑π * b * (n : ℂ)) =
        ((-α * ((n : ℝ) + s) ^ 2 : ℝ) : ℂ) + (n : ℂ) * (↑π * Complex.I) := by
      dsimp only [a, b]
      have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast
      field_simp [hpi]
      ring
    rw [harg, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_int_mul, Complex.exp_pi_mul_I]
    push_cast
    ring
  simp_rw [hlhs_term] at hmul
  have hcoef : (1 : ℂ) / a ^ (1 / 2 : ℂ) = ((√(π / α) : ℝ) : ℂ) := by
    dsimp only [a]
    have hpos : (0 : ℝ) ≤ α / π := (div_pos hα Real.pi_pos).le
    rw [← Complex.ofReal_one, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
      ← Complex.ofReal_cpow hpos, ← Complex.ofReal_div, ← Real.sqrt_eq_rpow]
    congr 1
    rw [Real.sqrt_div hα.le, Real.sqrt_div Real.pi_pos.le]
    have h1 : √α ≠ 0 := by positivity
    have h2 : √π ≠ 0 := by positivity
    field_simp [h1, h2]
  rw [hcoef, ← mul_assoc, mul_comm (Complex.exp _) _, mul_assoc, ← tsum_mul_left] at hmul
  have hrhs_term : ∀ n : ℤ,
      Complex.exp (-((α * s ^ 2 : ℝ) : ℂ)) *
        Complex.exp (-↑π / a * ((n : ℂ) + Complex.I * b) ^ 2) =
      Complex.exp (((-(π ^ 2 / α) * ((n : ℝ) - 1 / 2) ^ 2 : ℝ) : ℂ) +
        (((2 * π * ((n : ℝ) - 1 / 2) * s : ℝ) : ℂ) * Complex.I)) := by
    intro n
    rw [← Complex.exp_add]
    congr 1
    dsimp only [a, b]
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
    push_cast
    field_simp [hpi, hαc]
    ring_nf
    simp only [Complex.I_sq, Complex.I_pow_three, Complex.I_pow_four]
    ring
  simp_rw [hrhs_term] at hmul
  -- Take real parts of both sides
  have hre := congr_arg Complex.re hmul
  rw [← Complex.ofReal_tsum, Complex.ofReal_re, Complex.re_ofReal_mul] at hre
  have hrhs_summable : Summable (fun n : ℤ ↦
      Complex.exp (((-(π ^ 2 / α) * ((n : ℝ) - 1 / 2) ^ 2 : ℝ) : ℂ) +
        (((2 * π * ((n : ℝ) - 1 / 2) * s : ℝ) : ℂ) * Complex.I))) := by
    have hnorm : ∀ n : ℤ,
        ‖Complex.exp (((-(π ^ 2 / α) * ((n : ℝ) - 1 / 2) ^ 2 : ℝ) : ℂ) +
          (((2 * π * ((n : ℝ) - 1 / 2) * s : ℝ) : ℂ) * Complex.I))‖ =
        rexp (-(π ^ 2 / α) * ((n : ℝ) + (-1 / 2)) ^ 2) := by
      intro n
      rw [Complex.norm_exp]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
        neg_zero, add_zero]
      congr 1; ring
    refine (summable_exp_neg_mul_add_sq' (div_pos (sq_pos_of_pos Real.pi_pos) hα)
      (-1 / 2)).of_norm_bounded fun n ↦ (hnorm n).le
  rw [Complex.re_tsum hrhs_summable] at hre
  have hterm_re : ∀ n : ℤ,
      (Complex.exp (((-(π ^ 2 / α) * ((n : ℝ) - 1 / 2) ^ 2 : ℝ) : ℂ) +
        (((2 * π * ((n : ℝ) - 1 / 2) * s : ℝ) : ℂ) * Complex.I))).re =
      Real.cos (2 * π * ((n : ℝ) - 1 / 2) * s) *
        rexp (-(π ^ 2 / α) * ((n : ℝ) - 1 / 2) ^ 2) := by
    intro n
    rw [Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re,
      Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]
    ring
  simp_rw [hterm_re] at hre
  rw [hre]
  -- Pair n = k + 1 with n = -k
  have hrhs_re_sum : Summable (fun n : ℤ ↦
      Real.cos (2 * π * ((n : ℝ) - 1 / 2) * s) *
        rexp (-(π ^ 2 / α) * ((n : ℝ) - 1 / 2) ^ 2)) := by
    refine (summable_exp_neg_mul_add_sq' (div_pos (sq_pos_of_pos Real.pi_pos) hα)
      (-1 / 2)).of_norm_bounded fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _),
      show ((n : ℝ) - 1 / 2) = (n : ℝ) + (-1 / 2) by ring]
    exact mul_le_of_le_one_left (Real.exp_nonneg _) (Real.abs_cos_le_one _)
  have hshift_eq : ∑' n : ℤ,
      Real.cos (2 * π * ((n : ℝ) - 1 / 2) * s) * rexp (-(π ^ 2 / α) * ((n : ℝ) - 1 / 2) ^ 2) =
      ∑' n : ℤ,
        Real.cos (2 * π * ((n : ℝ) + 1 / 2) * s) *
          rexp (-(π ^ 2 / α) * ((n : ℝ) + 1 / 2) ^ 2) := by
    rw [← (Equiv.addRight (1 : ℤ)).tsum_eq]
    refine tsum_congr fun n ↦ ?_
    simp only [Equiv.coe_addRight, Int.cast_add, Int.cast_one]
    congr 2 <;> ring
  rw [hshift_eq]
  have hshift_sum : Summable (fun n : ℤ ↦
      Real.cos (2 * π * ((n : ℝ) + 1 / 2) * s) *
        rexp (-(π ^ 2 / α) * ((n : ℝ) + 1 / 2) ^ 2)) := by
    refine (summable_exp_neg_mul_add_sq' (div_pos (sq_pos_of_pos Real.pi_pos) hα)
      (1 / 2)).of_norm_bounded fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_of_le_one_left (Real.exp_nonneg _) (Real.abs_cos_le_one _)
  rw [tsum_int_eq_tsum_nat_add_neg_succ hshift_sum]
  have hpair : ∀ k : ℕ,
      Real.cos (2 * π * ((k : ℝ) + 1 / 2) * s) * rexp (-(π ^ 2 / α) * ((k : ℝ) + 1 / 2) ^ 2) +
        Real.cos (2 * π * ((-(k + 1 : ℤ) : ℝ) + 1 / 2) * s) *
          rexp (-(π ^ 2 / α) * ((-(k + 1 : ℤ) : ℝ) + 1 / 2) ^ 2) =
      2 * (Real.cos ((2 * k + 1 : ℕ) * (π * s)) *
        rexp (-(π ^ 2 / (4 * α)) * ((2 * k + 1 : ℕ) : ℝ) ^ 2)) := by
    intro k
    have h1 : 2 * π * ((k : ℝ) + 1 / 2) * s = ((2 * k + 1 : ℕ) : ℝ) * (π * s) := by
      push_cast; ring
    have h2 : 2 * π * ((-(k + 1 : ℤ) : ℝ) + 1 / 2) * s =
        -(((2 * k + 1 : ℕ) : ℝ) * (π * s)) := by
      push_cast; ring
    have h3 : -(π ^ 2 / α) * ((k : ℝ) + 1 / 2) ^ 2 =
        -(π ^ 2 / (4 * α)) * ((2 * k + 1 : ℕ) : ℝ) ^ 2 := by
      push_cast; ring
    have h4 : -(π ^ 2 / α) * ((-(k + 1 : ℤ) : ℝ) + 1 / 2) ^ 2 =
        -(π ^ 2 / (4 * α)) * ((2 * k + 1 : ℕ) : ℝ) ^ 2 := by
      push_cast; ring
    rw [h1, h2, h3, h4, Real.cos_neg]
    ring
  simp_rw [Int.cast_neg, Int.cast_natCast, hpair, tsum_mul_left]
  ring

/-- **Jacobi-Theta Positivity Theorem (normalized form):** for EVERY `α > 0` and `|s| ≤ 1 / 2`,
`0 ≤ ∑' n : ℤ, (-1)^n exp (-α (n + s)²)`. -/
theorem alternating_exp_neg_sq_tsum_nonneg {α s : ℝ} (hα : 0 < α) (hs : |s| ≤ 1 / 2) :
    0 ≤ ∑' n : ℤ, (-1 : ℝ) ^ n * rexp (-α * (n + s) ^ 2) := by
  -- Reduce to 0 ≤ s ≤ 1 / 2 by evenness in s
  suffices hpos : ∀ s' : ℝ, 0 ≤ s' → s' ≤ 1 / 2 →
      0 ≤ ∑' n : ℤ, (-1 : ℝ) ^ n * rexp (-α * (n + s') ^ 2) by
    rcases le_or_gt 0 s with hs0 | hs0
    · exact hpos s hs0 ((abs_le.mp hs).2)
    · have hneg : ∑' n : ℤ, (-1 : ℝ) ^ n * rexp (-α * (n + s) ^ 2) =
          ∑' n : ℤ, (-1 : ℝ) ^ n * rexp (-α * (n + (-s)) ^ 2) := by
        rw [← (Equiv.neg ℤ).tsum_eq]
        refine tsum_congr fun n ↦ ?_
        simp only [Equiv.neg_apply, Int.cast_neg]
        have hz : (-1 : ℝ) ^ (-n) = (-1 : ℝ) ^ n := neg_one_zpow_neg n
        rw [hz]
        congr 2; ring
      rw [hneg]
      exact hpos (-s) (by linarith) (by linarith [(abs_le.mp hs).1])
  intro s hs0 hs1
  rcases le_or_gt 2 α with hα_ge | hα_lt
  · -- Case 1: α ≥ 2 — direct x-space alternating pairing
    rw [tsum_int_eq_tsum_nat_add_neg_succ (summable_alt_exp_neg_mul_add_sq hα s)]
    set a : ℕ → ℝ := fun k ↦
      rexp (-α * ((k : ℝ) + s) ^ 2) - rexp (-α * ((k : ℝ) + 1 - s) ^ 2)
    have hpair : ∀ k : ℕ,
        (-1 : ℝ) ^ (k : ℤ) * rexp (-α * ((k : ℝ) + s) ^ 2) +
          (-1 : ℝ) ^ (-(k + 1 : ℤ)) * rexp (-α * ((-(k + 1 : ℤ) : ℝ) + s) ^ 2) =
        (-1 : ℝ) ^ k * a k := by
      intro k
      have hz1 : (-1 : ℝ) ^ (k : ℤ) = (-1 : ℝ) ^ k := zpow_natCast (-1) k
      have hz2 : (-1 : ℝ) ^ (-(k + 1 : ℤ)) = -((-1 : ℝ) ^ k) := by
        rw [neg_one_zpow_neg, show (k + 1 : ℤ) = ((k + 1 : ℕ) : ℤ) by push_cast; ring,
          zpow_natCast, pow_succ]
        ring
      have hsq : ((-(k + 1 : ℤ) : ℝ) + s) ^ 2 = ((k : ℝ) + 1 - s) ^ 2 := by push_cast; ring
      rw [hz1, hz2, hsq]
      dsimp only [a]; ring
    simp_rw [Int.cast_neg, Int.cast_natCast, hpair]
    have ha_sum : Summable (fun k : ℕ ↦ (-1 : ℝ) ^ k * a k) := by
      have h1 : Summable (fun k : ℕ ↦ (-1 : ℝ) ^ (k : ℤ) * rexp (-α * ((k : ℝ) + s) ^ 2)) := by
        simpa [Function.comp_def] using
          (summable_alt_exp_neg_mul_add_sq hα s).comp_injective Int.ofNat_injective
      have h2 : Summable (fun k : ℕ ↦
          (-1 : ℝ) ^ (-(k + 1 : ℤ)) * rexp (-α * ((-(k + 1 : ℤ) : ℝ) + s) ^ 2)) := by
        simpa [Function.comp_def, Int.cast_neg] using
          (summable_alt_exp_neg_mul_add_sq hα s).comp_injective
            (i := fun k : ℕ ↦ -(k + 1 : ℤ)) (fun x y h ↦ by dsimp only at h; omega)
      exact (h1.add h2).congr fun k ↦ hpair k
    rw [tsum_nat_eq_tsum_even_add_odd ha_sum]
    refine tsum_nonneg fun j ↦ ?_
    have heven : (-1 : ℝ) ^ (2 * j) = 1 := by rw [pow_mul]; norm_num
    have hodd : (-1 : ℝ) ^ (2 * j + 1) = -1 := by rw [pow_succ, heven]; norm_num
    rw [heven, hodd, one_mul, neg_one_mul, ← sub_eq_add_neg]
    -- Show a (k + 1) ≤ a k for every k : ℕ
    suffices hdec : ∀ k : ℕ, a (k + 1) ≤ a k by linarith [hdec (2 * j)]
    intro k
    set u : ℝ := 1 - 2 * s
    have hu : 0 ≤ u := by dsimp only [u]; linarith
    have ha_eq : ∀ m : ℕ, a m =
        rexp (-α * ((m : ℝ) + s) ^ 2) * (1 - rexp (-α * (2 * m + 1 : ℝ) * u)) := by
      intro m
      dsimp only [a, u]
      rw [mul_sub, mul_one, ← Real.exp_add]
      congr 2; ring
    rw [ha_eq k, ha_eq (k + 1)]
    have hfactor : 1 - rexp (-α * (2 * ((k + 1 : ℕ) : ℝ) + 1) * u) ≤
        3 * (1 - rexp (-α * (2 * (k : ℝ) + 1) * u)) := by
      have hc_ge : (1 : ℝ) ≤ (2 * (k : ℝ) + 3) / (2 * (k : ℝ) + 1) := by
        rw [one_le_div (by positivity)]
        linarith
      have hc_le : (2 * (k : ℝ) + 3) / (2 * (k : ℝ) + 1) ≤ 3 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      have ht_nn : 0 ≤ α * (2 * (k : ℝ) + 1) * u := by positivity
      have hbern := one_sub_exp_neg_mul_le hc_ge ht_nn
      have harg : -((2 * (k : ℝ) + 3) / (2 * (k : ℝ) + 1)) * (α * (2 * (k : ℝ) + 1) * u) =
          -α * (2 * ((k + 1 : ℕ) : ℝ) + 1) * u := by
        have hne : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
        push_cast
        field_simp [hne]
        ring
      have harg2 : -(α * (2 * (k : ℝ) + 1) * u) = -α * (2 * (k : ℝ) + 1) * u := by ring
      rw [harg, harg2] at hbern
      have hnn : 0 ≤ 1 - rexp (-α * (2 * (k : ℝ) + 1) * u) := by
        have hle0 : -α * (2 * (k : ℝ) + 1) * u ≤ 0 := by
          have : 0 ≤ α * (2 * (k : ℝ) + 1) * u := by positivity
          linarith
        linarith [Real.exp_le_one_iff.mpr hle0]
      exact hbern.trans (mul_le_mul_of_nonneg_right hc_le hnn)
    have hpref : rexp (-α * (((k + 1 : ℕ) : ℝ) + s) ^ 2) * 3 ≤
        rexp (-α * ((k : ℝ) + s) ^ 2) := by
      have he2 : (3 : ℝ) ≤ rexp α := by
        have h2e : (2 : ℝ) ≤ rexp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h4 : (4 : ℝ) ≤ rexp 2 := by
          calc
            (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
            _ ≤ (rexp 1) ^ (2 : ℕ) := pow_le_pow_left₀ (by norm_num) h2e 2
            _ = rexp ((2 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 2).symm
            _ = rexp 2 := by norm_num
        linarith [h4, Real.exp_le_exp.mpr hα_ge]
      have hstep : rexp (-α * (((k + 1 : ℕ) : ℝ) + s) ^ 2) * rexp α ≤
          rexp (-α * ((k : ℝ) + s) ^ 2) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        push_cast
        nlinarith
      exact (mul_le_mul_of_nonneg_left he2 (Real.exp_nonneg _)).trans hstep
    calc
      rexp (-α * (((k + 1 : ℕ) : ℝ) + s) ^ 2) *
          (1 - rexp (-α * (2 * ((k + 1 : ℕ) : ℝ) + 1) * u))
        ≤ rexp (-α * (((k + 1 : ℕ) : ℝ) + s) ^ 2) *
            (3 * (1 - rexp (-α * (2 * (k : ℝ) + 1) * u))) :=
          mul_le_mul_of_nonneg_left hfactor (Real.exp_nonneg _)
      _ = (rexp (-α * (((k + 1 : ℕ) : ℝ) + s) ^ 2) * 3) *
            (1 - rexp (-α * (2 * (k : ℝ) + 1) * u)) := by ring
      _ ≤ rexp (-α * ((k : ℝ) + s) ^ 2) *
            (1 - rexp (-α * (2 * (k : ℝ) + 1) * u)) := by
          have hle0 : -α * (2 * (k : ℝ) + 1) * u ≤ 0 := by
            have : 0 ≤ α * (2 * (k : ℝ) + 1) * u := by positivity
            linarith
          have hnn : 0 ≤ 1 - rexp (-α * (2 * (k : ℝ) + 1) * u) := by
            linarith [Real.exp_le_one_iff.mpr hle0]
          exact mul_le_mul_of_nonneg_right hpref hnn
  · -- Case 2: 0 < α < 2 — Poisson summation / cosine series
    rw [alternating_exp_neg_sq_tsum_eq_cosine hα s]
    refine mul_nonneg (by positivity) ?_
    set θ : ℝ := π * s
    set q : ℝ := rexp (-(π ^ 2 / (4 * α)))
    set r : ℝ := q ^ 8
    have hcos_nn : 0 ≤ Real.cos θ := by
      refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
      · dsimp only [θ]; nlinarith [Real.pi_pos]
      · dsimp only [θ]; nlinarith [Real.pi_pos]
    have hq_pos : 0 < q := Real.exp_pos _
    have hq_le1 : q ≤ 1 := Real.exp_le_one_iff.mpr (by
      have : 0 ≤ π ^ 2 / (4 * α) := by positivity
      linarith)
    have hr_le : r ≤ 1 / 8 := by
      dsimp only [r, q]
      rw [← Real.exp_nat_mul]
      have harg : (8 : ℕ) * -(π ^ 2 / (4 * α)) ≤ -3 := by
        have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
        have hpi2 : (9 : ℝ) < π ^ 2 := by nlinarith
        have hdiv : (9 : ℝ) / 2 ≤ π ^ 2 / α := by
          rw [div_le_div_iff₀ (by norm_num) hα]
          nlinarith
        push_cast
        have h8 : (8 : ℝ) * -(π ^ 2 / (4 * α)) = -2 * (π ^ 2 / α) := by ring
        linarith
      have h3 : (8 : ℝ) ≤ rexp 3 := by
        have h2e : (2 : ℝ) ≤ rexp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        calc
          (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
          _ ≤ (rexp 1) ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) h2e 3
          _ = rexp ((3 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 3).symm
          _ = rexp 3 := by norm_num
      have hexp3 : rexp (-3) ≤ 1 / 8 := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (by norm_num) h3
      exact (Real.exp_le_exp.mpr harg).trans hexp3
    have h4r_nn : 0 ≤ 4 * r := by positivity
    have h4r_le : 4 * r ≤ 1 / 2 := by linarith
    have hqpow : ∀ k : ℕ, rexp (-(π ^ 2 / (4 * α)) * ((2 * k + 1 : ℕ) : ℝ) ^ 2) =
        q ^ ((2 * k + 1) ^ 2) := by
      intro k
      dsimp only [q]
      rw [← Real.exp_nat_mul]
      congr 1; push_cast; ring
    simp_rw [hqpow]
    have hbound : ∀ k : ℕ,
        |Real.cos ((2 * (k + 1) + 1 : ℕ) * θ) * q ^ ((2 * (k + 1) + 1) ^ 2)| ≤
          q * Real.cos θ * (4 * r) ^ (k + 1) := by
      intro k
      rw [abs_mul, abs_of_nonneg (pow_nonneg hq_pos.le _)]
      have hcos_bd := abs_cos_odd_mul_le (k + 1) hcos_nn
      have h2k_le : (2 * (k + 1) + 1 : ℝ) ≤ 4 ^ (k + 1) := by
        clear * -
        induction k with
        | zero => norm_num
        | succ k ih =>
          rw [pow_succ]
          push_cast at ih ⊢
          nlinarith
      have hpow_le : q ^ ((2 * (k + 1) + 1) ^ 2) ≤ q * r ^ (k + 1) := by
        have hexp_ge : 1 + 8 * (k + 1) ≤ (2 * (k + 1) + 1) ^ 2 := by
          have : (2 * (k + 1) + 1) ^ 2 = 1 + 8 * (k + 1) + 4 * k * (k + 1) := by ring
          omega
        calc
          q ^ ((2 * (k + 1) + 1) ^ 2) ≤ q ^ (1 + 8 * (k + 1)) :=
            pow_le_pow_of_le_one hq_pos.le hq_le1 hexp_ge
          _ = q * r ^ (k + 1) := by rw [pow_add, pow_one, pow_mul]
      calc
        |Real.cos ((2 * (k + 1) + 1 : ℕ) * θ)| * q ^ ((2 * (k + 1) + 1) ^ 2)
          ≤ ((2 * (k + 1) + 1 : ℝ) * Real.cos θ) * (q * r ^ (k + 1)) :=
            mul_le_mul (by simpa using hcos_bd) hpow_le (pow_nonneg hq_pos.le _)
              (mul_nonneg (by positivity) hcos_nn)
        _ ≤ (4 ^ (k + 1) * Real.cos θ) * (q * r ^ (k + 1)) := by
            gcongr
        _ = q * Real.cos θ * (4 * r) ^ (k + 1) := by
            rw [mul_pow]; ring
    have hgeom_tail : Summable (fun k : ℕ ↦ q * Real.cos θ * (4 * r) ^ (k + 1)) := by
      have hg : Summable (fun k : ℕ ↦ (4 * r) ^ k) :=
        summable_geometric_of_lt_one h4r_nn (by linarith)
      exact ((summable_nat_add_iff 1).mpr hg).mul_left _
    have htail_sum : Summable (fun k : ℕ ↦
        Real.cos ((2 * (k + 1) + 1 : ℕ) * θ) * q ^ ((2 * (k + 1) + 1) ^ 2)) :=
      hgeom_tail.of_norm_bounded fun k ↦ by simpa only [Real.norm_eq_abs] using hbound k
    have hfull_sum : Summable (fun k : ℕ ↦
        Real.cos ((2 * k + 1 : ℕ) * θ) * q ^ ((2 * k + 1) ^ 2)) :=
      (summable_nat_add_iff 1).mp htail_sum
    rw [hfull_sum.tsum_eq_zero_add]
    have h0 : Real.cos ((2 * 0 + 1 : ℕ) * θ) * q ^ ((2 * 0 + 1) ^ 2) = q * Real.cos θ := by
      simp [mul_comm]
    rw [h0]
    have htail_ge : -(q * Real.cos θ) ≤
        ∑' k : ℕ, Real.cos ((2 * (k + 1) + 1 : ℕ) * θ) * q ^ ((2 * (k + 1) + 1) ^ 2) := by
      have habs_le : |∑' k : ℕ,
          Real.cos ((2 * (k + 1) + 1 : ℕ) * θ) * q ^ ((2 * (k + 1) + 1) ^ 2)| ≤
          q * Real.cos θ := by
        calc
          |∑' k : ℕ, Real.cos ((2 * (k + 1) + 1 : ℕ) * θ) * q ^ ((2 * (k + 1) + 1) ^ 2)|
            ≤ ∑' k : ℕ, |Real.cos ((2 * (k + 1) + 1 : ℕ) * θ) * q ^ ((2 * (k + 1) + 1) ^ 2)| := by
              simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm htail_sum.norm
          _ ≤ ∑' k : ℕ, q * Real.cos θ * (4 * r) ^ (k + 1) :=
              htail_sum.abs.tsum_le_tsum hbound hgeom_tail
          _ = q * Real.cos θ * (4 * r * (1 - 4 * r)⁻¹) := by
              simp_rw [pow_succ', ← mul_assoc, tsum_mul_left,
                tsum_geometric_of_lt_one h4r_nn (by linarith)]
          _ ≤ q * Real.cos θ * 1 := by
              refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hq_pos.le hcos_nn)
              rw [← div_eq_mul_inv, div_le_one (by linarith)]
              linarith
          _ = q * Real.cos θ := mul_one _
      linarith [(abs_le.mp habs_le).1]
    linarith

/-- **Jacobi-Theta Positivity Theorem (Gaussian PDF form):** for all `σ ≠ 0`, `L > 0`, and
`|x| ≤ L / 2`, `0 ≤ ∑' n : ℤ, (-1)^n φ_σ(x + n L)`. -/
theorem alternating_gaussianPDFReal_tsum_nonneg {σ L : ℝ} (hσ : σ ≠ 0) (hL : 0 < L)
    {x : ℝ} (hx : |x| ≤ L / 2) :
    0 ≤ ∑' n : ℤ, (-1 : ℝ) ^ n *
      gaussianPDFReal 0 (.mk (σ ^ 2) (sq_nonneg σ)) (x + n * L) := by
  set α : ℝ := L ^ 2 / (2 * σ ^ 2)
  set s : ℝ := x / L
  have hα : 0 < α := by dsimp only [α]; positivity
  have hs : |s| ≤ 1 / 2 := by
    dsimp only [s]
    rw [abs_div, abs_of_pos hL, div_le_iff₀ hL]
    linarith
  have hfactor : ∀ n : ℤ,
      (-1 : ℝ) ^ n * gaussianPDFReal 0 (.mk (σ ^ 2) (sq_nonneg σ)) (x + n * L) =
        (√(2 * π * σ ^ 2))⁻¹ * ((-1 : ℝ) ^ n * rexp (-α * (n + s) ^ 2)) := by
    intro n
    simp only [gaussianPDFReal, NNReal.coe_mk, sub_zero]
    have hexp : -(x + n * L) ^ 2 / (2 * σ ^ 2) = -α * ((n : ℝ) + s) ^ 2 := by
      dsimp only [α, s]
      field_simp [hL.ne', hσ]
      ring
    rw [hexp]; ring
  simp_rw [hfactor, tsum_mul_left]
  exact mul_nonneg (by positivity) (alternating_exp_neg_sq_tsum_nonneg hα hs)

/-- **Even Finite-Truncation Dominance:** for EVERY `N : ℕ`, `σ ≠ 0`, `L > 0`, and `|x| ≤ L / 2`,
the infinite alternating Gaussian lattice sum is bounded above by every even finite truncation:
`Δ_∞(x) ≤ Δ_{2N}(x)`. -/
theorem alternating_gaussianPDFReal_tsum_le_finSum (N : ℕ) {σ L : ℝ} (hσ : σ ≠ 0) (hL : 0 < L)
    {x : ℝ} (hx : |x| ≤ L / 2) :
    ∑' n : ℤ, (-1 : ℝ) ^ n * gaussianPDFReal 0 (.mk (σ ^ 2) (sq_nonneg σ)) (x + n * L) ≤
      ∑ n ∈ Finset.Icc (-(2 * N : ℤ)) (2 * N : ℤ),
        (-1 : ℝ) ^ n * gaussianPDFReal 0 (.mk (σ ^ 2) (sq_nonneg σ)) (x + n * L) := by
  set vX : ℝ≥0 := .mk (σ ^ 2) (sq_nonneg σ)
  set φ : ℝ → ℝ := gaussianPDFReal 0 vX
  have hφ_mono : ∀ {a b : ℝ}, |a| ≤ |b| → φ b ≤ φ a := by
    intro a b hab
    simp only [φ, gaussianPDFReal, vX, NNReal.coe_mk, sub_zero]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hsq : a ^ 2 ≤ b ^ 2 := by nlinarith [sq_abs a, sq_abs b, abs_nonneg a, abs_nonneg b]
    have hden : 0 < 2 * σ ^ 2 := by positivity
    rw [div_le_div_iff_of_pos_right hden]
    linarith
  set f : ℤ → ℝ := fun n ↦ (-1 : ℝ) ^ n * φ (x + n * L)
  have hf_sum : Summable f := by
    set α : ℝ := L ^ 2 / (2 * σ ^ 2)
    set s : ℝ := x / L
    have hα : 0 < α := by dsimp only [α]; positivity
    have hfac : f = fun n : ℤ ↦
        (√(2 * π * σ ^ 2))⁻¹ * ((-1 : ℝ) ^ n * rexp (-α * ((n : ℝ) + s) ^ 2)) := by
      ext n
      simp only [f, φ, gaussianPDFReal, vX, NNReal.coe_mk, sub_zero]
      have hexp : -(x + n * L) ^ 2 / (2 * σ ^ 2) = -α * ((n : ℝ) + s) ^ 2 := by
        dsimp only [α, s]; field_simp [hL.ne', hσ]; ring
      rw [hexp]; ring
    rw [hfac]
    exact (summable_alt_exp_neg_mul_add_sq hα s).mul_left _
  -- Express ∑' n, f n = (finite sum over Icc (-2N) (2N)) + (pos tail) + (neg tail)
  set S : Finset ℤ := Finset.Icc (-(2 * N : ℤ)) (2 * N : ℤ)
  have hsplit : ∑' n : ℤ, f n = (∑ n ∈ S, f n) +
      (∑' k : ℕ, f ((2 * N + 1 + k : ℕ) : ℤ)) +
      (∑' k : ℕ, f (-((2 * N + 1 + k : ℕ) : ℤ))) := by
    have hpos_s : Summable (fun k : ℕ ↦ f ((2 * N + 1 + k : ℕ) : ℤ)) :=
      hf_sum.comp_injective fun a b h ↦ by omega
    have hneg_s : Summable (fun k : ℕ ↦ f (-((2 * N + 1 + k : ℕ) : ℤ))) :=
      hf_sum.comp_injective fun a b h ↦ by omega
    have hcompl : (∑ n ∈ S, f n) + ∑' n : { n : ℤ // n ∉ S }, f n.1 = ∑' n : ℤ, f n :=
      hf_sum.sum_add_tsum_subtype_compl S
    let e : ℕ ⊕ ℕ ≃ { n : ℤ // n ∉ S } :=
    { toFun := fun
        | Sum.inl k => ⟨((2 * N + 1 + k : ℕ) : ℤ), by simp [S]; omega⟩
        | Sum.inr k => ⟨-((2 * N + 1 + k : ℕ) : ℤ), by simp [S]; omega⟩
      invFun := fun ⟨n, hn⟩ =>
        if 0 < n then Sum.inl (n - (2 * N + 1)).toNat
        else Sum.inr ((-n) - (2 * N + 1)).toNat
      left_inv := by
        rintro (k | k)
        · simp; omega
        · simp; omega
      right_inv := by
        rintro ⟨n, hn⟩
        simp only [S, Finset.mem_Icc, not_and_or, not_le] at hn
        dsimp only
        split_ifs with h
        · ext; simp; omega
        · ext; simp; omega }
    have htail : ∑' n : { n : ℤ // n ∉ S }, f n.1 =
        (∑' k : ℕ, f ((2 * N + 1 + k : ℕ) : ℤ)) +
          (∑' k : ℕ, f (-((2 * N + 1 + k : ℕ) : ℤ))) := by
      rw [← e.tsum_eq]
      exact Summable.tsum_sum (f := fun z : ℕ ⊕ ℕ ↦ f (e z).1) hpos_s hneg_s
    linarith [hcompl, htail]
  -- Show both tails are ≤ 0 by pairing consecutive terms (2j, 2j + 1)!
  have hpos_tail_le : ∑' k : ℕ, f ((2 * N + 1 + k : ℕ) : ℤ) ≤ 0 := by
    have hsum : Summable (fun k : ℕ ↦ f ((2 * N + 1 + k : ℕ) : ℤ)) :=
      hf_sum.comp_injective fun a b h ↦ by omega
    rw [tsum_nat_eq_tsum_even_add_odd hsum]
    refine tsum_nonpos fun j ↦ ?_
    have h1 : (-1 : ℝ) ^ (((2 * N + 1 + 2 * j : ℕ) : ℤ)) = -1 := by
      rw [zpow_natCast, show 2 * N + 1 + 2 * j = 2 * (N + j) + 1 by ring, pow_succ, pow_mul]
      norm_num
    have h2 : (-1 : ℝ) ^ (((2 * N + 1 + (2 * j + 1) : ℕ) : ℤ)) = 1 := by
      rw [zpow_natCast, show 2 * N + 1 + (2 * j + 1) = 2 * (N + j + 1) by ring, pow_mul]
      norm_num
    simp only [f, h1, h2, neg_one_mul, one_mul]
    have hxa : 0 < x + ((2 * N + 1 + 2 * j : ℕ) : ℝ) * L := by
      have hx1 : -(L / 2) ≤ x := (abs_le.mp hx).1
      push_cast; nlinarith
    have hxb : x + ((2 * N + 1 + 2 * j : ℕ) : ℝ) * L ≤
        x + ((2 * N + 1 + (2 * j + 1) : ℕ) : ℝ) * L := by
      push_cast; nlinarith
    have hle : φ (x + ((2 * N + 1 + (2 * j + 1) : ℕ) : ℝ) * L) ≤
        φ (x + ((2 * N + 1 + 2 * j : ℕ) : ℝ) * L) :=
      hφ_mono (by rw [abs_of_pos hxa, abs_of_pos (lt_of_lt_of_le hxa hxb)]; exact hxb)
    simp only [Int.cast_natCast] at hle ⊢
    linarith
  have hneg_tail_le : ∑' k : ℕ, f (-((2 * N + 1 + k : ℕ) : ℤ)) ≤ 0 := by
    have hsum : Summable (fun k : ℕ ↦ f (-((2 * N + 1 + k : ℕ) : ℤ))) :=
      hf_sum.comp_injective fun a b h ↦ by omega
    rw [tsum_nat_eq_tsum_even_add_odd hsum]
    refine tsum_nonpos fun j ↦ ?_
    have hneg_zpow : ∀ m : ℕ, (-1 : ℝ) ^ (-(m : ℤ)) = (-1 : ℝ) ^ m := fun m ↦ by
      rw [neg_one_zpow_neg, zpow_natCast]
    have h1 : (-1 : ℝ) ^ (-((2 * N + 1 + 2 * j : ℕ) : ℤ)) = -1 := by
      rw [hneg_zpow, show 2 * N + 1 + 2 * j = 2 * (N + j) + 1 by ring, pow_succ, pow_mul]
      norm_num
    have h2 : (-1 : ℝ) ^ (-((2 * N + 1 + (2 * j + 1) : ℕ) : ℤ)) = 1 := by
      rw [hneg_zpow, show 2 * N + 1 + (2 * j + 1) = 2 * (N + j + 1) by ring, pow_mul]
      norm_num
    simp only [f, h1, h2, neg_one_mul, one_mul]
    have hxa : x + (-((2 * N + 1 + 2 * j : ℕ) : ℤ) : ℝ) * L < 0 := by
      have hx2 : x ≤ L / 2 := (abs_le.mp hx).2
      push_cast; nlinarith
    have hxb : x + (-((2 * N + 1 + (2 * j + 1) : ℕ) : ℤ) : ℝ) * L ≤
        x + (-((2 * N + 1 + 2 * j : ℕ) : ℤ) : ℝ) * L := by
      push_cast; nlinarith
    have hle : φ (x + (-((2 * N + 1 + (2 * j + 1) : ℕ) : ℤ) : ℝ) * L) ≤
        φ (x + (-((2 * N + 1 + 2 * j : ℕ) : ℤ) : ℝ) * L) :=
      hφ_mono (by rw [abs_of_neg hxa, abs_of_neg (lt_of_le_of_lt hxb hxa)]; linarith)
    simp only [Int.cast_neg, Int.cast_natCast] at hle ⊢
    linarith
  linarith

/-- **Even Finite-Truncation Positivity:** for EVERY `N : ℕ`, `σ ≠ 0`, `L > 0`, and `|x| ≤ L / 2`,
the truncated alternating Gaussian sum `∑ n ∈ Icc (-2N) (2N), (-1)^n φ_σ(x + n L)` is
nonnegative (in fact `≥ Δ_∞(x) ≥ 0`, because the omitted tail pairs negatively). -/
theorem alternating_gaussianPDFReal_finSum_nonneg (N : ℕ) {σ L : ℝ} (hσ : σ ≠ 0) (hL : 0 < L)
    {x : ℝ} (hx : |x| ≤ L / 2) :
    0 ≤ ∑ n ∈ Finset.Icc (-(2 * N : ℤ)) (2 * N : ℤ),
      (-1 : ℝ) ^ n * gaussianPDFReal 0 (.mk (σ ^ 2) (sq_nonneg σ)) (x + n * L) :=
  (alternating_gaussianPDFReal_tsum_nonneg hσ hL hx).trans
    (alternating_gaussianPDFReal_tsum_le_finSum N hσ hL hx)

/-! ### Part 5: Alternating Translation-Pairing Theorem (Finite Truncation & Full Series) -/

/-- Even-truncation alternating translation-pairing mass of order `2N`:
`M_{2N}(σ, L) = 4 ∑_{m=0}^{2N-1} (-1)^m Φ(-(2m + 1) L / (2 σ))`. -/
noncomputable def alternatingPairingMassFin (N : ℕ) (σ L : ℝ) : ℝ :=
  4 * ∑ m ∈ Finset.range (2 * N),
    (-1 : ℝ) ^ m * stdNormalTail ((2 * (m : ℝ) + 1) * L / (2 * σ))

/-- Full Jacobi-theta alternating translation-pairing mass:
`M_∞(σ, L) = 4 ∑' m : ℕ, (-1)^m Φ(-(2m + 1) L / (2 σ))`. -/
noncomputable def alternatingPairingMass (σ L : ℝ) : ℝ :=
  4 * ∑' m : ℕ, (-1 : ℝ) ^ m * stdNormalTail ((2 * (m : ℝ) + 1) * L / (2 * σ))

/-- Positive interval-integral form of `alternatingPairingMassFin`:
`M_{2N}(σ, L) = 4 ∑_{j=0}^{N-1} ∫_{(4j+1)L/(2σ)}^{(4j+3)L/(2σ)} φ(t) dt`. -/
lemma alternatingPairingMassFin_eq_sum_intervalIntegral (N : ℕ) {σ L : ℝ}
    (hσ : 0 < σ) (hL : 0 ≤ L) :
    alternatingPairingMassFin N σ L =
      4 * ∑ j ∈ Finset.range N,
        ∫ t in ((4 * (j : ℝ) + 1) * L / (2 * σ))..((4 * (j : ℝ) + 3) * L / (2 * σ)),
          gaussianPDFReal 0 1 t := by
  unfold alternatingPairingMassFin
  congr 1
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 2 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ← ih, add_assoc]
    congr 1
    have heven : (-1 : ℝ) ^ (2 * N) = 1 := by rw [pow_mul]; norm_num
    have hodd : (-1 : ℝ) ^ (2 * N + 1) = -1 := by rw [pow_succ, heven]; norm_num
    rw [heven, hodd, one_mul, neg_one_mul, ← sub_eq_add_neg]
    have hab : (4 * (N : ℝ) + 1) * L / (2 * σ) ≤ (4 * (N : ℝ) + 3) * L / (2 * σ) := by
      rw [div_le_div_iff_of_pos_right (by positivity)]
      nlinarith
    have h1 : (2 * ((2 * N : ℕ) : ℝ) + 1) * L / (2 * σ) = (4 * (N : ℝ) + 1) * L / (2 * σ) := by
      push_cast; ring
    have h2 : (2 * ((2 * N + 1 : ℕ) : ℝ) + 1) * L / (2 * σ) =
        (4 * (N : ℝ) + 3) * L / (2 * σ) := by
      push_cast; ring
    rw [h1, h2, stdNormalTail_sub_eq_intervalIntegral hab]

/-- Finite even-truncation alternating weight function `p_N` on `ℝ`. -/
private noncomputable def altWeightFin (N : ℕ) (σ L x : ℝ) : ℝ :=
  if x < -L / 2 then
    2 * ∑ m ∈ Finset.range (2 * N),
      (-1 : ℝ) ^ m * gaussianPDFReal 0 (.mk (σ ^ 2) (sq_nonneg σ)) (x - (m : ℝ) * L)
  else
    2 * ∑ m ∈ Finset.range (2 * N),
      (-1 : ℝ) ^ m * gaussianPDFReal 0 (.mk (σ ^ 2) (sq_nonneg σ)) (x + ((m : ℝ) + 1) * L)

private lemma measurable_altWeightFin (N : ℕ) (σ L : ℝ) :
    Measurable (altWeightFin N σ L) := by
  unfold altWeightFin
  refine Measurable.ite measurableSet_Iio ?_ ?_
  · refine measurable_const.mul (Finset.measurable_sum _ fun m _ ↦ ?_)
    exact measurable_const.mul ((measurable_gaussianPDFReal 0 _).comp (by fun_prop))
  · refine measurable_const.mul (Finset.measurable_sum _ fun m _ ↦ ?_)
    exact measurable_const.mul ((measurable_gaussianPDFReal 0 _).comp (by fun_prop))

private lemma altWeightFin_nonneg (N : ℕ) {σ L : ℝ} (hσ : 0 < σ) (hL : 0 < L) (x : ℝ) :
    0 ≤ altWeightFin N σ L x := by
  set vX : ℝ≥0 := .mk (σ ^ 2) (sq_nonneg σ)
  set φ : ℝ → ℝ := gaussianPDFReal 0 vX
  have hφ_mono : ∀ {a b : ℝ}, |a| ≤ |b| → φ b ≤ φ a := by
    intro a b hab
    simp only [φ, gaussianPDFReal, vX, NNReal.coe_mk, sub_zero]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hsq : a ^ 2 ≤ b ^ 2 := by nlinarith [sq_abs a, sq_abs b, abs_nonneg a, abs_nonneg b]
    rw [div_le_div_iff_of_pos_right (by positivity : 0 < 2 * σ ^ 2)]
    linarith
  have hpair_sum : ∀ (g : ℕ → ℝ), (∀ j : ℕ, g (2 * j + 1) ≤ g (2 * j)) →
      0 ≤ ∑ m ∈ Finset.range (2 * N), (-1 : ℝ) ^ m * g m := by
    intro g hg
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 2 * (N + 1) = 2 * N + 2 by ring, Finset.sum_range_succ, Finset.sum_range_succ]
      have heven : (-1 : ℝ) ^ (2 * N) = 1 := by rw [pow_mul]; norm_num
      have hodd : (-1 : ℝ) ^ (2 * N + 1) = -1 := by rw [pow_succ, heven]; norm_num
      rw [heven, hodd]
      linarith [hg N]
  unfold altWeightFin
  split_ifs with hx
  · refine mul_nonneg (by norm_num) (hpair_sum (fun m ↦ φ (x - (m : ℝ) * L)) fun j ↦ ?_)
    have ha : x - ((2 * j : ℕ) : ℝ) * L < 0 := by push_cast; nlinarith
    have hb : x - ((2 * j + 1 : ℕ) : ℝ) * L ≤ x - ((2 * j : ℕ) : ℝ) * L := by
      push_cast; nlinarith
    exact hφ_mono (by rw [abs_of_neg ha, abs_of_neg (lt_of_le_of_lt hb ha)]; linarith)
  · push Not at hx
    refine mul_nonneg (by norm_num) (hpair_sum (fun m ↦ φ (x + ((m : ℝ) + 1) * L)) fun j ↦ ?_)
    have ha : 0 < x + (((2 * j : ℕ) : ℝ) + 1) * L := by push_cast; nlinarith
    have hb : x + (((2 * j : ℕ) : ℝ) + 1) * L ≤ x + (((2 * j + 1 : ℕ) : ℝ) + 1) * L := by
      push_cast; nlinarith
    exact hφ_mono (by rw [abs_of_pos ha, abs_of_pos (lt_of_lt_of_le ha hb)]; exact hb)

private lemma altWeightFin_budget (N : ℕ) {σ L : ℝ} (hσ : 0 < σ) (hL : 0 < L) (x : ℝ) :
    altWeightFin N σ L x + altWeightFin N σ L (x - L) ≤
      2 * gaussianPDFReal 0 (.mk (σ ^ 2) (sq_nonneg σ)) x := by
  set vX : ℝ≥0 := .mk (σ ^ 2) (sq_nonneg σ)
  set φ : ℝ → ℝ := gaussianPDFReal 0 vX
  -- Telescoping helper: ∑_{m=0}^{2N-1} (-1)^m (a m + a (m + 1)) = a 0 - a (2N)
  have htelesc : ∀ a : ℕ → ℝ,
      (∑ m ∈ Finset.range (2 * N), (-1 : ℝ) ^ m * a m) +
        (∑ m ∈ Finset.range (2 * N), (-1 : ℝ) ^ m * a (m + 1)) =
      a 0 - a (2 * N) := by
    intro a
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 2 * (N + 1) = 2 * N + 2 by ring,
        Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ]
      have heven : (-1 : ℝ) ^ (2 * N) = 1 := by rw [pow_mul]; norm_num
      have hodd : (-1 : ℝ) ^ (2 * N + 1) = -1 := by rw [pow_succ, heven]; norm_num
      rw [heven, hodd]
      linarith [ih]
  unfold altWeightFin
  by_cases hx1 : x < -L / 2
  · -- Case 1: x < -L / 2 (so x - L < -L / 2 as well)
    have hx2 : x - L < -L / 2 := by linarith
    simp only [hx1, hx2, ↓reduceIte]
    rw [← mul_add]
    have hrew : (∑ m ∈ Finset.range (2 * N), (-1 : ℝ) ^ m * φ (x - L - (m : ℝ) * L)) =
        ∑ m ∈ Finset.range (2 * N), (-1 : ℝ) ^ m * φ (x - ((m + 1 : ℕ) : ℝ) * L) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      congr 2; push_cast; ring
    change 2 * ((∑ m ∈ Finset.range (2 * N), (-1 : ℝ) ^ m * φ (x - (m : ℝ) * L)) +
      (∑ m ∈ Finset.range (2 * N), (-1 : ℝ) ^ m * φ (x - L - (m : ℝ) * L))) ≤ 2 * φ x
    rw [hrew, htelesc (fun m ↦ φ (x - (m : ℝ) * L))]
    simp only [Nat.cast_zero, zero_mul, sub_zero]
    linarith [gaussianPDFReal_nonneg 0 vX (x - ((2 * N : ℕ) : ℝ) * L)]
  · push Not at hx1
    by_cases hx2 : x < L / 2
    · -- Case 2: -L / 2 ≤ x < L / 2 (central band: slack is 2 * Δ_{2N}(x) ≥ 0!)
      have hxl : x - L < -L / 2 := by linarith
      simp only [not_lt.mpr hx1, hxl, ↓reduceIte]
      have hdelta : 0 ≤ ∑ n ∈ Finset.Icc (-(2 * N : ℤ)) (2 * N : ℤ),
          (-1 : ℝ) ^ n * φ (x + n * L) :=
        alternating_gaussianPDFReal_finSum_nonneg N hσ.ne' hL (abs_le.mpr ⟨by linarith, hx2.le⟩)
      -- Show ∑ n ∈ Icc (-2N) (2N), (-1)^n φ(x + nL) = φ(x) - (S_pos + S_neg)
      have hsum_id : ∑ n ∈ Finset.Icc (-(2 * N : ℤ)) (2 * N : ℤ), (-1 : ℝ) ^ n * φ (x + n * L) =
          φ x -
            ((∑ m ∈ Finset.range (2 * N), (-1 : ℝ) ^ m * φ (x + ((m : ℝ) + 1) * L)) +
              (∑ m ∈ Finset.range (2 * N), (-1 : ℝ) ^ m * φ (x - L - (m : ℝ) * L))) := by
        -- Prove by induction on K = 2 * N (generalized to any K : ℕ)
        suffices hgen : ∀ K : ℕ,
            ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), (-1 : ℝ) ^ n * φ (x + n * L) =
              φ x -
                ((∑ m ∈ Finset.range K, (-1 : ℝ) ^ m * φ (x + ((m : ℝ) + 1) * L)) +
                  (∑ m ∈ Finset.range K, (-1 : ℝ) ^ m * φ (x - L - (m : ℝ) * L))) by
          simpa using hgen (2 * N)
        intro K
        induction K with
        | zero => simp
        | succ K ih =>
          have hIcc : Finset.Icc (-(↑(K + 1) : ℤ)) (↑(K + 1) : ℤ) =
              insert (↑(K + 1) : ℤ)
                (insert (-(↑(K + 1) : ℤ)) (Finset.Icc (-(K : ℤ)) (K : ℤ))) := by
            ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot1 : (↑(K + 1) : ℤ) ∉
              insert (-(↑(K + 1) : ℤ)) (Finset.Icc (-(K : ℤ)) (K : ℤ)) := by
            simp only [Finset.mem_insert, Finset.mem_Icc]; omega
          have hnot2 : (-(↑(K + 1) : ℤ)) ∉ Finset.Icc (-(K : ℤ)) (K : ℤ) := by
            simp only [Finset.mem_Icc]; omega
          rw [hIcc, Finset.sum_insert hnot1, Finset.sum_insert hnot2, ih,
            Finset.sum_range_succ, Finset.sum_range_succ]
          have hz1 : (-1 : ℝ) ^ (↑(K + 1) : ℤ) = -((-1 : ℝ) ^ K) := by
            rw [zpow_natCast, pow_succ]; ring
          have hz2 : (-1 : ℝ) ^ (-(↑(K + 1) : ℤ)) = -((-1 : ℝ) ^ K) := by
            rw [neg_one_zpow_neg, zpow_natCast, pow_succ]; ring
          have harg1 : x + ((↑(K + 1) : ℤ) : ℝ) * L = x + ((K : ℝ) + 1) * L := by
            push_cast; ring
          have harg2 : x + (((-(↑(K + 1) : ℤ)) : ℤ) : ℝ) * L = x - L - (K : ℝ) * L := by
            push_cast; ring
          rw [hz1, hz2, harg1, harg2]
          ring
      change 2 * (∑ m ∈ Finset.range (2 * N), (-1 : ℝ) ^ m * φ (x + ((m : ℝ) + 1) * L)) +
        2 * (∑ m ∈ Finset.range (2 * N), (-1 : ℝ) ^ m * φ (x - L - (m : ℝ) * L)) ≤ 2 * φ x
      linarith
    · -- Case 3: L / 2 ≤ x (so -L / 2 ≤ x - L as well)
      push Not at hx2
      have hxl : -L / 2 ≤ x - L := by linarith
      simp only [not_lt.mpr hx1, not_lt.mpr hxl, ↓reduceIte]
      rw [← mul_add]
      have hrew : (∑ m ∈ Finset.range (2 * N), (-1 : ℝ) ^ m * φ (x - L + ((m : ℝ) + 1) * L)) =
          ∑ m ∈ Finset.range (2 * N), (-1 : ℝ) ^ m * φ (x + (m : ℝ) * L) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        congr 2; ring
      change 2 * ((∑ m ∈ Finset.range (2 * N), (-1 : ℝ) ^ m * φ (x + ((m : ℝ) + 1) * L)) +
        (∑ m ∈ Finset.range (2 * N), (-1 : ℝ) ^ m * φ (x - L + ((m : ℝ) + 1) * L))) ≤ 2 * φ x
      rw [hrew, add_comm]
      have hrew2 : (∑ m ∈ Finset.range (2 * N), (-1 : ℝ) ^ m * φ (x + ((m : ℝ) + 1) * L)) =
          ∑ m ∈ Finset.range (2 * N), (-1 : ℝ) ^ m * φ (x + ((m + 1 : ℕ) : ℝ) * L) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        congr 2; push_cast; ring
      rw [hrew2, htelesc (fun m ↦ φ (x + (m : ℝ) * L))]
      simp only [Nat.cast_zero, zero_mul, add_zero]
      linarith [gaussianPDFReal_nonneg 0 vX (x + ((2 * N : ℕ) : ℝ) * L)]

private lemma integral_altWeightFin (N : ℕ) {σ L : ℝ} (hσ : 0 < σ) (hL : 0 < L) :
    ∫ x, altWeightFin N σ L x = alternatingPairingMassFin N σ L := by
  set vX : ℝ≥0 := .mk (σ ^ 2) (sq_nonneg σ)
  set φ : ℝ → ℝ := gaussianPDFReal 0 vX
  have hint_p : Integrable (altWeightFin N σ L) volume := by
    refine ((integrable_gaussianPDFReal 0 vX).const_mul 2).mono'
      (measurable_altWeightFin N σ L).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (altWeightFin_nonneg N hσ hL x)]
    linarith [altWeightFin_budget N hσ hL x, altWeightFin_nonneg N hσ hL (x - L)]
  rw [← integral_add_compl measurableSet_Iio (s := Set.Iio (-L / 2)) hint_p]
  have hleft : ∫ x in Set.Iio (-L / 2), altWeightFin N σ L x =
      2 * ∑ m ∈ Finset.range (2 * N),
        (-1 : ℝ) ^ m * stdNormalTail ((2 * (m : ℝ) + 1) * L / (2 * σ)) := by
    have hcongr : ∫ x in Set.Iio (-L / 2), altWeightFin N σ L x =
        ∫ x in Set.Iio (-L / 2), 2 * ∑ m ∈ Finset.range (2 * N),
          (-1 : ℝ) ^ m * φ (x - (m : ℝ) * L) :=
      setIntegral_congr_fun measurableSet_Iio fun x hx ↦ by
        have hx' : x < -L / 2 := hx
        simp [altWeightFin, hx', φ, vX]
    rw [hcongr, integral_const_mul, integral_finsetSum _ fun m _ ↦
      ((integrable_gaussianPDFReal 0 vX).comp_sub_right _).const_mul _ |>.integrableOn]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [integral_const_mul]
    congr 1
    rw [← integral_indicator measurableSet_Iio,
      ← integral_add_right_eq_self (μ := volume)
        (fun x : ℝ ↦ (Set.Iio (-L / 2)).indicator (fun y ↦ φ (y - (m : ℝ) * L)) x)
        ((m : ℝ) * L)]
    have hrew : (fun x : ℝ ↦ (Set.Iio (-L / 2)).indicator
        (fun y ↦ φ (y - (m : ℝ) * L)) (x + (m : ℝ) * L)) =
        (Set.Iio (-L / 2 - (m : ℝ) * L)).indicator φ := by
      ext x
      have hiff : x + (m : ℝ) * L < -L / 2 ↔ x < -L / 2 - (m : ℝ) * L := by
        constructor <;> intro h <;> linarith
      by_cases hx : x < -L / 2 - (m : ℝ) * L
      · simp [Set.indicator, hx, hiff.mpr hx]
      · simp [Set.indicator, hx, mt hiff.mp hx]
    rw [hrew, integral_indicator measurableSet_Iio,
      Measure.restrict_congr_set Iio_ae_eq_Iic,
      integral_Iic_gaussianPDFReal_zero hσ (-L / 2 - (m : ℝ) * L)]
    congr 1; ring
  have hright : ∫ x in (Set.Iio (-L / 2))ᶜ, altWeightFin N σ L x =
      2 * ∑ m ∈ Finset.range (2 * N),
        (-1 : ℝ) ^ m * stdNormalTail ((2 * (m : ℝ) + 1) * L / (2 * σ)) := by
    rw [Set.compl_Iio]
    have hcongr : ∫ x in Set.Ici (-L / 2), altWeightFin N σ L x =
        ∫ x in Set.Ici (-L / 2), 2 * ∑ m ∈ Finset.range (2 * N),
          (-1 : ℝ) ^ m * φ (x + ((m : ℝ) + 1) * L) :=
      setIntegral_congr_fun measurableSet_Ici fun x hx ↦ by
        simp [altWeightFin, not_lt.mpr hx, φ, vX]
    rw [hcongr, integral_const_mul, integral_finsetSum _ fun m _ ↦
      ((integrable_gaussianPDFReal 0 vX).comp_add_right _).const_mul _ |>.integrableOn]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [integral_const_mul]
    congr 1
    rw [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm, ← integral_indicator measurableSet_Ioi,
      ← integral_sub_right_eq_self (μ := volume)
        (fun x : ℝ ↦ (Set.Ioi (-L / 2)).indicator (fun y ↦ φ (y + ((m : ℝ) + 1) * L)) x)
        (((m : ℝ) + 1) * L)]
    have hrew : (fun x : ℝ ↦ (Set.Ioi (-L / 2)).indicator
        (fun y ↦ φ (y + ((m : ℝ) + 1) * L)) (x - ((m : ℝ) + 1) * L)) =
        (Set.Ioi (-L / 2 + ((m : ℝ) + 1) * L)).indicator φ := by
      ext x
      have hiff : -L / 2 < x - ((m : ℝ) + 1) * L ↔ -L / 2 + ((m : ℝ) + 1) * L < x := by
        constructor <;> intro h <;> linarith
      by_cases hx : -L / 2 + ((m : ℝ) + 1) * L < x
      · simp [Set.indicator, hx, hiff.mpr hx]
      · simp [Set.indicator, hx, mt hiff.mp hx]
    rw [hrew, integral_indicator measurableSet_Ioi,
      integral_Ioi_gaussianPDFReal_zero hσ (-L / 2 + ((m : ℝ) + 1) * L)]
    congr 1; ring
  rw [hleft, hright, alternatingPairingMassFin]
  ring

@[simp]
lemma alternatingPairingMassFin_zero_left (σ L : ℝ) :
    alternatingPairingMassFin 0 σ L = 0 := by
  simp [alternatingPairingMassFin]

@[simp]
lemma alternatingPairingMassFin_zero_right (N : ℕ) (σ : ℝ) :
    alternatingPairingMassFin N σ 0 = 0 := by
  unfold alternatingPairingMassFin
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 2 by ring, Finset.sum_range_succ, Finset.sum_range_succ]
    have heven : (-1 : ℝ) ^ (2 * N) = 1 := by rw [pow_mul]; norm_num
    have hodd : (-1 : ℝ) ^ (2 * N + 1) = -1 := by rw [pow_succ, heven]; norm_num
    simp only [mul_zero, zero_div, heven, hodd, one_mul, neg_one_mul] at ih ⊢
    linarith

/-- **Alternating Translation-Pairing Theorem (Finite Even Truncation `K = 2N`):**
for ALL `N : ℕ`, `k : ℝ`, `σ > 0`, and `L ≥ 0` (no monotonicity, symmetry, DP table, or
quadrature needed):
`alternatingPairingMassFin N σ L * twoPointVal k (L / 2) ≤ optimalCost k σ`. -/
theorem alternatingTranslationPairing_fin_le_optimalCost (N : ℕ) (k : ℝ)
    {σ L : ℝ} (hσ : 0 < σ) (hL : 0 ≤ L) :
    alternatingPairingMassFin N σ L * twoPointVal k (L / 2) ≤ optimalCost k σ := by
  rcases hL.eq_or_lt with rfl | hLpos
  · simp [optimalCost_nonneg]
  · have h := translationPairing_le_optimalCost k hσ.ne' hL
      (measurable_altWeightFin N σ L)
      (altWeightFin_nonneg N hσ hLpos)
      (altWeightFin_budget N hσ hLpos)
    rwa [integral_altWeightFin N hσ hLpos] at h

/-- Nonnegativity of `alternatingPairingMassFin` for all `σ > 0` and `L ≥ 0`. -/
lemma alternatingPairingMassFin_nonneg (N : ℕ) {σ L : ℝ} (hσ : 0 < σ) (hL : 0 ≤ L) :
    0 ≤ alternatingPairingMassFin N σ L := by
  rcases hL.eq_or_lt with rfl | hLpos
  · simp
  · rw [← integral_altWeightFin N hσ hLpos]
    exact integral_nonneg (altWeightFin_nonneg N hσ hLpos)

/-- Normalization sanity bound: `alternatingPairingMassFin N σ L ≤ 1` for all `N, σ > 0, L ≥ 0`. -/
lemma alternatingPairingMassFin_le_one (N : ℕ) {σ L : ℝ} (hσ : 0 < σ) (hL : 0 ≤ L) :
    alternatingPairingMassFin N σ L ≤ 1 := by
  rcases hL.eq_or_lt with rfl | hLpos
  · simp
  · set vX : ℝ≥0 := .mk (σ ^ 2) (sq_nonneg σ)
    have hvX : vX ≠ 0 := by
      intro h
      have : σ ^ 2 = 0 := congr_arg NNReal.toReal h
      linarith [sq_pos_of_pos hσ]
    have hint_p : Integrable (altWeightFin N σ L) volume := by
      refine ((integrable_gaussianPDFReal 0 vX).const_mul 2).mono'
        (measurable_altWeightFin N σ L).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (altWeightFin_nonneg N hσ hLpos x)]
      linarith [altWeightFin_budget N hσ hLpos x, altWeightFin_nonneg N hσ hLpos (x - L)]
    have hint_ps : Integrable (fun x : ℝ ↦ altWeightFin N σ L (x - L)) volume :=
      hint_p.comp_sub_right L
    have hle : ∫ x, (altWeightFin N σ L x + altWeightFin N σ L (x - L)) ≤
        ∫ x, 2 * gaussianPDFReal 0 vX x :=
      integral_mono (hint_p.add hint_ps) ((integrable_gaussianPDFReal 0 vX).const_mul 2)
        (altWeightFin_budget N hσ hLpos)
    rw [integral_add hint_p hint_ps, integral_sub_right_eq_self (altWeightFin N σ L) L,
      integral_const_mul, integral_gaussianPDFReal_eq_one 0 hvX, mul_one,
      integral_altWeightFin N hσ hLpos] at hle
    linarith

/-- Monotonicity of even-truncation masses: adding each even/odd pair `(2N, 2N + 1)` increases
(or preserves) `alternatingPairingMassFin`. -/
lemma alternatingPairingMassFin_monotone {σ L : ℝ} (hσ : 0 < σ) (hL : 0 ≤ L) :
    Monotone (fun N : ℕ ↦ alternatingPairingMassFin N σ L) := by
  refine monotone_nat_of_le_succ fun N ↦ ?_
  rw [alternatingPairingMassFin_eq_sum_intervalIntegral N hσ hL,
    alternatingPairingMassFin_eq_sum_intervalIntegral (N + 1) hσ hL,
    Finset.sum_range_succ, mul_add]
  have hab : (4 * (N : ℝ) + 1) * L / (2 * σ) ≤ (4 * (N : ℝ) + 3) * L / (2 * σ) := by
    rw [div_le_div_iff_of_pos_right (by positivity)]
    nlinarith
  have hint_nn : 0 ≤ ∫ t in ((4 * (N : ℝ) + 1) * L / (2 * σ))..((4 * (N : ℝ) + 3) * L / (2 * σ)),
      gaussianPDFReal 0 1 t :=
    intervalIntegral.integral_nonneg hab fun t _ ↦ gaussianPDFReal_nonneg 0 1 t
  linarith

/-- Elementary-MMSE specialization of `alternatingTranslationPairing_fin_le_optimalCost`. -/
theorem alternatingTranslationPairing_fin_elem_le_optimalCost (N : ℕ) (k : ℝ)
    {σ L : ℝ} (hσ : 0 < σ) (hL : 0 ≤ L) :
    alternatingPairingMassFin N σ L * twoPointElemVal k (L / 2) ≤ optimalCost k σ :=
  (mul_le_mul_of_nonneg_left (twoPointElemVal_le_twoPointVal k (L / 2))
    (alternatingPairingMassFin_nonneg N hσ hL)).trans
    (alternatingTranslationPairing_fin_le_optimalCost N k hσ hL)

/-- Summability of the alternating normal-tail series defining `alternatingPairingMass`. -/
lemma summable_alternatingPairingMass_term {σ L : ℝ} (hσ : 0 < σ) (hL : 0 < L) :
    Summable (fun m : ℕ ↦ (-1 : ℝ) ^ m * stdNormalTail ((2 * (m : ℝ) + 1) * L / (2 * σ))) := by
  set c : ℝ := L / (2 * σ)
  have hc : 0 < c := by dsimp only [c]; positivity
  have hbound : ∀ m : ℕ,
      ‖(-1 : ℝ) ^ m * stdNormalTail ((2 * (m : ℝ) + 1) * L / (2 * σ))‖ ≤
        (√(2 * π) * c)⁻¹ * rexp (-(c ^ 2 / 2) * (m : ℝ)) := by
    intro m
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (stdNormalTail_nonneg _)]
    have hz_pos : 0 < (2 * (m : ℝ) + 1) * L / (2 * σ) := by positivity
    have hz_eq : (2 * (m : ℝ) + 1) * L / (2 * σ) = (2 * (m : ℝ) + 1) * c := by
      dsimp only [c]; ring
    have hmills := stdNormalTail_le_mills hz_pos
    rw [hz_eq] at hmills
    have h1 : (√(2 * π) * ((2 * (m : ℝ) + 1) * c))⁻¹ ≤ (√(2 * π) * c)⁻¹ := by
      refine inv_anti₀ (by positivity) ?_
      have hge1 : (1 : ℝ) ≤ 2 * (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hpos : 0 < √(2 * π) * c := by positivity
      nlinarith
    have h2 : rexp (-((2 * (m : ℝ) + 1) * c) ^ 2 / 2) ≤ rexp (-(c ^ 2 / 2) * (m : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have hsq : (m : ℝ) ≤ (2 * (m : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
      nlinarith [sq_nonneg c]
    rw [hz_eq]
    exact hmills.trans (mul_le_mul h1 h2 (Real.exp_nonneg _) (by positivity))
  have hgeom : Summable (fun m : ℕ ↦ (√(2 * π) * c)⁻¹ * (rexp (-(c ^ 2 / 2))) ^ m) :=
    (summable_geometric_of_lt_one (Real.exp_nonneg _)
      (Real.exp_lt_one_iff.mpr (by linarith [sq_pos_of_pos hc]))).mul_left _
  refine hgeom.of_norm_bounded fun m ↦ ?_
  simpa only [← Real.exp_nat_mul, mul_comm (m : ℝ)] using hbound m

/-- Convergence of the finite even-truncation masses to the full Jacobi-theta alternating mass. -/
lemma tendsto_alternatingPairingMassFin {σ L : ℝ} (hσ : 0 < σ) (hL : 0 < L) :
    Tendsto (fun N : ℕ ↦ alternatingPairingMassFin N σ L) atTop
      (𝓝 (alternatingPairingMass σ L)) := by
  unfold alternatingPairingMassFin alternatingPairingMass
  have hsum := (summable_alternatingPairingMass_term hσ hL).hasSum.tendsto_sum_nat
  have hsub : Tendsto (fun N : ℕ ↦ 2 * N) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩
  exact (hsum.comp hsub).const_mul 4

/-- Every finite even-truncation mass is a lower bound on the full Jacobi-theta alternating mass. -/
lemma alternatingPairingMassFin_le_alternatingPairingMass (N : ℕ) {σ L : ℝ}
    (hσ : 0 < σ) (hL : 0 < L) :
    alternatingPairingMassFin N σ L ≤ alternatingPairingMass σ L :=
  ge_of_tendsto (tendsto_alternatingPairingMassFin hσ hL)
    (eventually_atTop.mpr ⟨N, fun _ hNM ↦ alternatingPairingMassFin_monotone hσ hL.le hNM⟩)

lemma alternatingPairingMass_nonneg {σ L : ℝ} (hσ : 0 < σ) (hL : 0 < L) :
    0 ≤ alternatingPairingMass σ L :=
  (alternatingPairingMassFin_nonneg 0 hσ hL.le).trans
    (alternatingPairingMassFin_le_alternatingPairingMass 0 hσ hL)

lemma alternatingPairingMass_le_one {σ L : ℝ} (hσ : 0 < σ) (hL : 0 < L) :
    alternatingPairingMass σ L ≤ 1 :=
  le_of_tendsto (tendsto_alternatingPairingMassFin hσ hL)
    (Eventually.of_forall fun N ↦ alternatingPairingMassFin_le_one N hσ hL.le)

/-- **Full Alternating Translation-Pairing Theorem (Jacobi-Theta Infinite Series):**
for ALL `k : ℝ`, `σ > 0`, and `L > 0`:
`4 (∑' m : ℕ, (-1)^m Φ(-(2m + 1) L / (2 σ))) * twoPointVal k (L / 2) ≤ optimalCost k σ`. -/
theorem alternatingTranslationPairing_le_optimalCost (k : ℝ)
    {σ L : ℝ} (hσ : 0 < σ) (hL : 0 < L) :
    alternatingPairingMass σ L * twoPointVal k (L / 2) ≤ optimalCost k σ := by
  have htend : Tendsto (fun N : ℕ ↦ alternatingPairingMassFin N σ L * twoPointVal k (L / 2))
      atTop (𝓝 (alternatingPairingMass σ L * twoPointVal k (L / 2))) :=
    (tendsto_alternatingPairingMassFin hσ hL).mul_const _
  exact le_of_tendsto htend
    (Eventually.of_forall fun N ↦ alternatingTranslationPairing_fin_le_optimalCost N k hσ hL.le)

/-- Elementary-MMSE specialization of the full Alternating Translation-Pairing Theorem. -/
theorem alternatingTranslationPairing_elem_le_optimalCost (k : ℝ)
    {σ L : ℝ} (hσ : 0 < σ) (hL : 0 < L) :
    alternatingPairingMass σ L * twoPointElemVal k (L / 2) ≤ optimalCost k σ := by
  have htend : Tendsto (fun N : ℕ ↦ alternatingPairingMassFin N σ L * twoPointElemVal k (L / 2))
      atTop (𝓝 (alternatingPairingMass σ L * twoPointElemVal k (L / 2))) :=
    (tendsto_alternatingPairingMassFin hσ hL).mul_const _
  exact le_of_tendsto htend
    (Eventually.of_forall fun N ↦
      alternatingTranslationPairing_fin_elem_le_optimalCost N k hσ hL.le)

/-! ### Part 5b: Optimality of Alternating Packing and Closed-Form Mass Bound -/

/-- Interval integral of the centered Gaussian PDF `φ_σ` expressed via `stdNormalTail`. -/
private lemma intervalIntegral_gaussianPDFReal_zero {σ a b : ℝ} (hσ : 0 < σ) (hab : a ≤ b) :
    ∫ x in a..b, gaussianPDFReal 0 (.mk (σ ^ 2) (sq_nonneg σ)) x =
      stdNormalTail (a / σ) - stdNormalTail (b / σ) := by
  set vX : ℝ≥0 := .mk (σ ^ 2) (sq_nonneg σ)
  have hint : Integrable (gaussianPDFReal 0 vX) volume := integrable_gaussianPDFReal 0 vX
  rw [intervalIntegral.integral_of_le hab]
  have hsplit : Set.Ioi a = Set.Ioc a b ∪ Set.Ioi b := by
    ext x
    simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hax
      by_cases hxb : x ≤ b
      · exact Or.inl ⟨hax, hxb⟩
      · exact Or.inr (lt_of_not_ge hxb)
    · rintro (⟨hax, _⟩ | hbx)
      · exact hax
      · linarith
  have hdisj : Disjoint (Set.Ioc a b) (Set.Ioi b) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt_of_ge hx1.2 hx2
  have hadd : ∫ x in Set.Ioi a, gaussianPDFReal 0 vX x =
      (∫ x in Set.Ioc a b, gaussianPDFReal 0 vX x) +
        ∫ x in Set.Ioi b, gaussianPDFReal 0 vX x := by
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioi hint.integrableOn hint.integrableOn]
  rw [integral_Ioi_gaussianPDFReal_zero hσ a, integral_Ioi_gaussianPDFReal_zero hσ b] at hadd
  linarith

/-- Symmetry of interval integrals of the centered Gaussian PDF `φ_σ`:
`∫_{-b}^{-a} φ_σ(x) dx = ∫_a^b φ_σ(x) dx`. -/
private lemma intervalIntegral_gaussianPDFReal_zero_neg {σ a b : ℝ} (hσ : 0 < σ) (hab : a ≤ b) :
    ∫ x in (-b)..(-a), gaussianPDFReal 0 (.mk (σ ^ 2) (sq_nonneg σ)) x =
      stdNormalTail (a / σ) - stdNormalTail (b / σ) := by
  have heven : ∀ x : ℝ,
      gaussianPDFReal 0 (.mk (σ ^ 2) (sq_nonneg σ)) (-x) =
        gaussianPDFReal 0 (.mk (σ ^ 2) (sq_nonneg σ)) x := by
    intro x
    simp only [gaussianPDFReal, NNReal.coe_mk, sub_zero, neg_sq]
  have hcomp := intervalIntegral.integral_comp_neg
    (f := gaussianPDFReal 0 (.mk (σ ^ 2) (sq_nonneg σ))) (a := a) (b := b)
  simp_rw [heven] at hcomp
  rw [← hcomp, intervalIntegral_gaussianPDFReal_zero hσ hab]

/-- Infinite alternating shift-packing weight `p_∞` on `ℝ`:
- `p_∞(x) = 2 ∑' m : ℕ, (-1)^m φ_σ(x - m L)` for `x < -L / 2`,
- `p_∞(x) = 2 ∑' m : ℕ, (-1)^m φ_σ(x + (m + 1) L)` for `x ≥ -L / 2`.

This is the pointwise limit of the finite even truncations `altWeightFin N σ L` and attains the
exact maximum packing mass `alternatingPairingMass σ L` among all admissible shift-`L` weights. -/
noncomputable def alternatingWeight (σ L x : ℝ) : ℝ :=
  if x < -L / 2 then
    2 * ∑' m : ℕ,
      (-1 : ℝ) ^ m * gaussianPDFReal 0 (.mk (σ ^ 2) (sq_nonneg σ)) (x - (m : ℝ) * L)
  else
    2 * ∑' m : ℕ,
      (-1 : ℝ) ^ m * gaussianPDFReal 0 (.mk (σ ^ 2) (sq_nonneg σ)) (x + ((m : ℝ) + 1) * L)

private lemma tendsto_altWeightFin {σ L : ℝ} (hσ : 0 < σ) (hL : 0 < L) (x : ℝ) :
    Tendsto (fun N : ℕ ↦ altWeightFin N σ L x) atTop (𝓝 (alternatingWeight σ L x)) := by
  set vX : ℝ≥0 := .mk (σ ^ 2) (sq_nonneg σ)
  set φ : ℝ → ℝ := gaussianPDFReal 0 vX
  set α : ℝ := L ^ 2 / (2 * σ ^ 2)
  set s : ℝ := x / L
  have hα : 0 < α := by dsimp only [α]; positivity
  set f : ℤ → ℝ := fun n ↦ (-1 : ℝ) ^ n * φ (x + n * L)
  have hf_sum : Summable f := by
    have hfac : f = fun n : ℤ ↦
        (√(2 * π * σ ^ 2))⁻¹ * ((-1 : ℝ) ^ n * rexp (-α * ((n : ℝ) + s) ^ 2)) := by
      ext n
      simp only [f, φ, gaussianPDFReal, vX, NNReal.coe_mk, sub_zero]
      have hexp : -(x + n * L) ^ 2 / (2 * σ ^ 2) = -α * ((n : ℝ) + s) ^ 2 := by
        dsimp only [α, s]; field_simp [hL.ne', hσ.ne']; ring
      rw [hexp]; ring
    rw [hfac]
    exact (summable_alt_exp_neg_mul_add_sq hα s).mul_left _
  have hsub : Tendsto (fun N : ℕ ↦ 2 * N) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩
  unfold altWeightFin alternatingWeight
  by_cases hx : x < -L / 2
  · simp only [hx, ↓reduceIte]
    have hleft_sum : Summable (fun m : ℕ ↦ (-1 : ℝ) ^ m * φ (x - (m : ℝ) * L)) := by
      have hcomp : Summable (fun m : ℕ ↦ f (-(m : ℤ))) :=
        hf_sum.comp_injective fun a b h ↦ by omega
      refine hcomp.congr fun m ↦ ?_
      simp only [f, neg_one_zpow_neg, zpow_natCast, Int.cast_neg, Int.cast_natCast]
      congr 2; ring
    exact ((hleft_sum.hasSum.tendsto_sum_nat).comp hsub).const_mul 2
  · simp only [hx, ↓reduceIte]
    have hright_sum : Summable (fun m : ℕ ↦ (-1 : ℝ) ^ m * φ (x + ((m : ℝ) + 1) * L)) := by
      have hcomp : Summable (fun m : ℕ ↦ -f ((m + 1 : ℕ) : ℤ)) :=
        (hf_sum.comp_injective fun a b h ↦ by omega).neg
      refine hcomp.congr fun m ↦ ?_
      simp only [f, zpow_natCast, pow_succ, Int.cast_natCast]
      have harg : x + ((m + 1 : ℕ) : ℝ) * L = x + ((m : ℝ) + 1) * L := by push_cast; ring
      rw [harg]; ring
    exact ((hright_sum.hasSum.tendsto_sum_nat).comp hsub).const_mul 2

/-- Measurability of the infinite alternating shift-packing weight `p_∞`. -/
lemma measurable_alternatingWeight {σ L : ℝ} (hσ : 0 < σ) (hL : 0 < L) :
    Measurable (alternatingWeight σ L) :=
  measurable_of_tendsto_metrizable (fun N ↦ measurable_altWeightFin N σ L)
    (tendsto_pi_nhds.mpr (tendsto_altWeightFin hσ hL))

/-- Nonnegativity of the infinite alternating shift-packing weight `p_∞`. -/
lemma alternatingWeight_nonneg {σ L : ℝ} (hσ : 0 < σ) (hL : 0 < L) (x : ℝ) :
    0 ≤ alternatingWeight σ L x :=
  ge_of_tendsto' (tendsto_altWeightFin hσ hL x) fun N ↦ altWeightFin_nonneg N hσ hL x

/-- Shift-packing budget admissibility of the infinite alternating weight `p_∞`:
`p_∞(x) + p_∞(x - L) ≤ 2 φ_σ(x)` everywhere on `ℝ`. -/
lemma alternatingWeight_budget {σ L : ℝ} (hσ : 0 < σ) (hL : 0 < L) (x : ℝ) :
    alternatingWeight σ L x + alternatingWeight σ L (x - L) ≤
      2 * gaussianPDFReal 0 (.mk (σ ^ 2) (sq_nonneg σ)) x :=
  le_of_tendsto' ((tendsto_altWeightFin hσ hL x).add (tendsto_altWeightFin hσ hL (x - L)))
    fun N ↦ altWeightFin_budget N hσ hL x

/-- **Exact Attainment of Maximum Packing Mass:** the admissible infinite alternating weight
`p_∞ = alternatingWeight σ L` has total integral `∫ x, p_∞(x) = M_∞(σ, L)`. -/
theorem integral_alternatingWeight {σ L : ℝ} (hσ : 0 < σ) (hL : 0 < L) :
    ∫ x, alternatingWeight σ L x = alternatingPairingMass σ L := by
  set vX : ℝ≥0 := .mk (σ ^ 2) (sq_nonneg σ)
  set φ : ℝ → ℝ := gaussianPDFReal 0 vX
  have htend_int : Tendsto (fun N : ℕ ↦ ∫ x, altWeightFin N σ L x) atTop
      (𝓝 (∫ x, alternatingWeight σ L x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ 2 * φ x)
      (fun N ↦ (measurable_altWeightFin N σ L).aestronglyMeasurable)
      ((integrable_gaussianPDFReal 0 vX).const_mul 2)
      (fun N ↦ ae_of_all _ fun x ↦ ?_)
      (ae_of_all _ (tendsto_altWeightFin hσ hL))
    rw [Real.norm_eq_abs, abs_of_nonneg (altWeightFin_nonneg N hσ hL x)]
    linarith [altWeightFin_budget N hσ hL x, altWeightFin_nonneg N hσ hL (x - L)]
  have htend_mass : Tendsto (fun N : ℕ ↦ ∫ x, altWeightFin N σ L x) atTop
      (𝓝 (alternatingPairingMass σ L)) := by
    simpa only [integral_altWeightFin _ hσ hL] using tendsto_alternatingPairingMassFin hσ hL
  exact tendsto_nhds_unique htend_int htend_mass

/-- **Optimality of Alternating Translation-Pairing:** every admissible shift-packing weight
`p : ℝ → [0, ∞)` satisfying `p(x) + p(x - L) ≤ 2 φ_σ(x)` everywhere has total mass at most
`M_∞(σ, L)`. Together with `measurable_alternatingWeight`, `alternatingWeight_nonneg`,
`alternatingWeight_budget`, and `integral_alternatingWeight`, this proves that `alternatingWeight`
attains the exact maximum packing mass among all admissible shift-`L` weights. -/
theorem integral_le_alternatingPairingMass {σ L : ℝ} (hσ : 0 < σ) (hL : 0 < L)
    {p : ℝ → ℝ} (hp_meas : Measurable p) (hp_nonneg : ∀ x, 0 ≤ p x)
    (hp_budget : ∀ x, p x + p (x - L) ≤ 2 * gaussianPDFReal 0 (.mk (σ ^ 2) (sq_nonneg σ)) x) :
    ∫ x, p x ≤ alternatingPairingMass σ L := by
  set vX : ℝ≥0 := .mk (σ ^ 2) (sq_nonneg σ)
  set φ : ℝ → ℝ := gaussianPDFReal 0 vX
  have hp_int : Integrable p volume :=
    (translationPairing_integral_le_one hσ.ne' hp_meas hp_nonneg hp_budget).1
  -- On any pair of adjacent L-cells [c - L, c] ∪ [c, c + L], ∫_{c-L}^{c+L} p ≤ 2 ∫_c^{c+L} φ_σ
  have hcell : ∀ c : ℝ, ∫ x in (c - L)..(c + L), p x ≤ 2 * ∫ x in c..(c + L), φ x := by
    intro c
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hp_int.intervalIntegrable (a := c - L) (b := c))
      (hp_int.intervalIntegrable (a := c) (b := c + L))
    have hshift : ∫ x in (c - L)..c, p x = ∫ x in c..(c + L), p (x - L) := by
      rw [intervalIntegral.integral_comp_sub_right p L]
      congr 1
      ring
    rw [← hsplit, hshift,
      ← intervalIntegral.integral_add (hp_int.comp_sub_right L).intervalIntegrable
        hp_int.intervalIntegrable]
    have hmono : ∫ x in c..(c + L), (p (x - L) + p x) ≤ ∫ x in c..(c + L), (2 * φ x) := by
      refine intervalIntegral.integral_mono_on (by linarith)
        ((hp_int.comp_sub_right L).add hp_int).intervalIntegrable
        ((integrable_gaussianPDFReal 0 vX).const_mul 2).intervalIntegrable
        fun x _ ↦ by linarith [hp_budget x]
    rwa [intervalIntegral.integral_const_mul] at hmono
  -- By induction on N, ∫_{-(2N + 1/2)L}^{(2N - 1/2)L} p ≤ M_{2N}(σ, L)
  have hfin : ∀ N : ℕ,
      ∫ x in (-(2 * (N : ℝ) + 1 / 2) * L)..((2 * (N : ℝ) - 1 / 2) * L), p x ≤
        alternatingPairingMassFin N σ L := by
    intro N
    induction N with
    | zero =>
      simp [alternatingPairingMassFin]
    | succ N ih =>
      set aN : ℝ := -(2 * (N : ℝ) + 1 / 2) * L
      set bN : ℝ := (2 * (N : ℝ) - 1 / 2) * L
      set aS : ℝ := -(2 * ((N + 1 : ℕ) : ℝ) + 1 / 2) * L
      set bS : ℝ := (2 * ((N + 1 : ℕ) : ℝ) - 1 / 2) * L
      have haS_eq : aS = (-(2 * (N : ℝ) + 3 / 2) * L) - L := by
        dsimp only [aS]; push_cast; ring
      have haN_eq : aN = (-(2 * (N : ℝ) + 3 / 2) * L) + L := by
        dsimp only [aN]; ring
      have hbN_eq : bN = ((2 * (N : ℝ) + 1 / 2) * L) - L := by
        dsimp only [bN]; ring
      have hbS_eq : bS = ((2 * (N : ℝ) + 1 / 2) * L) + L := by
        dsimp only [bS]; push_cast; ring
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hp_int.intervalIntegrable (a := aS) (b := aN))
        (hp_int.intervalIntegrable (a := aN) (b := bN))
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hp_int.intervalIntegrable (a := aS) (b := bN))
        (hp_int.intervalIntegrable (a := bN) (b := bS))
      have hleft : ∫ x in aS..aN, p x ≤
          2 * (stdNormalTail ((4 * (N : ℝ) + 1) * L / (2 * σ)) -
            stdNormalTail ((4 * (N : ℝ) + 3) * L / (2 * σ))) := by
        rw [haS_eq, haN_eq]
        refine (hcell (-(2 * (N : ℝ) + 3 / 2) * L)).trans_eq ?_
        have heq_int : ∫ x in (-(2 * (N : ℝ) + 3 / 2) * L)..(-(2 * (N : ℝ) + 3 / 2) * L + L), φ x =
            ∫ x in (-((4 * (N : ℝ) + 3) * L / 2))..(-((4 * (N : ℝ) + 1) * L / 2)), φ x := by
          congr 1 <;> ring
        rw [heq_int, intervalIntegral_gaussianPDFReal_zero_neg hσ (by nlinarith)]
        congr 1; congr 1 <;> congr 1 <;> ring
      have hright : ∫ x in bN..bS, p x ≤
          2 * (stdNormalTail ((4 * (N : ℝ) + 1) * L / (2 * σ)) -
            stdNormalTail ((4 * (N : ℝ) + 3) * L / (2 * σ))) := by
        rw [hbN_eq, hbS_eq]
        refine (hcell ((2 * (N : ℝ) + 1 / 2) * L)).trans_eq ?_
        have heq_int : ∫ x in ((2 * (N : ℝ) + 1 / 2) * L)..((2 * (N : ℝ) + 1 / 2) * L + L), φ x =
            ∫ x in ((4 * (N : ℝ) + 1) * L / 2)..((4 * (N : ℝ) + 3) * L / 2), φ x := by
          congr 1 <;> ring
        rw [heq_int, intervalIntegral_gaussianPDFReal_zero hσ (by nlinarith)]
        congr 1; congr 1 <;> congr 1 <;> ring
      have hmass_step : alternatingPairingMassFin (N + 1) σ L =
          alternatingPairingMassFin N σ L +
            4 * (stdNormalTail ((4 * (N : ℝ) + 1) * L / (2 * σ)) -
              stdNormalTail ((4 * (N : ℝ) + 3) * L / (2 * σ))) := by
        rw [alternatingPairingMassFin_eq_sum_intervalIntegral (N + 1) hσ hL.le,
          alternatingPairingMassFin_eq_sum_intervalIntegral N hσ hL.le,
          Finset.sum_range_succ, mul_add]
        have hab : (4 * (N : ℝ) + 1) * L / (2 * σ) ≤ (4 * (N : ℝ) + 3) * L / (2 * σ) := by
          rw [div_le_div_iff_of_pos_right (by positivity)]; nlinarith
        rw [← stdNormalTail_sub_eq_intervalIntegral hab]
      linarith
  -- Pass to the limit N → ∞ via dominated convergence
  have htend_lhs : Tendsto
      (fun N : ℕ ↦ ∫ x in (-(2 * (N : ℝ) + 1 / 2) * L)..((2 * (N : ℝ) - 1 / 2) * L), p x)
      atTop (𝓝 (∫ x, p x)) := by
    have hrew : ∀ N : ℕ,
        ∫ x in (-(2 * (N : ℝ) + 1 / 2) * L)..((2 * (N : ℝ) - 1 / 2) * L), p x =
          ∫ x, (Set.Ioc (-(2 * (N : ℝ) + 1 / 2) * L)
            ((2 * (N : ℝ) - 1 / 2) * L)).indicator p x := by
      intro N
      rw [intervalIntegral.integral_of_le (by nlinarith),
        integral_indicator measurableSet_Ioc]
    simp_rw [hrew]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖p x‖)
      (fun N ↦ (hp_meas.indicator measurableSet_Ioc).aestronglyMeasurable)
      hp_int.norm
      (fun N ↦ ae_of_all _ fun x ↦ norm_indicator_le_norm_self p x)
      (ae_of_all _ fun x ↦ ?_)
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((|x| / L + 1) / 2)
    refine eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩
    have hN' : (|x| / L + 1) / 2 < (N : ℝ) := hN₀.trans_le (Nat.cast_le.mpr hN)
    have h1 : -(2 * (N : ℝ) + 1 / 2) * L < x := by
      have : |x| < (2 * (N : ℝ) - 1) * L := by
        have hlt : |x| / L < 2 * (N : ℝ) - 1 := by linarith
        rwa [div_lt_iff₀ hL] at hlt
      linarith [(abs_le.mp (le_of_lt this)).1]
    have h2 : x ≤ (2 * (N : ℝ) - 1 / 2) * L := by
      have : |x| < (2 * (N : ℝ) - 1) * L := by
        have hlt : |x| / L < 2 * (N : ℝ) - 1 := by linarith
        rwa [div_lt_iff₀ hL] at hlt
      linarith [(abs_le.mp (le_of_lt this)).2]
    exact (Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨h1, h2⟩) p).symm
  exact le_of_tendsto_of_tendsto htend_lhs (tendsto_alternatingPairingMassFin hσ hL)
    (Eventually.of_forall hfin)

/-- Exact mass-defect identity: the unused prior mass `1 - M_∞(σ, L)` equals the central integral
of the alternating Gaussian lattice sum `Δ_∞(x)` over `[-L / 2, L / 2]`. -/
lemma one_sub_alternatingPairingMass_eq_integral {σ L : ℝ} (hσ : 0 < σ) (hL : 0 < L) :
    1 - alternatingPairingMass σ L =
      ∫ x in (-L / 2)..(L / 2),
        ∑' n : ℤ, (-1 : ℝ) ^ n *
          gaussianPDFReal 0 (.mk (σ ^ 2) (sq_nonneg σ)) (x + n * L) := by
  set vX : ℝ≥0 := .mk (σ ^ 2) (sq_nonneg σ)
  set φ : ℝ → ℝ := gaussianPDFReal 0 vX
  have hvX : vX ≠ 0 := by
    intro h
    have : σ ^ 2 = 0 := congr_arg NNReal.toReal h
    linarith [sq_pos_of_pos hσ]
  -- Finite identity by induction on N:
  -- ∫_{-L/2}^{L/2} Δ_{2N}(x) dx = ∫_{-(2N+1/2)L}^{(2N+1/2)L} φ_σ(u) du - M_{2N}(σ, L)
  have hfin_id : ∀ N : ℕ,
      ∫ x in (-L / 2)..(L / 2),
          ∑ n ∈ Finset.Icc (-(2 * N : ℤ)) (2 * N : ℤ), (-1 : ℝ) ^ n * φ (x + n * L) =
        (∫ u in (-(2 * (N : ℝ) + 1 / 2) * L)..((2 * (N : ℝ) + 1 / 2) * L), φ u) -
          alternatingPairingMassFin N σ L := by
    intro N
    have hshift_int : ∀ m : ℤ,
        ∫ x in (-L / 2)..(L / 2), φ (x + (m : ℝ) * L) =
          ∫ u in (((m : ℝ) - 1 / 2) * L)..(((m : ℝ) + 1 / 2) * L), φ u := by
      intro m
      have h := intervalIntegral.integral_comp_add_right φ ((m : ℝ) * L) (a := -L / 2) (b := L / 2)
      convert h using 2 <;> ring
    induction N with
    | zero =>
      simp only [Nat.cast_zero, mul_zero, zero_add, alternatingPairingMassFin_zero_left, sub_zero,
        neg_zero, Finset.Icc_self, Finset.sum_singleton, zpow_zero, Int.cast_zero, zero_mul,
        add_zero, one_mul]
      congr 1 <;> ring
    | succ N ih =>
      have hIcc : Finset.Icc (-(2 * (N + 1 : ℕ) : ℤ)) (2 * (N + 1 : ℕ) : ℤ) =
          insert ((2 * N + 2 : ℕ) : ℤ)
            (insert (-((2 * N + 2 : ℕ) : ℤ))
              (insert ((2 * N + 1 : ℕ) : ℤ)
                (insert (-((2 * N + 1 : ℕ) : ℤ))
                  (Finset.Icc (-(2 * N : ℤ)) (2 * N : ℤ))))) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot1 : ((2 * N + 2 : ℕ) : ℤ) ∉
          insert (-((2 * N + 2 : ℕ) : ℤ))
            (insert ((2 * N + 1 : ℕ) : ℤ)
              (insert (-((2 * N + 1 : ℕ) : ℤ))
                (Finset.Icc (-(2 * N : ℤ)) (2 * N : ℤ)))) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hnot2 : -((2 * N + 2 : ℕ) : ℤ) ∉
          insert ((2 * N + 1 : ℕ) : ℤ)
            (insert (-((2 * N + 1 : ℕ) : ℤ))
              (Finset.Icc (-(2 * N : ℤ)) (2 * N : ℤ))) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hnot3 : ((2 * N + 1 : ℕ) : ℤ) ∉
          insert (-((2 * N + 1 : ℕ) : ℤ))
            (Finset.Icc (-(2 * N : ℤ)) (2 * N : ℤ)) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hnot4 : -((2 * N + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(2 * N : ℤ)) (2 * N : ℤ) := by
        simp only [Finset.mem_Icc]; omega
      have hint_term : ∀ m : ℤ, IntervalIntegrable (fun x ↦ (-1 : ℝ) ^ m * φ (x + m * L))
          volume (-L / 2) (L / 2) := fun m ↦
        (((integrable_gaussianPDFReal 0 vX).comp_add_right _).const_mul _).intervalIntegrable
      have hstep_sum : ∀ x : ℝ,
          ∑ n ∈ Finset.Icc (-(2 * (N + 1 : ℕ) : ℤ)) (2 * (N + 1 : ℕ) : ℤ),
              (-1 : ℝ) ^ n * φ (x + n * L) =
            (φ (x + ((2 * N + 2 : ℕ) : ℤ) * L) + φ (x + (-((2 * N + 2 : ℕ) : ℤ)) * L) -
              φ (x + ((2 * N + 1 : ℕ) : ℤ) * L) - φ (x + (-((2 * N + 1 : ℕ) : ℤ)) * L)) +
            ∑ n ∈ Finset.Icc (-(2 * N : ℤ)) (2 * N : ℤ), (-1 : ℝ) ^ n * φ (x + n * L) := by
        intro x
        rw [hIcc, Finset.sum_insert hnot1, Finset.sum_insert hnot2,
          Finset.sum_insert hnot3, Finset.sum_insert hnot4]
        have he1 : (-1 : ℝ) ^ (((2 * N + 2 : ℕ) : ℤ)) = 1 := by
          rw [zpow_natCast, show 2 * N + 2 = 2 * (N + 1) by ring, pow_mul]; norm_num
        have he2 : (-1 : ℝ) ^ (-((2 * N + 2 : ℕ) : ℤ)) = 1 := by
          rw [neg_one_zpow_neg, he1]
        have ho1 : (-1 : ℝ) ^ (((2 * N + 1 : ℕ) : ℤ)) = -1 := by
          rw [zpow_natCast, pow_succ, pow_mul]; norm_num
        have ho2 : (-1 : ℝ) ^ (-((2 * N + 1 : ℕ) : ℤ)) = -1 := by
          rw [neg_one_zpow_neg, ho1]
        rw [he1, he2, ho1, ho2]
        simp only [Int.cast_neg]
        ring
      simp_rw [hstep_sum]
      have hint_old : IntervalIntegrable
          (fun x ↦ ∑ n ∈ Finset.Icc (-(2 * N : ℤ)) (2 * N : ℤ), (-1 : ℝ) ^ n * φ (x + n * L))
          volume (-L / 2) (L / 2) := by
        convert IntervalIntegrable.sum (Finset.Icc (-(2 * N : ℤ)) (2 * N : ℤ))
          fun m _ ↦ hint_term m using 1
        ext x; simp
      have hint_p : ∀ c : ℝ, IntervalIntegrable (fun x ↦ φ (x + c)) volume (-L / 2) (L / 2) :=
        fun c ↦ ((integrable_gaussianPDFReal 0 vX).comp_add_right c).intervalIntegrable
      have hshift_r : ∀ c : ℝ,
          ∫ x in (-L / 2)..(L / 2), φ (x + c) =
            ∫ u in (-L / 2 + c)..(L / 2 + c), φ u :=
        fun c ↦ intervalIntegral.integral_comp_add_right φ c (a := -L / 2) (b := L / 2)
      rw [intervalIntegral.integral_add
            (((hint_p _).add (hint_p _)).sub (hint_p _) |>.sub (hint_p _)) hint_old,
          intervalIntegral.integral_sub (((hint_p _).add (hint_p _)).sub (hint_p _)) (hint_p _),
          intervalIntegral.integral_sub ((hint_p _).add (hint_p _)) (hint_p _),
          intervalIntegral.integral_add (hint_p _) (hint_p _),
          ih, hshift_r, hshift_r, hshift_r, hshift_r]
      -- Combine the 4 shifted intervals with the big interval and M_{2(N+1)} - M_{2N}
      have hφ_int := integrable_gaussianPDFReal 0 vX
      set c0 : ℝ := (2 * (N : ℝ) + 1 / 2) * L
      set c1 : ℝ := (2 * (N : ℝ) + 3 / 2) * L
      set c2 : ℝ := (2 * (N : ℝ) + 5 / 2) * L
      have heq_pos2 : ∫ u in (-L / 2 + (((2 * N + 2 : ℕ) : ℤ) : ℝ) * L)..
          (L / 2 + (((2 * N + 2 : ℕ) : ℤ) : ℝ) * L), φ u = ∫ u in c1..c2, φ u := by
        congr 1 <;> dsimp only [c1, c2] <;> push_cast <;> ring
      have heq_neg2 : ∫ u in (-L / 2 + (-(((2 * N + 2 : ℕ) : ℤ) : ℝ)) * L)..
          (L / 2 + (-(((2 * N + 2 : ℕ) : ℤ) : ℝ)) * L), φ u = ∫ u in (-c2)..(-c1), φ u := by
        congr 1 <;> dsimp only [c1, c2] <;> push_cast <;> ring
      have heq_pos1 : ∫ u in (-L / 2 + (((2 * N + 1 : ℕ) : ℤ) : ℝ) * L)..
          (L / 2 + (((2 * N + 1 : ℕ) : ℤ) : ℝ) * L), φ u = ∫ u in c0..c1, φ u := by
        congr 1 <;> dsimp only [c0, c1] <;> push_cast <;> ring
      have heq_neg1 : ∫ u in (-L / 2 + (-(((2 * N + 1 : ℕ) : ℤ) : ℝ)) * L)..
          (L / 2 + (-(((2 * N + 1 : ℕ) : ℤ) : ℝ)) * L), φ u = ∫ u in (-c1)..(-c0), φ u := by
        congr 1 <;> dsimp only [c0, c1] <;> push_cast <;> ring
      have heq_big : ∫ u in (-(2 * ((N + 1 : ℕ) : ℝ) + 1 / 2) * L)..
          ((2 * ((N + 1 : ℕ) : ℝ) + 1 / 2) * L), φ u = ∫ u in (-c2)..c2, φ u := by
        congr 1 <;> dsimp only [c2] <;> push_cast <;> ring
      have heq_prev : ∫ u in (-(2 * (N : ℝ) + 1 / 2) * L)..((2 * (N : ℝ) + 1 / 2) * L), φ u =
          ∫ u in (-c0)..c0, φ u := by
        congr 1; dsimp only [c0]; ring
      rw [heq_pos2, heq_neg2, heq_pos1, heq_neg1, heq_big, heq_prev]
      have hbig_split : ∫ u in (-c2)..c2, φ u =
          (∫ u in (-c2)..(-c1), φ u) + (∫ u in (-c1)..(-c0), φ u) +
          (∫ u in (-c0)..c0, φ u) + (∫ u in c0..c1, φ u) + (∫ u in c1..c2, φ u) := by
        have s1 := intervalIntegral.integral_add_adjacent_intervals
          (hφ_int.intervalIntegrable (a := -c2) (b := -c1))
          (hφ_int.intervalIntegrable (a := -c1) (b := -c0))
        have s2 := intervalIntegral.integral_add_adjacent_intervals
          (hφ_int.intervalIntegrable (a := -c2) (b := -c0))
          (hφ_int.intervalIntegrable (a := -c0) (b := c0))
        have s3 := intervalIntegral.integral_add_adjacent_intervals
          (hφ_int.intervalIntegrable (a := -c2) (b := c0))
          (hφ_int.intervalIntegrable (a := c0) (b := c1))
        have s4 := intervalIntegral.integral_add_adjacent_intervals
          (hφ_int.intervalIntegrable (a := -c2) (b := c1))
          (hφ_int.intervalIntegrable (a := c1) (b := c2))
        linarith
      have hmass_step : alternatingPairingMassFin (N + 1) σ L - alternatingPairingMassFin N σ L =
          2 * (∫ u in c0..c1, φ u) + 2 * (∫ u in (-c1)..(-c0), φ u) := by
        rw [alternatingPairingMassFin_eq_sum_intervalIntegral (N + 1) hσ hL.le,
          alternatingPairingMassFin_eq_sum_intervalIntegral N hσ hL.le,
          Finset.sum_range_succ, mul_add]
        have hab : (4 * (N : ℝ) + 1) * L / (2 * σ) ≤ (4 * (N : ℝ) + 3) * L / (2 * σ) := by
          rw [div_le_div_iff_of_pos_right (by positivity)]; nlinarith
        rw [← stdNormalTail_sub_eq_intervalIntegral hab,
          intervalIntegral_gaussianPDFReal_zero hσ (by dsimp only [c0, c1]; nlinarith),
          intervalIntegral_gaussianPDFReal_zero_neg hσ (by dsimp only [c0, c1]; nlinarith)]
        have hc0 : c0 / σ = (4 * (N : ℝ) + 1) * L / (2 * σ) := by dsimp only [c0]; ring
        have hc1 : c1 / σ = (4 * (N : ℝ) + 3) * L / (2 * σ) := by dsimp only [c1]; ring
        rw [hc0, hc1]; ring
      linarith
  -- Pass to the limit N → ∞ on both sides!
  have htend_rhs : Tendsto
      (fun N : ℕ ↦ (∫ u in (-(2 * (N : ℝ) + 1 / 2) * L)..((2 * (N : ℝ) + 1 / 2) * L), φ u) -
        alternatingPairingMassFin N σ L)
      atTop (𝓝 (1 - alternatingPairingMass σ L)) := by
    have hgauss : Tendsto
        (fun N : ℕ ↦ ∫ u in (-(2 * (N : ℝ) + 1 / 2) * L)..((2 * (N : ℝ) + 1 / 2) * L), φ u)
        atTop (𝓝 1) := by
      have hrew : (fun N : ℕ ↦
            ∫ u in (-(2 * (N : ℝ) + 1 / 2) * L)..((2 * (N : ℝ) + 1 / 2) * L), φ u) =
          fun N : ℕ ↦
            ∫ u, (Set.Ioc (-(2 * (N : ℝ) + 1 / 2) * L)
              ((2 * (N : ℝ) + 1 / 2) * L)).indicator φ u :=
        funext fun N ↦ by
          rw [intervalIntegral.integral_of_le (by nlinarith), integral_indicator measurableSet_Ioc]
      rw [hrew]
      suffices Tendsto
          (fun N : ℕ ↦
            ∫ u, (Set.Ioc (-(2 * (N : ℝ) + 1 / 2) * L)
              ((2 * (N : ℝ) + 1 / 2) * L)).indicator φ u)
          atTop (𝓝 (∫ u, φ u)) by
        rwa [integral_gaussianPDFReal_eq_one 0 hvX] at this
      refine tendsto_integral_of_dominated_convergence (fun u ↦ ‖φ u‖)
        (fun N ↦ ((measurable_gaussianPDFReal 0 vX).indicator
          measurableSet_Ioc).aestronglyMeasurable)
        (integrable_gaussianPDFReal 0 vX).norm
        (fun N ↦ ae_of_all _ fun u ↦ norm_indicator_le_norm_self φ u)
        (ae_of_all _ fun u ↦ ?_)
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (|u| / (2 * L))
      refine eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩
      have hN' : |u| / (2 * L) < (N : ℝ) := hN₀.trans_le (Nat.cast_le.mpr hN)
      have hlt : |u| < 2 * (N : ℝ) * L := by
        rw [div_lt_iff₀ (by positivity)] at hN'; linarith
      have h1 : -(2 * (N : ℝ) + 1 / 2) * L < u := by linarith [(abs_le.mp (le_of_lt hlt)).1]
      have h2 : u ≤ (2 * (N : ℝ) + 1 / 2) * L := by linarith [(abs_le.mp (le_of_lt hlt)).2]
      exact (Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨h1, h2⟩) φ).symm
    exact hgauss.sub (tendsto_alternatingPairingMassFin hσ hL)
  -- LHS converges to ∫_{-L/2}^{L/2} Δ_∞(x) dx by dominated convergence (0 ≤ Δ_{2N}(x) ≤ φ_σ(x))
  have htend_lhs : Tendsto
      (fun N : ℕ ↦ ∫ x in (-L / 2)..(L / 2),
        ∑ n ∈ Finset.Icc (-(2 * N : ℤ)) (2 * N : ℤ), (-1 : ℝ) ^ n * φ (x + n * L))
      atTop
      (𝓝 (∫ x in (-L / 2)..(L / 2), ∑' n : ℤ, (-1 : ℝ) ^ n * φ (x + n * L))) := by
    simp_rw [intervalIntegral.integral_of_le (by linarith : -L / 2 ≤ L / 2)]
    have hφ_mono : ∀ {a b : ℝ}, |a| ≤ |b| → φ b ≤ φ a := by
      intro a b hab
      simp only [φ, gaussianPDFReal, vX, NNReal.coe_mk, sub_zero]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hsq : a ^ 2 ≤ b ^ 2 := by nlinarith [sq_abs a, sq_abs b, abs_nonneg a, abs_nonneg b]
      rw [div_le_div_iff_of_pos_right (by positivity : 0 < 2 * σ ^ 2)]; linarith
    have hfin_le_phi : ∀ (N : ℕ) {x : ℝ}, |x| ≤ L / 2 →
        ∑ n ∈ Finset.Icc (-(2 * N : ℤ)) (2 * N : ℤ), (-1 : ℝ) ^ n * φ (x + n * L) ≤ φ x := by
      intro N x hx
      induction N with
      | zero =>
        have h0 : Finset.Icc (-(2 * (0 : ℕ) : ℤ)) (2 * (0 : ℕ) : ℤ) = {0} := by decide
        rw [h0]; simp
      | succ N ih =>
        have hIcc : Finset.Icc (-(2 * (N + 1 : ℕ) : ℤ)) (2 * (N + 1 : ℕ) : ℤ) =
            insert ((2 * N + 2 : ℕ) : ℤ)
              (insert (-((2 * N + 2 : ℕ) : ℤ))
                (insert ((2 * N + 1 : ℕ) : ℤ)
                  (insert (-((2 * N + 1 : ℕ) : ℤ))
                    (Finset.Icc (-(2 * N : ℤ)) (2 * N : ℤ))))) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc,
          Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
          Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
          Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
          Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
        have he1 : (-1 : ℝ) ^ (((2 * N + 2 : ℕ) : ℤ)) = 1 := by
          rw [zpow_natCast, show 2 * N + 2 = 2 * (N + 1) by ring, pow_mul]; norm_num
        have he2 : (-1 : ℝ) ^ (-((2 * N + 2 : ℕ) : ℤ)) = 1 := by rw [neg_one_zpow_neg, he1]
        have ho1 : (-1 : ℝ) ^ (((2 * N + 1 : ℕ) : ℤ)) = -1 := by
          rw [zpow_natCast, pow_succ, pow_mul]; norm_num
        have ho2 : (-1 : ℝ) ^ (-((2 * N + 1 : ℕ) : ℤ)) = -1 := by rw [neg_one_zpow_neg, ho1]
        rw [he1, he2, ho1, ho2]
        have hp1 : 0 < x + (((2 * N + 1 : ℕ) : ℤ) : ℝ) * L := by
          push_cast; nlinarith [(abs_le.mp hx).1]
        have hp2 : x + (((2 * N + 1 : ℕ) : ℤ) : ℝ) * L ≤
            x + (((2 * N + 2 : ℕ) : ℤ) : ℝ) * L := by push_cast; nlinarith
        have hpos_pair : φ (x + (((2 * N + 2 : ℕ) : ℤ) : ℝ) * L) ≤
            φ (x + (((2 * N + 1 : ℕ) : ℤ) : ℝ) * L) :=
          hφ_mono (by rw [abs_of_pos hp1, abs_of_pos (lt_of_lt_of_le hp1 hp2)]; exact hp2)
        have hn1 : x + ((-((2 * N + 1 : ℕ) : ℤ)) : ℝ) * L < 0 := by
          push_cast; nlinarith [(abs_le.mp hx).2]
        have hn2 : x + ((-((2 * N + 2 : ℕ) : ℤ)) : ℝ) * L ≤
            x + ((-((2 * N + 1 : ℕ) : ℤ)) : ℝ) * L := by push_cast; nlinarith
        have hneg_pair : φ (x + ((-((2 * N + 2 : ℕ) : ℤ)) : ℝ) * L) ≤
            φ (x + ((-((2 * N + 1 : ℕ) : ℤ)) : ℝ) * L) :=
          hφ_mono (by rw [abs_of_neg hn1, abs_of_neg (lt_of_le_of_lt hn2 hn1)]; linarith)
        simp only [Int.cast_neg] at hneg_pair ⊢
        linarith
    refine tendsto_integral_of_dominated_convergence (fun x ↦ φ x)
      (fun N ↦ (Finset.measurable_sum _ fun m _ ↦
        measurable_const.mul
          ((measurable_gaussianPDFReal 0 vX).comp (by fun_prop))).aestronglyMeasurable)
      (integrable_gaussianPDFReal 0 vX).integrableOn
      (fun N ↦ (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun x hx ↦ by
        have habs : |x| ≤ L / 2 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
        rw [Real.norm_eq_abs,
          abs_of_nonneg (alternating_gaussianPDFReal_finSum_nonneg N hσ.ne' hL habs)]
        exact hfin_le_phi N habs))
      ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun x _ ↦ ?_))
    -- Pointwise convergence of symmetric partial sums Δ_{2N}(x) → Δ_∞(x)
    set α : ℝ := L ^ 2 / (2 * σ ^ 2)
    set s : ℝ := x / L
    have hα : 0 < α := by dsimp only [α]; positivity
    have hsum_x : Summable (fun n : ℤ ↦ (-1 : ℝ) ^ n * φ (x + n * L)) := by
      have hfac : (fun n : ℤ ↦ (-1 : ℝ) ^ n * φ (x + n * L)) = fun n : ℤ ↦
          (√(2 * π * σ ^ 2))⁻¹ * ((-1 : ℝ) ^ n * rexp (-α * ((n : ℝ) + s) ^ 2)) := by
        ext n
        simp only [φ, gaussianPDFReal, vX, NNReal.coe_mk, sub_zero]
        have hexp : -(x + n * L) ^ 2 / (2 * σ ^ 2) = -α * ((n : ℝ) + s) ^ 2 := by
          dsimp only [α, s]; field_simp [hL.ne', hσ.ne']; ring
        rw [hexp]; ring
      rw [hfac]
      exact (summable_alt_exp_neg_mul_add_sq hα s).mul_left _
    have hfilt : Tendsto (fun N : ℕ ↦ Finset.Icc (-(2 * N : ℤ)) (2 * N : ℤ)) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun S ↦ by
        obtain ⟨M, hM⟩ := Finset.exists_nat_subset_range (S.image Int.natAbs)
        refine ⟨M, fun N hN n hn ↦ ?_⟩
        have hlt : n.natAbs < M := Finset.mem_range.mp (hM (Finset.mem_image_of_mem _ hn))
        simp only [Finset.mem_Icc]
        omega
    exact hsum_x.hasSum.comp hfilt
  exact tendsto_nhds_unique htend_rhs (htend_lhs.congr fun N ↦ hfin_id N)

/-- Exact Jacobi-theta alternating series for the mass defect `1 - M_∞(σ, L)`:
`1 - M_∞(σ, L) = (4 / π) ∑' k : ℕ, (-1)^k / (2k + 1) * exp (-(2k + 1)^2 π^2 σ^2 / (2 L^2))`. -/
lemma one_sub_alternatingPairingMass_eq_tsum {σ L : ℝ} (hσ : 0 < σ) (hL : 0 < L) :
    1 - alternatingPairingMass σ L =
      (4 / π) * ∑' k : ℕ,
        ((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1)) *
          rexp (-((2 * (k : ℝ) + 1) ^ 2 * π ^ 2 * σ ^ 2 / (2 * L ^ 2))) := by
  rw [one_sub_alternatingPairingMass_eq_integral hσ hL]
  set α : ℝ := L ^ 2 / (2 * σ ^ 2)
  have hα : 0 < α := by dsimp only [α]; positivity
  set q : ℝ := rexp (-(π ^ 2 * σ ^ 2 / (2 * L ^ 2)))
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt1 : q < 1 := Real.exp_lt_one_iff.mpr (by
    have : 0 < π ^ 2 * σ ^ 2 / (2 * L ^ 2) := by positivity
    linarith)
  -- Pointwise cosine expansion of Δ_∞(x) via Poisson summation
  have hcos_eq : ∀ x : ℝ,
      ∑' n : ℤ, (-1 : ℝ) ^ n * gaussianPDFReal 0 (.mk (σ ^ 2) (sq_nonneg σ)) (x + n * L) =
        ∑' k : ℕ, (2 / L) * Real.cos (((2 * k + 1 : ℕ) : ℝ) * (π * (x / L))) *
          rexp (-((2 * (k : ℝ) + 1) ^ 2 * π ^ 2 * σ ^ 2 / (2 * L ^ 2))) := by
    intro x
    have hfac : ∀ n : ℤ,
        (-1 : ℝ) ^ n * gaussianPDFReal 0 (.mk (σ ^ 2) (sq_nonneg σ)) (x + n * L) =
          (√(2 * π * σ ^ 2))⁻¹ * ((-1 : ℝ) ^ n * rexp (-α * ((n : ℝ) + x / L) ^ 2)) := by
      intro n
      simp only [gaussianPDFReal, NNReal.coe_mk, sub_zero]
      have hexp : -(x + n * L) ^ 2 / (2 * σ ^ 2) = -α * ((n : ℝ) + x / L) ^ 2 := by
        dsimp only [α]; field_simp [hL.ne', hσ.ne']; ring
      rw [hexp]; ring
    simp_rw [hfac, tsum_mul_left, alternating_exp_neg_sq_tsum_eq_cosine hα (x / L)]
    have hpref : (√(2 * π * σ ^ 2))⁻¹ * (2 * √(π / α)) = 2 / L := by
      dsimp only [α]
      have h1 : √(2 * π * σ ^ 2) = √(2 * π) * σ := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
      have h2 : √(π / (L ^ 2 / (2 * σ ^ 2))) = √(2 * π) * σ / L := by
        rw [show π / (L ^ 2 / (2 * σ ^ 2)) = (2 * π) * (σ / L) ^ 2 by
          field_simp [hL.ne', hσ.ne'],
          Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
        ring
      rw [h1, h2]
      have hsq : √(2 * π) ≠ 0 := by positivity
      field_simp [hsq, hσ.ne', hL.ne']
    rw [← mul_assoc, hpref, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hexp : -(π ^ 2 / (4 * α)) * ((2 * k + 1 : ℕ) : ℝ) ^ 2 =
        -((2 * (k : ℝ) + 1) ^ 2 * π ^ 2 * σ ^ 2 / (2 * L ^ 2)) := by
      dsimp only [α]; push_cast; field_simp [hL.ne', hσ.ne']; ring
    rw [hexp]; ring
  simp_rw [hcos_eq, intervalIntegral.integral_of_le (by linarith : -L / 2 ≤ L / 2)]
  -- Interchange ∫ and ∑' using MeasureTheory.integral_tsum_of_summable_integral_norm
  set μ := volume.restrict (Set.Ioc (-L / 2) (L / 2))
  set F : ℕ → ℝ → ℝ := fun k x ↦
    (2 / L) * Real.cos (((2 * k + 1 : ℕ) : ℝ) * (π * (x / L))) *
      rexp (-((2 * (k : ℝ) + 1) ^ 2 * π ^ 2 * σ ^ 2 / (2 * L ^ 2)))
  have hqpow : ∀ k : ℕ,
      rexp (-((2 * (k : ℝ) + 1) ^ 2 * π ^ 2 * σ ^ 2 / (2 * L ^ 2))) = q ^ ((2 * k + 1) ^ 2) := by
    intro k
    dsimp only [q]
    rw [← Real.exp_nat_mul]
    congr 1; push_cast; ring
  have hF_int : ∀ k : ℕ, Integrable (F k) μ := fun k ↦ by
    have hcont : Continuous (F k) := by dsimp only [F]; fun_prop
    exact hcont.integrableOn_Ioc
  have hnorm_sum : Summable (fun k : ℕ ↦ ∫ x, ‖F k x‖ ∂μ) := by
    have hgeom : Summable (fun k : ℕ ↦ 2 * q ^ k) :=
      (summable_geometric_of_lt_one hq_pos.le hq_lt1).mul_left 2
    refine Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) hgeom
    have hpt : ∀ x : ℝ, ‖F k x‖ ≤ (2 / L) * q ^ k := by
      intro x
      dsimp only [F]
      rw [hqpow k, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 / L),
        abs_of_pos (pow_pos hq_pos _)]
      have hcos1 : |Real.cos (((2 * k + 1 : ℕ) : ℝ) * (π * (x / L)))| ≤ 1 := Real.abs_cos_le_one _
      have hpow_le : q ^ ((2 * k + 1) ^ 2) ≤ q ^ k :=
        pow_le_pow_of_le_one hq_pos.le hq_lt1.le (by nlinarith)
      calc
        2 / L * |Real.cos (((2 * k + 1 : ℕ) : ℝ) * (π * (x / L)))| * q ^ ((2 * k + 1) ^ 2)
          ≤ 2 / L * 1 * q ^ k := by gcongr
        _ = (2 / L) * q ^ k := by ring
    calc
      ∫ x, ‖F k x‖ ∂μ ≤ ∫ _x, (2 / L) * q ^ k ∂μ :=
        integral_mono (hF_int k).norm (integrable_const _) hpt
      _ = (2 / L) * q ^ k * (volume (Set.Ioc (-L / 2) (L / 2))).toReal := by
        rw [integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul, mul_comm]
      _ = 2 * q ^ k := by
        rw [Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
        field_simp [hL.ne']; ring
  rw [show (∫ x in Set.Ioc (-L / 2) (L / 2), ∑' k : ℕ, F k x) =
      ∑' k : ℕ, ∫ x in Set.Ioc (-L / 2) (L / 2), F k x from
    (MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hnorm_sum).symm]
  -- Evaluate each cosine integral over (-L/2, L/2] via FTC
  have hterm : ∀ k : ℕ,
      ∫ x in Set.Ioc (-L / 2) (L / 2), F k x =
        (4 / π) * (((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1)) *
          rexp (-((2 * (k : ℝ) + 1) ^ 2 * π ^ 2 * σ ^ 2 / (2 * L ^ 2)))) := by
    intro k
    rw [← intervalIntegral.integral_of_le (by linarith : -L / 2 ≤ L / 2)]
    dsimp only [F]
    simp_rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
    set c : ℝ := ((2 * k + 1 : ℕ) : ℝ) * π / L
    have hc : c ≠ 0 := by dsimp only [c]; positivity
    have hcos_arg : ∀ x : ℝ,
        Real.cos (((2 * k + 1 : ℕ) : ℝ) * (π * (x / L))) = Real.cos (c * x) := by
      intro x; congr 1; dsimp only [c]; ring
    simp_rw [hcos_arg]
    have hderiv : ∀ x ∈ Set.uIcc (-L / 2) (L / 2),
        HasDerivAt (fun t : ℝ ↦ Real.sin (c * t) / c) (Real.cos (c * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ ↦ c * t) c x := by
        simpa using (hasDerivAt_id x).const_mul c
      have h2 := h1.sin.div_const c
      convert h2 using 1
      field_simp [hc]
    have hcont : IntervalIntegrable (fun t : ℝ ↦ Real.cos (c * t)) volume (-L / 2) (L / 2) :=
      (by fun_prop : Continuous fun t : ℝ ↦ Real.cos (c * t)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont]
    have hsin_pos : Real.sin (c * (L / 2)) = (-1 : ℝ) ^ k := by
      have harg : c * (L / 2) = (k : ℝ) * π + π / 2 := by
        dsimp only [c]; push_cast; field_simp [hL.ne']
      rw [harg, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]
    have hsin_neg : Real.sin (c * (-L / 2)) = -((-1 : ℝ) ^ k) := by
      rw [show c * (-L / 2) = -(c * (L / 2)) by ring, Real.sin_neg, hsin_pos]
    rw [hsin_pos, hsin_neg]
    dsimp only [c]
    have hden : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp [hL.ne', Real.pi_ne_zero, hden]
    ring
  simp_rw [hterm, tsum_mul_left]

/-- **Closed-Form Alternating Mass Lower Bound:** for EVERY `σ > 0` and `L > 0`,
`1 - (4 / π) * exp (-π² σ² / (2 L²)) ≤ M_∞(σ, L)`. -/
theorem one_sub_four_div_pi_exp_le_alternatingPairingMass {σ L : ℝ} (hσ : 0 < σ) (hL : 0 < L) :
    1 - (4 / π) * rexp (-(π ^ 2 * σ ^ 2 / (2 * L ^ 2))) ≤ alternatingPairingMass σ L := by
  have htsum := one_sub_alternatingPairingMass_eq_tsum hσ hL
  set q : ℝ := rexp (-(π ^ 2 * σ ^ 2 / (2 * L ^ 2)))
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt1 : q < 1 := Real.exp_lt_one_iff.mpr (by
    have : 0 < π ^ 2 * σ ^ 2 / (2 * L ^ 2) := by positivity
    linarith)
  set a : ℕ → ℝ := fun k ↦
    ((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1)) *
      rexp (-((2 * (k : ℝ) + 1) ^ 2 * π ^ 2 * σ ^ 2 / (2 * L ^ 2)))
  have ha_q : ∀ k : ℕ, a k = ((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1)) * q ^ ((2 * k + 1) ^ 2) := by
    intro k
    dsimp only [a, q]
    rw [← Real.exp_nat_mul]
    congr 2; push_cast; ring
  have ha_sum : Summable a := by
    refine (summable_geometric_of_lt_one hq_pos.le hq_lt1).of_norm_bounded fun k ↦ ?_
    rw [ha_q k, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (by positivity : 0 < 2 * (k : ℝ) + 1), abs_of_pos (pow_pos hq_pos _)]
    have h1 : 1 / (2 * (k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have h2 : q ^ ((2 * k + 1) ^ 2) ≤ q ^ k :=
      pow_le_pow_of_le_one hq_pos.le hq_lt1.le (by nlinarith)
    calc
      1 / (2 * (k : ℝ) + 1) * q ^ ((2 * k + 1) ^ 2) ≤ 1 * q ^ k := by gcongr
      _ = q ^ k := one_mul _
  have hsplit : ∑' k : ℕ, a k = q + ∑' k : ℕ, a (k + 1) := by
    rw [ha_sum.tsum_eq_zero_add]
    congr 1
    rw [ha_q 0]; simp
  have htail_nonpos : ∑' k : ℕ, a (k + 1) ≤ 0 := by
    have htail_sum : Summable (fun k : ℕ ↦ a (k + 1)) := (summable_nat_add_iff 1).mpr ha_sum
    rw [tsum_nat_eq_tsum_even_add_odd htail_sum]
    refine tsum_nonpos fun j ↦ ?_
    rw [ha_q (2 * j + 1), ha_q (2 * j + 2)]
    have ho : (-1 : ℝ) ^ (2 * j + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    have he : (-1 : ℝ) ^ (2 * j + 2) = 1 := by
      rw [show 2 * j + 2 = 2 * (j + 1) by ring, pow_mul]; norm_num
    rw [ho, he]
    have hden : 1 / (2 * ((2 * j + 2 : ℕ) : ℝ) + 1) ≤ 1 / (2 * ((2 * j + 1 : ℕ) : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
    have hpow : q ^ ((2 * (2 * j + 2) + 1) ^ 2) ≤ q ^ ((2 * (2 * j + 1) + 1) ^ 2) :=
      pow_le_pow_of_le_one hq_pos.le hq_lt1.le (Nat.pow_le_pow_left (by omega) 2)
    have hmul := mul_le_mul hden hpow (pow_nonneg hq_pos.le _) (by positivity)
    have hneg : (-1 : ℝ) / (2 * ((2 * j + 1 : ℕ) : ℝ) + 1) =
        -(1 / (2 * ((2 * j + 1 : ℕ) : ℝ) + 1)) := by ring
    rw [hneg]
    linarith
  have hle : 1 - alternatingPairingMass σ L ≤ (4 / π) * q := by
    rw [htsum]
    change (4 / π) * (∑' k : ℕ, a k) ≤ (4 / π) * q
    rw [hsplit]
    have hpi : 0 < 4 / π := by positivity
    nlinarith
  linarith

/-- **Closed-Form General Alternating Translation-Pairing Lower Bound:** for ALL `k : ℝ`, `σ > 0`,
and `L > 0`:
`(1 - (4 / π) * exp (-π² σ² / (2 L²))) * V₂(k, L / 2) ≤ J*(k, σ)`. -/
theorem closedForm_alternatingTranslationPairing_le_optimalCost (k : ℝ)
    {σ L : ℝ} (hσ : 0 < σ) (hL : 0 < L) :
    (1 - (4 / π) * rexp (-(π ^ 2 * σ ^ 2 / (2 * L ^ 2)))) * twoPointVal k (L / 2) ≤
      optimalCost k σ :=
  (mul_le_mul_of_nonneg_right (one_sub_four_div_pi_exp_le_alternatingPairingMass hσ hL)
    (twoPointVal_nonneg k (L / 2))).trans
    (alternatingTranslationPairing_le_optimalCost k hσ hL)

/-- Elementary-MMSE closed-form specialization of the general alternating pairing bound. -/
theorem closedForm_alternatingTranslationPairing_elem_le_optimalCost (k : ℝ)
    {σ L : ℝ} (hσ : 0 < σ) (hL : 0 < L) :
    (1 - (4 / π) * rexp (-(π ^ 2 * σ ^ 2 / (2 * L ^ 2)))) * twoPointElemVal k (L / 2) ≤
      optimalCost k σ :=
  (mul_le_mul_of_nonneg_right (one_sub_four_div_pi_exp_le_alternatingPairingMass hσ hL)
    (twoPointElemVal_nonneg k (L / 2))).trans
    (alternatingTranslationPairing_elem_le_optimalCost k hσ hL)

/-- Nonnegative-part closed-form lower bound on `alternatingPairingMass`:
`max 0 (1 - (4 / π) * exp (-π² σ² / (2 L²))) ≤ M_∞(σ, L)`. -/
lemma max_zero_one_sub_four_div_pi_exp_le_alternatingPairingMass {σ L : ℝ}
    (hσ : 0 < σ) (hL : 0 < L) :
    max 0 (1 - (4 / π) * rexp (-(π ^ 2 * σ ^ 2 / (2 * L ^ 2)))) ≤ alternatingPairingMass σ L :=
  max_le (alternatingPairingMass_nonneg hσ hL)
    (one_sub_four_div_pi_exp_le_alternatingPairingMass hσ hL)

/-- **Closed-Form Alternating Translation-Pairing Chain (Nonnegative Prefactor):**
for ALL `k : ℝ`, `σ > 0`, and `L > 0`, with
`c₊ := max 0 (1 - (4 / π) * exp (-π² σ² / (2 L²)))`,
`c₊ * V₂^{elem}(k, L / 2) ≤ c₊ * V₂(k, L / 2) ≤ J*(k, σ)`. -/
theorem closedForm_posPart_alternatingTranslationPairing_chain (k : ℝ)
    {σ L : ℝ} (hσ : 0 < σ) (hL : 0 < L) :
    max 0 (1 - (4 / π) * rexp (-(π ^ 2 * σ ^ 2 / (2 * L ^ 2)))) * twoPointElemVal k (L / 2) ≤
      max 0 (1 - (4 / π) * rexp (-(π ^ 2 * σ ^ 2 / (2 * L ^ 2)))) * twoPointVal k (L / 2) ∧
    max 0 (1 - (4 / π) * rexp (-(π ^ 2 * σ ^ 2 / (2 * L ^ 2)))) * twoPointVal k (L / 2) ≤
      optimalCost k σ :=
  ⟨mul_le_mul_of_nonneg_left (twoPointElemVal_le_twoPointVal k (L / 2)) (le_max_left 0 _),
   (mul_le_mul_of_nonneg_right
     (max_zero_one_sub_four_div_pi_exp_le_alternatingPairingMass hσ hL)
     (twoPointVal_nonneg k (L / 2))).trans
     (alternatingTranslationPairing_le_optimalCost k hσ hL)⟩

/-! ### Part 6: Elementary Alternating Taylor Bounds for `exp (-u)` and `∫ exp (-t² / 2)` -/

/-- Partial alternating Taylor sum `S_k(u) = ∑_{j=0}^k (-u)^j / j!`. -/
private noncomputable def expNegTaylor (k : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), (-u) ^ j / (j.factorial : ℝ)

private lemma expNegTaylor_zero_arg (k : ℕ) : expNegTaylor k 0 = 1 := by
  unfold expNegTaylor
  rw [Finset.sum_range_succ']
  simp

private lemma hasDerivAt_expNegTaylor_succ (k : ℕ) (u : ℝ) :
    HasDerivAt (expNegTaylor (k + 1)) (-expNegTaylor k u) u := by
  unfold expNegTaylor
  have hsplit : (fun x : ℝ ↦ ∑ j ∈ Finset.range (k + 2), (-x) ^ j / (j.factorial : ℝ)) =
      fun x : ℝ ↦ (1 : ℝ) + ∑ j ∈ Finset.range (k + 1),
        (-x) ^ (j + 1) / ((j + 1).factorial : ℝ) := by
    ext x
    rw [Finset.sum_range_succ']
    simp [add_comm]
  rw [hsplit]
  have hsum : HasDerivAt (fun x : ℝ ↦ ∑ j ∈ Finset.range (k + 1),
      (-x) ^ (j + 1) / ((j + 1).factorial : ℝ))
      (∑ j ∈ Finset.range (k + 1), -((-u) ^ j / (j.factorial : ℝ))) u := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have hpow : HasDerivAt (fun x : ℝ ↦ (-x) ^ (j + 1))
        (-((j + 1 : ℕ) : ℝ) * (-u) ^ j) u := by
      have h1 := ((hasDerivAt_neg u).pow (j + 1))
      convert h1 using 1
      simp only [Nat.add_sub_cancel]
      ring
    convert hpow.div_const ((j + 1).factorial : ℝ) using 1
    rw [Nat.factorial_succ]
    push_cast
    have hne1 : ((j : ℝ) + 1) ≠ 0 := by positivity
    have hne2 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    field_simp [hne1, hne2]
  convert hsum.const_add (1 : ℝ) using 1
  rw [Finset.sum_neg_distrib]

/-- Unified alternating Taylor sign lemma: for EVERY `k : ℕ` and `u ≥ 0`,
`0 ≤ (-1)^k * (expNegTaylor k u - exp (-u))`. -/
private lemma alternating_taylor_exp_neg (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (-1 : ℝ) ^ k * (expNegTaylor k u - rexp (-u)) := by
  induction k generalizing u with
  | zero =>
    simp [expNegTaylor]
    linarith [Real.exp_le_one_iff.mpr (show -u ≤ 0 by linarith)]
  | succ k ih =>
    set g : ℝ → ℝ := fun x ↦ (-1 : ℝ) ^ (k + 1) * (expNegTaylor (k + 1) x - rexp (-x))
    have hderiv : ∀ x : ℝ, HasDerivAt g ((-1 : ℝ) ^ k * (expNegTaylor k x - rexp (-x))) x := by
      intro x
      have he : HasDerivAt (fun t : ℝ ↦ rexp (-t)) (-rexp (-x)) x := by
        simpa using (hasDerivAt_neg x).exp
      have hsub := (hasDerivAt_expNegTaylor_succ k x).sub he
      convert hsub.const_mul ((-1 : ℝ) ^ (k + 1)) using 1
      rw [pow_succ]
      ring
    have hdiff : Differentiable ℝ g := fun x ↦ (hderiv x).differentiableAt
    have hmono : MonotoneOn g (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hdiff.continuous.continuousOn
        hdiff.differentiableOn fun x hx ↦ ?_
      rw [interior_Ici] at hx
      rw [(hderiv x).deriv]
      exact ih (le_of_lt hx)
    have h0 : g 0 = 0 := by simp [g, expNegTaylor_zero_arg]
    simpa [h0] using hmono Set.self_mem_Ici hu hu

/-- Odd-degree alternating Taylor lower bound on `exp (-u)` for `u ≥ 0`. -/
private lemma expNegTaylor_odd_le_exp_neg (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    expNegTaylor (2 * n + 1) u ≤ rexp (-u) := by
  have h := alternating_taylor_exp_neg (2 * n + 1) hu
  have hodd : (-1 : ℝ) ^ (2 * n + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  rw [hodd] at h
  linarith

/-- Even-degree alternating Taylor upper bound on `exp (-u)` for `u ≥ 0`. -/
private lemma exp_neg_le_expNegTaylor_even (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    rexp (-u) ≤ expNegTaylor (2 * n) u := by
  have h := alternating_taylor_exp_neg (2 * n) hu
  have heven : (-1 : ℝ) ^ (2 * n) = 1 := by rw [pow_mul]; norm_num
  rw [heven] at h
  linarith

/-- Term-by-term integrated alternating Taylor lower bound on `∫_a^b exp (-t² / 2) dt`. -/
private lemma taylor_odd_le_intervalIntegral_exp_neg_sq_div_two (n : ℕ) {a b : ℝ} (hab : a ≤ b) :
    ∑ j ∈ Finset.range (2 * n + 2),
        (-1 : ℝ) ^ j * (b ^ (2 * j + 1) - a ^ (2 * j + 1)) /
          ((j.factorial : ℝ) * 2 ^ j * (2 * j + 1)) ≤
      ∫ t in a..b, rexp (-t ^ 2 / 2) := by
  have hpt : ∀ t : ℝ, expNegTaylor (2 * n + 1) (t ^ 2 / 2) ≤ rexp (-t ^ 2 / 2) := fun t ↦ by
    simpa [neg_div] using expNegTaylor_odd_le_exp_neg n (by positivity : 0 ≤ t ^ 2 / 2)
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ expNegTaylor (2 * n + 1) (t ^ 2 / 2))
      volume a b := by
    unfold expNegTaylor
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ rexp (-t ^ 2 / 2)) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hmono := intervalIntegral.integral_mono_on hab hint1 hint2 fun t _ ↦ hpt t
  refine le_trans ?_ hmono
  unfold expNegTaylor
  rw [intervalIntegral.integral_finsetSum fun j _ ↦
    Continuous.intervalIntegrable (by fun_prop) _ _]
  refine le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
  have hrew : (fun t : ℝ ↦ (-(t ^ 2 / 2)) ^ j / (j.factorial : ℝ)) =
      fun t : ℝ ↦ ((-1 : ℝ) ^ j / ((j.factorial : ℝ) * 2 ^ j)) * t ^ (2 * j) := by
    ext t
    rw [show -(t ^ 2 / 2) = (-1 : ℝ) * (t ^ 2 / 2) by ring, mul_pow, div_pow, ← pow_mul]
    ring
  rw [hrew, intervalIntegral.integral_const_mul, integral_pow]
  have h1 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have h2 : (2 : ℝ) ^ j ≠ 0 := by positivity
  have h3 : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp [h1, h2, h3]

/-- Term-by-term integrated alternating Taylor upper bound on `∫_a^b exp (-t² / 2) dt`. -/
private lemma intervalIntegral_exp_neg_sq_div_two_le_taylor_even (n : ℕ) {a b : ℝ} (hab : a ≤ b) :
    ∫ t in a..b, rexp (-t ^ 2 / 2) ≤
      ∑ j ∈ Finset.range (2 * n + 1),
        (-1 : ℝ) ^ j * (b ^ (2 * j + 1) - a ^ (2 * j + 1)) /
          ((j.factorial : ℝ) * 2 ^ j * (2 * j + 1)) := by
  have hpt : ∀ t : ℝ, rexp (-t ^ 2 / 2) ≤ expNegTaylor (2 * n) (t ^ 2 / 2) := fun t ↦ by
    simpa [neg_div] using exp_neg_le_expNegTaylor_even n (by positivity : 0 ≤ t ^ 2 / 2)
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ rexp (-t ^ 2 / 2)) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ expNegTaylor (2 * n) (t ^ 2 / 2)) volume a b := by
    unfold expNegTaylor
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hmono := intervalIntegral.integral_mono_on hab hint1 hint2 fun t _ ↦ hpt t
  refine hmono.trans ?_
  unfold expNegTaylor
  rw [intervalIntegral.integral_finsetSum fun j _ ↦
    Continuous.intervalIntegrable (by fun_prop) _ _]
  refine le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
  have hrew : (fun t : ℝ ↦ (-(t ^ 2 / 2)) ^ j / (j.factorial : ℝ)) =
      fun t : ℝ ↦ ((-1 : ℝ) ^ j / ((j.factorial : ℝ) * 2 ^ j)) * t ^ (2 * j) := by
    ext t
    rw [show -(t ^ 2 / 2) = (-1 : ℝ) * (t ^ 2 / 2) by ring, mul_pow, div_pow, ← pow_mul]
    ring
  rw [hrew, intervalIntegral.integral_const_mul, integral_pow]
  have h1 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have h2 : (2 : ℝ) ^ j ≠ 0 := by positivity
  have h3 : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp [h1, h2, h3]

/-- Midpoint convexity lower bound for the Gaussian kernel on `[1, ∞)`: since
`(exp (-t² / 2))'' = (t² - 1) exp (-t² / 2) ≥ 0` on `[1, ∞)`, for every `1 ≤ a ≤ b`,
`(b - a) * exp (-((a + b) / 2)² / 2) ≤ ∫ t in a..b, exp (-t² / 2)`. -/
private lemma mul_exp_neg_sq_div_two_le_intervalIntegral {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (b - a) * rexp (-((a + b) / 2) ^ 2 / 2) ≤ ∫ t in a..b, rexp (-t ^ 2 / 2) := by
  set m : ℝ := (a + b) / 2
  have hm : 1 ≤ m := by dsimp only [m]; linarith
  have hderiv_e : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ rexp (-x ^ 2 / 2))
      (-t * rexp (-t ^ 2 / 2)) t := by
    intro t
    have hpoly : HasDerivAt (fun x : ℝ ↦ -x ^ 2 / 2) (-t) t := by
      convert ((hasDerivAt_pow 2 t).neg).div_const 2 using 1
      ring
    convert hpoly.exp using 1
    ring
  have hderiv_g' : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ -x * rexp (-x ^ 2 / 2))
      ((t ^ 2 - 1) * rexp (-t ^ 2 / 2)) t := by
    intro t
    have h1 := (hasDerivAt_neg t).fun_mul (hderiv_e t)
    convert h1 using 1
    ring
  have hg'_mono : MonotoneOn (fun t : ℝ ↦ -t * rexp (-t ^ 2 / 2)) (Set.Ici 1) := by
    have hdiff : Differentiable ℝ (fun t : ℝ ↦ -t * rexp (-t ^ 2 / 2)) :=
      fun t ↦ (hderiv_g' t).differentiableAt
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1) hdiff.continuous.continuousOn
      hdiff.differentiableOn fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [(hderiv_g' t).deriv]
    exact mul_nonneg (by nlinarith [Set.mem_Ioi.mp ht]) (Real.exp_nonneg _)
  have htan : ∀ t : ℝ, 1 ≤ t →
      rexp (-m ^ 2 / 2) - m * rexp (-m ^ 2 / 2) * (t - m) ≤ rexp (-t ^ 2 / 2) := by
    intro t ht
    set h : ℝ → ℝ := fun x ↦
      rexp (-x ^ 2 / 2) - rexp (-m ^ 2 / 2) + m * rexp (-m ^ 2 / 2) * (x - m)
    have hdh : ∀ x : ℝ, HasDerivAt h (-x * rexp (-x ^ 2 / 2) - (-m * rexp (-m ^ 2 / 2))) x := by
      intro x
      have h1 := (hderiv_e x).sub_const (rexp (-m ^ 2 / 2))
      have h2 : HasDerivAt (fun y : ℝ ↦ m * rexp (-m ^ 2 / 2) * (y - m))
          (m * rexp (-m ^ 2 / 2)) x := by
        simpa using ((hasDerivAt_id x).sub_const m).const_mul (m * rexp (-m ^ 2 / 2))
      convert h1.add h2 using 1
      ring
    have hdiff : Differentiable ℝ h := fun x ↦ (hdh x).differentiableAt
    have h0 : h m = 0 := by simp [h]
    suffices 0 ≤ h t by dsimp only [h] at this; linarith
    rcases le_total m t with hle | hge
    · have hmono : MonotoneOn h (Set.Ici m) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici m) hdiff.continuous.continuousOn
          hdiff.differentiableOn fun x hx ↦ ?_
        rw [interior_Ici] at hx
        rw [(hdh x).deriv]
        linarith [hg'_mono hm (hm.trans hx.le) hx.le]
      simpa [h0] using hmono Set.self_mem_Ici hle hle
    · have hanti : AntitoneOn h (Set.Icc 1 m) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc 1 m) hdiff.continuous.continuousOn
          hdiff.differentiableOn fun x hx ↦ ?_
        rw [interior_Icc] at hx
        rw [(hdh x).deriv]
        linarith [hg'_mono hx.1.le hm hx.2.le]
      simpa [h0] using hanti ⟨ht, hge⟩ ⟨hm, le_rfl⟩ hge
  have hint1 : IntervalIntegrable
      (fun t : ℝ ↦ rexp (-m ^ 2 / 2) - m * rexp (-m ^ 2 / 2) * (t - m)) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ rexp (-t ^ 2 / 2)) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hmono := intervalIntegral.integral_mono_on hab hint1 hint2 fun t ht ↦ htan t (ha.trans ht.1)
  have hlin : ∫ t in a..b, (rexp (-m ^ 2 / 2) - m * rexp (-m ^ 2 / 2) * (t - m)) =
      (b - a) * rexp (-m ^ 2 / 2) := by
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      integral_id, intervalIntegral.integral_const, smul_eq_mul]
    dsimp only [m]
    ring
  rw [← hlin]
  exact hmono

/-! ### Part 7: Certified Sharp Lower Bounds at the Benchmark `(k, σ) = (1 / 5, 5)` -/

/-- Exact 5-region analytic certificate for the elementary 2-point value function at
`(k, s) = (1 / 5, 329 / 200)`: `1038 / 10000 ≤ twoPointElemVal (1 / 5) (329 / 200)`. -/
theorem twoPointElemVal_benchmark_ge :
    (1038 / 10000 : ℝ) ≤ twoPointElemVal (1 / 5) (329 / 200) := by
  refine le_twoPointElemVal fun d hd ↦ ?_
  unfold twoPointElemValObj
  -- Region 1: d ∈ [0, 1 / 5] via single quadratic completion of the square
  by_cases h1 : d ≤ 1 / 5
  · have hsqrt : √(1 + d ^ 2) ≤ √(26 / 25 : ℝ) :=
      Real.sqrt_le_sqrt (by nlinarith)
    have hcoeff : (24 / 25 : ℝ) ≤ (√(1 + d ^ 2))⁻¹ * rexp (-d ^ 2 / 2) := by
      have hexp : (49 / 50 : ℝ) ≤ rexp (-d ^ 2 / 2) := by
        have h := Real.add_one_le_exp (-d ^ 2 / 2)
        nlinarith
      have hsq_le : √(26 / 25 : ℝ) ≤ (49 / 48 : ℝ) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 49 / 48)]
        exact Real.sqrt_le_sqrt (by norm_num)
      have hinv : (48 / 49 : ℝ) ≤ (√(1 + d ^ 2))⁻¹ := by
        rw [show (48 / 49 : ℝ) = (49 / 48 : ℝ)⁻¹ by norm_num]
        exact inv_anti₀ (by positivity) (hsqrt.trans hsq_le)
      have hmul := mul_le_mul hinv hexp (by norm_num) (by positivity)
      linarith
    have hm2 : (24 / 25 : ℝ) * d ^ 2 ≤ twoPointMMSELower d := by
      rw [show twoPointMMSELower d = d ^ 2 * ((√(1 + d ^ 2))⁻¹ * rexp (-d ^ 2 / 2)) by
        unfold twoPointMMSELower; rw [div_eq_mul_inv, mul_assoc]]
      have hmul := mul_le_mul_of_nonneg_left hcoeff (sq_nonneg d)
      linarith
    nlinarith [sq_nonneg (d - 329 / 5000)]
  push Not at h1
  -- Region 2: d ∈ (1 / 5, 3 / 10]
  by_cases h2 : d ≤ 3 / 10
  · have hm2_lo : (24 / 625 : ℝ) ≤ twoPointMMSELower (1 / 5) := by
      unfold twoPointMMSELower
      have hexp : (49 / 50 : ℝ) ≤ rexp (-(1 / 5 : ℝ) ^ 2 / 2) := by
        linarith [Real.add_one_le_exp (-(1 / 5 : ℝ) ^ 2 / 2)]
      have hsq : √(1 + (1 / 5 : ℝ) ^ 2) ≤ (49 / 48 : ℝ) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 49 / 48)]
        exact Real.sqrt_le_sqrt (by norm_num)
      have hdiv : (1 / 5 : ℝ) ^ 2 / (49 / 48) ≤ (1 / 5 : ℝ) ^ 2 / √(1 + (1 / 5 : ℝ) ^ 2) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq
      have hmul := mul_le_mul hdiv hexp (by norm_num) (by positivity)
      linarith
    have hsqrt2 : (3 / 10 : ℝ) ≤ √(√2) := by
      have hsq1 : (3 / 10 : ℝ) ^ 2 ≤ √2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ (3 / 10) ^ 2)]
        exact Real.sqrt_le_sqrt (by norm_num)
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 10)]
      exact Real.sqrt_le_sqrt hsq1
    have hm2_d : twoPointMMSELower (1 / 5) ≤ twoPointMMSELower d :=
      twoPointMMSELower_monotoneOn ⟨by norm_num, by linarith⟩ ⟨hd, h2.trans hsqrt2⟩ h1.le
    nlinarith
  push Not at h2
  -- Region 3: d ∈ (3 / 10, 7 / 20]
  by_cases h3 : d ≤ 7 / 20
  · have hm2_lo : (81 / 1000 : ℝ) ≤ twoPointMMSELower (3 / 10) := by
      unfold twoPointMMSELower
      have hexp : (191 / 200 : ℝ) ≤ rexp (-(3 / 10 : ℝ) ^ 2 / 2) := by
        linarith [Real.add_one_le_exp (-(3 / 10 : ℝ) ^ 2 / 2)]
      have hsq : √(1 + (3 / 10 : ℝ) ^ 2) ≤ (105 / 100 : ℝ) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 105 / 100)]
        exact Real.sqrt_le_sqrt (by norm_num)
      have hdiv : (3 / 10 : ℝ) ^ 2 / (105 / 100) ≤ (3 / 10 : ℝ) ^ 2 / √(1 + (3 / 10 : ℝ) ^ 2) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq
      have hmul := mul_le_mul hdiv hexp (by norm_num) (by positivity)
      linarith
    have hsqrt2 : (7 / 20 : ℝ) ≤ √(√2) := by
      have hsq1 : (7 / 20 : ℝ) ^ 2 ≤ √2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ (7 / 20) ^ 2)]
        exact Real.sqrt_le_sqrt (by norm_num)
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 20)]
      exact Real.sqrt_le_sqrt hsq1
    have hm2_d : twoPointMMSELower (3 / 10) ≤ twoPointMMSELower d :=
      twoPointMMSELower_monotoneOn ⟨by norm_num, by linarith⟩ ⟨hd, h3.trans hsqrt2⟩ h2.le
    nlinarith
  push Not at h3
  -- Region 4: d ∈ (7 / 20, 2] via quasiconcavity of twoPointMMSELower on [0, ∞)
  by_cases h4 : d ≤ 2
  · have hm_a : (1038 / 10000 : ℝ) ≤ twoPointMMSELower (7 / 20) := by
      unfold twoPointMMSELower
      have hexp : (751 / 800 : ℝ) ≤ rexp (-(7 / 20 : ℝ) ^ 2 / 2) := by
        linarith [Real.add_one_le_exp (-(7 / 20 : ℝ) ^ 2 / 2)]
      have hsq : √(1 + (7 / 20 : ℝ) ^ 2) ≤ (53 / 50 : ℝ) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 53 / 50)]
        exact Real.sqrt_le_sqrt (by norm_num)
      have hdiv : (7 / 20 : ℝ) ^ 2 / (53 / 50) ≤ (7 / 20 : ℝ) ^ 2 / √(1 + (7 / 20 : ℝ) ^ 2) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq
      have hmul := mul_le_mul hdiv hexp (by norm_num) (by positivity)
      linarith
    have hm_b : (1038 / 10000 : ℝ) ≤ twoPointMMSELower 2 := by
      unfold twoPointMMSELower
      have he1 : (29 / 48 : ℝ) ≤ rexp (-(1 / 2 : ℝ)) := by
        have ht := expNegTaylor_odd_le_exp_neg 1 (u := 1 / 2) (by norm_num)
        unfold expNegTaylor at ht
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at ht
        norm_num at ht
        exact ht
      have hexp : (29 / 48 : ℝ) ^ 4 ≤ rexp (-(2 : ℝ) ^ 2 / 2) := by
        calc
          (29 / 48 : ℝ) ^ (4 : ℕ) ≤ (rexp (-(1 / 2 : ℝ))) ^ (4 : ℕ) :=
            pow_le_pow_left₀ (by norm_num) he1 4
          _ = rexp ((4 : ℕ) * -(1 / 2 : ℝ)) := (Real.exp_nat_mul _ 4).symm
          _ = rexp (-(2 : ℝ) ^ 2 / 2) := by congr 1; norm_num
      have hsq : √(1 + (2 : ℝ) ^ 2) ≤ (224 / 100 : ℝ) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 224 / 100)]
        exact Real.sqrt_le_sqrt (by norm_num)
      have hdiv : (2 : ℝ) ^ 2 / (224 / 100) ≤ (2 : ℝ) ^ 2 / √(1 + (2 : ℝ) ^ 2) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq
      have hmul := mul_le_mul hdiv hexp (by positivity) (by positivity)
      linarith
    have hmin := min_le_twoPointMMSELower_of_mem_Icc (by norm_num : (0 : ℝ) ≤ 7 / 20)
      ⟨h3.le, h4⟩
    have hquad_nn : 0 ≤ (1 / 5 : ℝ) ^ 2 * (d - 329 / 200) ^ 2 := by positivity
    linarith [le_min hm_a hm_b]
  -- Region 5: d ∈ (2, ∞) via single supporting tangent line at d₀ = 291 / 100
  push Not at h4
  set d₀ : ℝ := 291 / 100
  have htan := twoPointMMSELower_tangent_le (d₀ := d₀) (d := d) (by dsimp only [d₀]; norm_num) h4.le
  -- Complete the square in d: k²(d - s)² + m₀ + m₀'(d - d₀) ≥ m₀ + m₀'(s - d₀) - (m₀')² / (4 k²)
  have hquad_min : twoPointMMSELower d₀ + twoPointMMSELowerDeriv d₀ * (329 / 200 - d₀) -
      (twoPointMMSELowerDeriv d₀) ^ 2 / (4 * (1 / 5 : ℝ) ^ 2) ≤
      (1 / 5 : ℝ) ^ 2 * (d - 329 / 200) ^ 2 +
        (twoPointMMSELower d₀ + twoPointMMSELowerDeriv d₀ * (d - d₀)) := by
    have hident : (1 / 5 : ℝ) ^ 2 * (d - 329 / 200) ^ 2 +
        (twoPointMMSELower d₀ + twoPointMMSELowerDeriv d₀ * (d - d₀)) -
        (twoPointMMSELower d₀ + twoPointMMSELowerDeriv d₀ * (329 / 200 - d₀) -
          (twoPointMMSELowerDeriv d₀) ^ 2 / (4 * (1 / 5 : ℝ) ^ 2)) =
        ((1 / 5 : ℝ) * (d - 329 / 200) +
          twoPointMMSELowerDeriv d₀ / (2 * (1 / 5 : ℝ))) ^ 2 := by
      ring
    linarith [sq_nonneg ((1 / 5 : ℝ) * (d - 329 / 200) +
      twoPointMMSELowerDeriv d₀ / (2 * (1 / 5 : ℝ)))]
  -- Tight 5-digit rational bracket on E = exp (-d₀² / 2) = (exp (-d₀² / 16)) ^ 8
  set u₀ : ℝ := d₀ ^ 2 / 16
  have hu₀_nn : 0 ≤ u₀ := by dsimp only [u₀, d₀]; positivity
  have he1_lo : (58901 / 100000 : ℝ) ≤ rexp (-u₀) := by
    have ht := expNegTaylor_odd_le_exp_neg 2 hu₀_nn
    unfold expNegTaylor at ht
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at ht
    dsimp only [u₀, d₀] at ht ⊢
    norm_num at ht
    linarith
  have he1_hi : rexp (-u₀) ≤ (58905 / 100000 : ℝ) := by
    have ht := exp_neg_le_expNegTaylor_even 3 hu₀_nn
    unfold expNegTaylor at ht
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at ht
    dsimp only [u₀, d₀] at ht ⊢
    norm_num at ht
    linarith
  have hE_eq : rexp (-d₀ ^ 2 / 2) = (rexp (-u₀)) ^ (8 : ℕ) := by
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp only [u₀]; ring
  have hE_lo : (14487 / 1000000 : ℝ) ≤ rexp (-d₀ ^ 2 / 2) := by
    rw [hE_eq]
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 58901 / 100000) he1_lo 8
    have hnum : (14487 / 1000000 : ℝ) ≤ (58901 / 100000 : ℝ) ^ (8 : ℕ) := by norm_num
    exact hnum.trans hpow
  have hE_hi : rexp (-d₀ ^ 2 / 2) ≤ (14495 / 1000000 : ℝ) := by
    rw [hE_eq]
    have hpow := pow_le_pow_left₀ (Real.exp_nonneg _) he1_hi 8
    have hnum : (58905 / 100000 : ℝ) ^ (8 : ℕ) ≤ (14495 / 1000000 : ℝ) := by norm_num
    exact hpow.trans hnum
  have hsq_lo : (30770 / 10000 : ℝ) ≤ √(1 + d₀ ^ 2) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 30770 / 10000)]
    exact Real.sqrt_le_sqrt (by dsimp only [d₀]; norm_num)
  have hsq_hi : √(1 + d₀ ^ 2) ≤ (30771 / 10000 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 30771 / 10000)]
    exact Real.sqrt_le_sqrt (by dsimp only [d₀]; norm_num)
  have hm0_lo : (d₀ ^ 2 / (30771 / 10000 : ℝ)) * (14487 / 1000000 : ℝ) ≤ twoPointMMSELower d₀ := by
    unfold twoPointMMSELower
    exact mul_le_mul
      (div_le_div_of_nonneg_left (sq_nonneg d₀) (by positivity) hsq_hi)
      hE_lo (by norm_num) (by positivity)
  set r : ℝ := -twoPointMMSELowerDeriv d₀
  have hr_eq : r = d₀ * (d₀ ^ 4 - 2) / ((1 + d₀ ^ 2) * √(1 + d₀ ^ 2)) * rexp (-d₀ ^ 2 / 2) := by
    dsimp only [r, twoPointMMSELowerDeriv]; ring
  have hnum_nn : 0 ≤ d₀ * (d₀ ^ 4 - 2) := by dsimp only [d₀]; norm_num
  have hr_lo : d₀ * (d₀ ^ 4 - 2) / ((1 + d₀ ^ 2) * (30771 / 10000 : ℝ)) *
      (14487 / 1000000 : ℝ) ≤ r := by
    rw [hr_eq]
    refine mul_le_mul ?_ hE_lo (by norm_num) (by positivity)
    refine div_le_div_of_nonneg_left hnum_nn (by positivity) ?_
    exact mul_le_mul_of_nonneg_left hsq_hi (by positivity)
  have hr_hi : r ≤ d₀ * (d₀ ^ 4 - 2) / ((1 + d₀ ^ 2) * (30770 / 10000 : ℝ)) *
      (14495 / 1000000 : ℝ) := by
    rw [hr_eq]
    refine mul_le_mul ?_ hE_hi (Real.exp_nonneg _) (by positivity)
    refine div_le_div_of_nonneg_left hnum_nn (by positivity) ?_
    exact mul_le_mul_of_nonneg_left hsq_lo (by positivity)
  have hr_nn : 0 ≤ r := by
    have : 0 ≤ d₀ * (d₀ ^ 4 - 2) / ((1 + d₀ ^ 2) * (30771 / 10000 : ℝ)) *
        (14487 / 1000000 : ℝ) := by dsimp only [d₀]; norm_num
    linarith
  have hr2_le : r ^ 2 ≤ (d₀ * (d₀ ^ 4 - 2) / ((1 + d₀ ^ 2) * (30770 / 10000 : ℝ)) *
      (14495 / 1000000 : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hr_nn hr_hi 2
  have hderiv_eq : twoPointMMSELowerDeriv d₀ = -r := by dsimp only [r]; ring
  rw [hderiv_eq] at hquad_min htan
  have hfinal_num : (1038 / 10000 : ℝ) ≤
      (d₀ ^ 2 / (30771 / 10000 : ℝ)) * (14487 / 1000000 : ℝ) +
      (d₀ - 329 / 200) * (d₀ * (d₀ ^ 4 - 2) / ((1 + d₀ ^ 2) * (30771 / 10000 : ℝ)) *
        (14487 / 1000000 : ℝ)) -
      (d₀ * (d₀ ^ 4 - 2) / ((1 + d₀ ^ 2) * (30770 / 10000 : ℝ)) *
        (14495 / 1000000 : ℝ)) ^ 2 / (4 * (1 / 5 : ℝ) ^ 2) := by
    dsimp only [d₀]; norm_num
  have hds_pos : (0 : ℝ) ≤ d₀ - 329 / 200 := by dsimp only [d₀]; norm_num
  have hterm1 : (d₀ - 329 / 200) * (d₀ * (d₀ ^ 4 - 2) / ((1 + d₀ ^ 2) * (30771 / 10000 : ℝ)) *
      (14487 / 1000000 : ℝ)) ≤ (d₀ - 329 / 200) * r :=
    mul_le_mul_of_nonneg_left hr_lo hds_pos
  have hterm2 : (-r) ^ 2 / (4 * (1 / 5 : ℝ) ^ 2) ≤
      (d₀ * (d₀ ^ 4 - 2) / ((1 + d₀ ^ 2) * (30770 / 10000 : ℝ)) *
        (14495 / 1000000 : ℝ)) ^ 2 / (4 * (1 / 5 : ℝ) ^ 2) := by
    rw [neg_sq]
    exact div_le_div_of_nonneg_right hr2_le (by norm_num)
  have hsign : -r * (329 / 200 - d₀) = (d₀ - 329 / 200) * r := by ring
  rw [hsign] at hquad_min
  calc
    (1038 / 10000 : ℝ)
      ≤ (d₀ ^ 2 / (30771 / 10000 : ℝ)) * (14487 / 1000000 : ℝ) +
          (d₀ - 329 / 200) * (d₀ * (d₀ ^ 4 - 2) / ((1 + d₀ ^ 2) * (30771 / 10000 : ℝ)) *
            (14487 / 1000000 : ℝ)) -
          (d₀ * (d₀ ^ 4 - 2) / ((1 + d₀ ^ 2) * (30770 / 10000 : ℝ)) *
            (14495 / 1000000 : ℝ)) ^ 2 / (4 * (1 / 5 : ℝ) ^ 2) := hfinal_num
    _ ≤ twoPointMMSELower d₀ + (d₀ - 329 / 200) * r - (-r) ^ 2 / (4 * (1 / 5 : ℝ) ^ 2) := by
        linarith only [hm0_lo, hterm1, hterm2]
    _ ≤ (1 / 5 : ℝ) ^ 2 * (d - 329 / 200) ^ 2 + (twoPointMMSELower d₀ + -r * (d - d₀)) :=
        hquad_min
    _ ≤ (1 / 5 : ℝ) ^ 2 * (d - 329 / 200) ^ 2 + twoPointMMSELower d :=
        add_le_add_right htan _

/-- Certified lower bound on the 1-line pairing mass at `(σ, L) = (5, 329 / 100)`:
`742 / 1000 ≤ 2 * stdNormalTail (329 / 1000)`. -/
lemma simplePairingMass_benchmark_ge :
    (742 / 1000 : ℝ) ≤ 2 * stdNormalTail ((329 / 100 : ℝ) / (2 * 5)) := by
  have hz : (329 / 100 : ℝ) / (2 * 5) = 329 / 1000 := by norm_num
  rw [hz, two_mul_stdNormalTail_eq (by norm_num)]
  have hfactor : ∫ t in (0 : ℝ)..(329 / 1000), gaussianPDFReal 0 1 t =
      (√(2 * π))⁻¹ * ∫ t in (0 : ℝ)..(329 / 1000), rexp (-t ^ 2 / 2) := by
    simp_rw [gaussianPDFReal_zero_one_eq]
    exact intervalIntegral.integral_const_mul _ _
  rw [hfactor]
  have hint_ub := intervalIntegral_exp_neg_sq_div_two_le_taylor_even 2
    (a := (0 : ℝ)) (b := 329 / 1000) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hint_ub
  have hint_num : ∫ t in (0 : ℝ)..(329 / 1000), rexp (-t ^ 2 / 2) ≤ (32317 / 100000 : ℝ) :=
    hint_ub.trans (by norm_num)
  have hpi_gt : (3.1415 : ℝ) < π := Real.pi_gt_d4
  have hsq_lo : (2506 / 1000 : ℝ) ≤ √(2 * π) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2506 / 1000)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hinv_le : (√(2 * π))⁻¹ ≤ (1000 / 2506 : ℝ) := by
    rw [show (1000 / 2506 : ℝ) = (2506 / 1000 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) hsq_lo
  have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..(329 / 1000), rexp (-t ^ 2 / 2) :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ Real.exp_nonneg _
  have hprod := mul_le_mul hinv_le hint_num hint_nn (by norm_num)
  linarith

/-- Certified lower bound on the `K = 4` (`N = 2`) alternating pairing mass at
`(σ, L) = (5, 329 / 100)`: `994 / 1000 ≤ alternatingPairingMassFin 2 5 (329 / 100)`. -/
lemma alternatingPairingMassFin_two_benchmark_ge :
    (994 / 1000 : ℝ) ≤ alternatingPairingMassFin 2 5 (329 / 100) := by
  rw [alternatingPairingMassFin_eq_sum_intervalIntegral 2 (by norm_num) (by norm_num)]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have hrewrite : ∀ a b : ℝ,
      ∫ t in a..b, gaussianPDFReal 0 1 t = (√(2 * π))⁻¹ * ∫ t in a..b, rexp (-t ^ 2 / 2) := by
    intro a b
    simp_rw [gaussianPDFReal_zero_one_eq]
    exact intervalIntegral.integral_const_mul _ _
  simp_rw [hrewrite, ← mul_add]
  have ha1 : (4 * ((0 : ℕ) : ℝ) + 1) * (329 / 100 : ℝ) / (2 * 5) = 329 / 1000 := by norm_num
  have hb1 : (4 * ((0 : ℕ) : ℝ) + 3) * (329 / 100 : ℝ) / (2 * 5) = 987 / 1000 := by norm_num
  have ha2 : (4 * ((1 : ℕ) : ℝ) + 1) * (329 / 100 : ℝ) / (2 * 5) = 1645 / 1000 := by norm_num
  have hb2 : (4 * ((1 : ℕ) : ℝ) + 3) * (329 / 100 : ℝ) / (2 * 5) = 2303 / 1000 := by norm_num
  rw [ha1, hb1, ha2, hb2]
  have hI1 := taylor_odd_le_intervalIntegral_exp_neg_sq_div_two 2
    (a := (329 / 1000 : ℝ)) (b := 987 / 1000) (by norm_num)
  have hI2 := taylor_odd_le_intervalIntegral_exp_neg_sq_div_two 5
    (a := (1645 / 1000 : ℝ)) (b := 2303 / 1000) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hI1 hI2
  have hI1_num : (524526 / 1000000 : ℝ) ≤ ∫ t in (329 / 1000 : ℝ)..(987 / 1000),
      rexp (-t ^ 2 / 2) :=
    (by norm_num : (524526 / 1000000 : ℝ) ≤ _).trans hI1
  have hI2_num : (98604 / 1000000 : ℝ) ≤ ∫ t in (1645 / 1000 : ℝ)..(2303 / 1000),
      rexp (-t ^ 2 / 2) :=
    (by norm_num : (98604 / 1000000 : ℝ) ≤ _).trans hI2
  have hpi_lt : π < 3.141593 := Real.pi_lt_d6
  have hsq_hi : √(2 * π) ≤ (250663 / 100000 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 250663 / 100000)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hinv_ge : (100000 / 250663 : ℝ) ≤ (√(2 * π))⁻¹ := by
    rw [show (100000 / 250663 : ℝ) = (250663 / 100000 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by positivity) hsq_hi
  have hsum_ge : (623130 / 1000000 : ℝ) ≤
      (∫ t in (329 / 1000 : ℝ)..(987 / 1000), rexp (-t ^ 2 / 2)) +
        ∫ t in (1645 / 1000 : ℝ)..(2303 / 1000), rexp (-t ^ 2 / 2) := by
    linarith
  have hmul := mul_le_mul hinv_ge hsum_ge (by norm_num) (by positivity)
  linarith

/-- Certified lower bound on the `K = 6` (`N = 3`) alternating pairing mass at
`(σ, L) = (5, 329 / 100)`: `999 / 1000 ≤ alternatingPairingMassFin 3 5 (329 / 100)`. -/
lemma alternatingPairingMassFin_three_benchmark_ge :
    (999 / 1000 : ℝ) ≤ alternatingPairingMassFin 3 5 (329 / 100) := by
  rw [alternatingPairingMassFin_eq_sum_intervalIntegral 3 (by norm_num) (by norm_num)]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have hrewrite : ∀ a b : ℝ,
      ∫ t in a..b, gaussianPDFReal 0 1 t = (√(2 * π))⁻¹ * ∫ t in a..b, rexp (-t ^ 2 / 2) := by
    intro a b
    simp_rw [gaussianPDFReal_zero_one_eq]
    exact intervalIntegral.integral_const_mul _ _
  simp_rw [hrewrite, ← mul_add]
  have ha1 : (4 * ((0 : ℕ) : ℝ) + 1) * (329 / 100 : ℝ) / (2 * 5) = 329 / 1000 := by norm_num
  have hb1 : (4 * ((0 : ℕ) : ℝ) + 3) * (329 / 100 : ℝ) / (2 * 5) = 987 / 1000 := by norm_num
  have ha2 : (4 * ((1 : ℕ) : ℝ) + 1) * (329 / 100 : ℝ) / (2 * 5) = 1645 / 1000 := by norm_num
  have hb2 : (4 * ((1 : ℕ) : ℝ) + 3) * (329 / 100 : ℝ) / (2 * 5) = 2303 / 1000 := by norm_num
  have ha3 : (4 * ((2 : ℕ) : ℝ) + 1) * (329 / 100 : ℝ) / (2 * 5) = 2961 / 1000 := by norm_num
  have hb3 : (4 * ((2 : ℕ) : ℝ) + 3) * (329 / 100 : ℝ) / (2 * 5) = 3619 / 1000 := by norm_num
  rw [ha1, hb1, ha2, hb2, ha3, hb3]
  have hI1 := taylor_odd_le_intervalIntegral_exp_neg_sq_div_two 2
    (a := (329 / 1000 : ℝ)) (b := 987 / 1000) (by norm_num)
  have hI2 := taylor_odd_le_intervalIntegral_exp_neg_sq_div_two 5
    (a := (1645 / 1000 : ℝ)) (b := 2303 / 1000) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hI1 hI2
  have hI1_num : (524526 / 1000000 : ℝ) ≤ ∫ t in (329 / 1000 : ℝ)..(987 / 1000),
      rexp (-t ^ 2 / 2) :=
    (by norm_num : (524526 / 1000000 : ℝ) ≤ _).trans hI1
  have hI2_num : (98604 / 1000000 : ℝ) ≤ ∫ t in (1645 / 1000 : ℝ)..(2303 / 1000),
      rexp (-t ^ 2 / 2) :=
    (by norm_num : (98604 / 1000000 : ℝ) ≤ _).trans hI2
  have hI3_num : (2920 / 1000000 : ℝ) ≤ ∫ t in (2961 / 1000 : ℝ)..(3619 / 1000),
      rexp (-t ^ 2 / 2) := by
    have hmid := mul_exp_neg_sq_div_two_le_intervalIntegral
      (a := (2961 / 1000 : ℝ)) (b := 3619 / 1000) (by norm_num) (by norm_num)
    set u₃ : ℝ := (329 / 100 : ℝ) ^ 2 / 16
    have hu₃_nn : 0 ≤ u₃ := by dsimp only [u₃]; positivity
    have he1_lo : (5082 / 10000 : ℝ) ≤ rexp (-u₃) := by
      have ht := expNegTaylor_odd_le_exp_neg 2 hu₃_nn
      unfold expNegTaylor at ht
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at ht
      dsimp only [u₃] at ht ⊢
      norm_num at ht
      linarith
    have hE_eq : rexp (-((2961 / 1000 + 3619 / 1000 : ℝ) / 2) ^ 2 / 2) =
        (rexp (-u₃)) ^ (8 : ℕ) := by
      rw [← Real.exp_nat_mul]
      congr 1
      dsimp only [u₃]; norm_num
    rw [hE_eq] at hmid
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5082 / 10000) he1_lo 8
    have hmul := mul_le_mul_of_nonneg_left hpow
      (by norm_num : (0 : ℝ) ≤ 3619 / 1000 - 2961 / 1000)
    exact ((by norm_num : (2920 / 1000000 : ℝ) ≤
      (3619 / 1000 - 2961 / 1000 : ℝ) * (5082 / 10000 : ℝ) ^ (8 : ℕ)).trans hmul).trans hmid
  have hpi_lt : π < 3.141593 := Real.pi_lt_d6
  have hsq_hi : √(2 * π) ≤ (250663 / 100000 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 250663 / 100000)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hinv_ge : (100000 / 250663 : ℝ) ≤ (√(2 * π))⁻¹ := by
    rw [show (100000 / 250663 : ℝ) = (250663 / 100000 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by positivity) hsq_hi
  have hsum_ge : (626050 / 1000000 : ℝ) ≤
      ((∫ t in (329 / 1000 : ℝ)..(987 / 1000), rexp (-t ^ 2 / 2)) +
        ∫ t in (1645 / 1000 : ℝ)..(2303 / 1000), rexp (-t ^ 2 / 2)) +
        ∫ t in (2961 / 1000 : ℝ)..(3619 / 1000), rexp (-t ^ 2 / 2) := by
    linarith
  have hmul := mul_le_mul hinv_ge hsum_ge (by norm_num) (by positivity)
  linarith

/-- Certified lower bound on the full Jacobi-theta alternating pairing mass at
`(σ, L) = (5, 329 / 100)`: `999 / 1000 ≤ alternatingPairingMass 5 (329 / 100)`. -/
lemma alternatingPairingMass_benchmark_ge :
    (999 / 1000 : ℝ) ≤ alternatingPairingMass 5 (329 / 100) :=
  alternatingPairingMassFin_three_benchmark_ge.trans
    (alternatingPairingMassFin_le_alternatingPairingMass 3 (by norm_num) (by norm_num))

/-- **Simple 1-Line Pairing Benchmark Certificate:** `77 / 1000 ≤ optimalCost (1 / 5) 5`. -/
theorem simpleTranslationPairing_benchmark_lowerBound :
    (77 / 1000 : ℝ) ≤ optimalCost (1 / 5) 5 := by
  have h := simpleTranslationPairing_elem_le_optimalCost (1 / 5) (σ := 5) (L := 329 / 100)
    (by norm_num) (by norm_num)
  have hL2 : (329 / 100 : ℝ) / 2 = 329 / 200 := by norm_num
  rw [hL2] at h
  have hprod := mul_le_mul simplePairingMass_benchmark_ge twoPointElemVal_benchmark_ge
    (by norm_num) (mul_nonneg (by norm_num) (stdNormalTail_nonneg _))
  linarith

/-- **Sharp 1D Alternating Translation-Pairing Benchmark Certificate (`K = 4` finite truncation):**
`103 / 1000 ≤ optimalCost (1 / 5) 5` (`0.103 ≤ J*(0.2, 5)`, certified via the `K = 4` finite
alternating truncation with zero DP tables and zero numerical quadrature). -/
theorem witsenhausen_benchmark_sharp_lowerBound :
    (103 / 1000 : ℝ) ≤ optimalCost (1 / 5) 5 := by
  have h := alternatingTranslationPairing_fin_elem_le_optimalCost 2 (1 / 5)
    (σ := 5) (L := 329 / 100) (by norm_num) (by norm_num)
  have hL2 : (329 / 100 : ℝ) / 2 = 329 / 200 := by norm_num
  rw [hL2] at h
  have hprod := mul_le_mul alternatingPairingMassFin_two_benchmark_ge
    twoPointElemVal_benchmark_ge (by norm_num)
    ((by norm_num : (0 : ℝ) ≤ 994 / 1000).trans alternatingPairingMassFin_two_benchmark_ge)
  linarith

/-- **Full Jacobi-Theta Alternating Translation-Pairing Benchmark Certificate:**
`1036 / 10000 ≤ optimalCost (1 / 5) 5` (`0.1036 ≤ J*(0.2, 5)`, certified via the full Jacobi-theta
alternating pairing theorem with zero DP tables and zero numerical quadrature). -/
theorem witsenhausen_benchmark_jacobi_lowerBound :
    (1036 / 10000 : ℝ) ≤ optimalCost (1 / 5) 5 := by
  have h := alternatingTranslationPairing_elem_le_optimalCost (1 / 5)
    (σ := 5) (L := 329 / 100) (by norm_num) (by norm_num)
  have hL2 : (329 / 100 : ℝ) / 2 = 329 / 200 := by norm_num
  rw [hL2] at h
  have hprod := mul_le_mul alternatingPairingMass_benchmark_ge
    twoPointElemVal_benchmark_ge (by norm_num)
    ((by norm_num : (0 : ℝ) ≤ 999 / 1000).trans alternatingPairingMass_benchmark_ge)
  linarith

/-- Upper bound certifying that the 1D Grover–Sahai vector-tensorizing lower bound at `(1 / 5, 5)`
is strictly below `2761 / 100000` (`0.02761`). -/
theorem groverSahaiLowerBound_benchmark_lt :
    groverSahaiLowerBound (1 / 5) 5 < 2761 / 100000 := by
  have hle := groverSahaiLowerBound_le (1 / 5) 5 (P := (41 / 50 : ℝ) ^ 2) (sq_nonneg _)
  unfold groverSahaiLowerObj at hle
  rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 41 / 50)] at hle
  have hsqrt_ge : (590528 / 100000 : ℝ) ≤ √(1 + (5 + 41 / 50 : ℝ) ^ 2) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 590528 / 100000)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hfrac_le : (5 : ℝ) / √(1 + (5 + 41 / 50 : ℝ) ^ 2) ≤ 5 / (590528 / 100000) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqrt_ge
  have hmax_le : max 0 ((5 : ℝ) / √(1 + (5 + 41 / 50 : ℝ) ^ 2) - 41 / 50) ≤
      5 / (590528 / 100000) - 41 / 50 :=
    max_le (by norm_num) (by linarith)
  have hsq_le : (max 0 ((5 : ℝ) / √(1 + (5 + 41 / 50 : ℝ) ^ 2) - 41 / 50)) ^ 2 ≤
      (5 / (590528 / 100000) - 41 / 50 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (le_max_left 0 _) hmax_le 2
  linarith

/-- Certified separation past the Grover–Sahai 1D tensorizing ceiling: at `(k, σ) = (1 / 5, 5)`,
our full Jacobi-theta Alternating Translation-Pairing lower bound `1036 / 10000` strictly exceeds
`3.75×` the entire Grover–Sahai lower bound `groverSahaiLowerBound (1 / 5) 5`. -/
theorem witsenhausen_benchmark_sharp_beats_groverSahai :
    (375 / 100 : ℝ) * groverSahaiLowerBound (1 / 5) 5 < 1036 / 10000 ∧
      (1036 / 10000 : ℝ) ≤ optimalCost (1 / 5) 5 :=
  ⟨by linarith [groverSahaiLowerBound_benchmark_lt], witsenhausen_benchmark_jacobi_lowerBound⟩

/-- Certified tightened two-sided bracket at the benchmark `(k, σ) = (1 / 5, 5)`:
`1036 / 10000 ≤ optimalCost (1 / 5) 5 < 9 / 16 ≤ optimalAffineCost (1 / 5) 5`. -/
theorem witsenhausen_benchmark_sharp_bracket :
    (1036 / 10000 : ℝ) ≤ optimalCost (1 / 5) 5 ∧
      optimalCost (1 / 5) 5 < 9 / 16 ∧
      (9 / 16 : ℝ) ≤ optimalAffineCost (1 / 5) 5 :=
  ⟨witsenhausen_benchmark_jacobi_lowerBound, optimalCost_benchmark_lt,
    nine_sixteenths_le_optimalAffineCost_benchmark⟩

end Witsenhausen
