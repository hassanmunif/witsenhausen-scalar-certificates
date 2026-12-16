/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import control_lean.Probability.GaussianMMSE

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Probabilists' Hermite Hilbert Basis & Linearized Gaussian Score Operator

This file develops reusable Gaussian–Hermite functional analysis written in Mathlib style
(paired with `control_lean.Probability.GaussianMMSESecondVariation` for the exact second
variation of `ProbabilityTheory.gaussianMMSE`).

## Main Definitions & Results

1. **Probabilists' Hermite Calculus, Polynomial Growth & Stein's Lemma:**
   - `Polynomial.derivative_hermite_succ`, `Polynomial.hermite_succ_succ`, `Polynomial.hermite_ode`:
     Appell property `He_{n+1}' = (n + 1) He_n`, three-term recurrence, and Hermite ODE.
   - `ProbabilityTheory.HasPolyGrowth`: polynomial-growth predicate closed under bounded,
     Lipschitz, polynomial, algebraic, affine-composition, and piecewise operations, with automatic
     `MemLp` / `Integrable` closure under `gaussianReal`.
   - `ProbabilityTheory.integral_mul_gaussianReal_eq_integral_deriv`:
     Gaussian integration by parts (Stein's lemma) for `C¹` functions with decaying Gaussian tails.
   - `ProbabilityTheory.integral_hermiteReal_mul_hermiteReal_gaussianReal`:
     exact orthogonality and `L²` norms `∫ He_m(x) He_n(x) dN(0, 1) = n! · δ_{m, n}`.

2. **Completeness & the Hermite `HilbertBasis` of `L²(N(0, 1))`:**
   - `ProbabilityTheory.hermiteHilbertBasis`:
     complete orthonormal `HilbertBasis ℕ ℝ (Lp ℝ 2 (gaussianReal 0 1))`, proved via
     characteristic-function uniqueness (`Measure.ext_of_charFun`) and `integral_tsum`.
   - `ProbabilityTheory.hasSum_sq_hermiteCoeff` & `ProbabilityTheory.integral_sq_eq_tsum_hermite`:
     Parseval's identity in integral form for every `h ∈ L²(N(0, 1))`.

3. **Ornstein–Uhlenbeck / Mehler Action & Linearized Score Spectral Diagonalization:**
   - `ProbabilityTheory.integral_hermiteReal_mul_gaussianPDFReal`:
     exact Mehler eigenfunction identity
     `∫ He_n(z) φ(y - s z) dN(0, 1)(z) = (s / √(s² + 1))ⁿ He_n(y / √(s² + 1)) φ_{√(s²+1)}(y)`.
   - `ProbabilityTheory.linScoreResidual` and its bounded Hilbert–Schmidt `L²` operator
     `ProbabilityTheory.linScoreCLM`, diagonalized exactly on `hermiteHilbertBasis` with
     eigenvalues `(n + 1) (s / √(s² + 1))ⁿ / (s² + 1)`.
   - `ProbabilityTheory.integral_sq_linScoreResidual_div_density_eq_tsum`:
     exact spectral formula for ALL `h ∈ L²(N(0, 1))`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Real Polynomial
open scoped ENNReal NNReal Nat

/-! ### Section 1: Probabilists' Hermite Polynomials & Gaussian Integration by Parts -/

namespace Polynomial

/-- Appell property of probabilists' Hermite polynomials: `He_{n+1}' = (n + 1) He_n`. -/
theorem derivative_hermite_succ (n : ℕ) :
    derivative (hermite (n + 1)) = ((n + 1 : ℕ) : Polynomial ℤ) * hermite n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hermite_succ (n + 1), derivative_sub, derivative_mul, derivative_X, one_mul, ih]
    have hd : derivative (((n + 1 : ℕ) : Polynomial ℤ) * hermite n) =
        ((n + 1 : ℕ) : Polynomial ℤ) * derivative (hermite n) := by
      rw [derivative_mul, derivative_natCast, zero_mul, zero_add]
    rw [hd, hermite_succ n]
    push_cast
    ring

/-- Three-term recurrence for probabilists' Hermite polynomials:
`He_{n+2} = X * He_{n+1} - (n + 1) * He_n`. -/
theorem hermite_succ_succ (n : ℕ) :
    hermite (n + 2) = X * hermite (n + 1) - ((n + 1 : ℕ) : Polynomial ℤ) * hermite n := by
  rw [hermite_succ (n + 1), derivative_hermite_succ n]

/-- Hermite differential equation: `He_n'' - X * He_n' + n * He_n = 0`. -/
theorem hermite_ode (n : ℕ) :
    derivative (derivative (hermite n)) - X * derivative (hermite n) +
      (n : Polynomial ℤ) * hermite n = 0 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [derivative_hermite_succ n]
    have hd : derivative (((n + 1 : ℕ) : Polynomial ℤ) * hermite n) =
        ((n + 1 : ℕ) : Polynomial ℤ) * derivative (hermite n) := by
      rw [derivative_mul, derivative_natCast, zero_mul, zero_add]
    rw [hd, hermite_succ n]
    push_cast
    ring

/-- The `n`-th derivative of `hermite n` equals `n!`. -/
theorem iterate_derivative_hermite_self (n : ℕ) :
    derivative^[n] (hermite n) = ((n ! : ℕ) : Polynomial ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, derivative_hermite_succ n]
    have hmul : ∀ (k : ℕ) (c : ℕ) (p : Polynomial ℤ),
        derivative^[k] ((c : Polynomial ℤ) * p) = (c : Polynomial ℤ) * derivative^[k] p := by
      intro k c p
      induction k with
      | zero => rfl
      | succ k ihk =>
        rw [Function.iterate_succ_apply', ihk, derivative_mul, derivative_natCast, zero_mul,
          zero_add, Function.iterate_succ_apply']
    rw [hmul, ih, Nat.factorial_succ]
    push_cast
    ring

/-- For `m < n`, the `n`-th derivative of `hermite m` vanishes. -/
theorem iterate_derivative_hermite_of_lt {m n : ℕ} (hmn : m < n) :
    derivative^[n] (hermite m) = 0 := by
  exact Polynomial.iterate_derivative_eq_zero (by simpa [natDegree_hermite] using hmn)

end Polynomial

namespace ProbabilityTheory

/-- Real evaluation of the `n`-th probabilists' Hermite polynomial `He_n(x)`. -/
noncomputable abbrev hermiteReal (n : ℕ) (x : ℝ) : ℝ :=
  Polynomial.aeval x (Polynomial.hermite n)

lemma hermiteReal_zero (x : ℝ) : hermiteReal 0 x = 1 := by
  simp [hermiteReal]

lemma hermiteReal_one (x : ℝ) : hermiteReal 1 x = x := by
  simp [hermiteReal]

lemma hermiteReal_succ (n : ℕ) (x : ℝ) :
    hermiteReal (n + 1) x = x * hermiteReal n x -
      Polynomial.aeval x (Polynomial.derivative (Polynomial.hermite n)) := by
  simp [hermiteReal, Polynomial.hermite_succ]

lemma hermiteReal_succ_succ (n : ℕ) (x : ℝ) :
    hermiteReal (n + 2) x = x * hermiteReal (n + 1) x - ((n + 1 : ℕ) : ℝ) * hermiteReal n x := by
  unfold hermiteReal
  rw [Polynomial.hermite_succ_succ]
  simp

lemma hasDerivAt_hermiteReal_succ (n : ℕ) (x : ℝ) :
    HasDerivAt (hermiteReal (n + 1)) (((n + 1 : ℕ) : ℝ) * hermiteReal n x) x := by
  have h := ((Polynomial.hermite (n + 1)).map (Int.castRingHom ℝ)).hasDerivAt x
  have heq : (fun t : ℝ ↦ ((Polynomial.hermite (n + 1)).map (Int.castRingHom ℝ)).eval t) =
      hermiteReal (n + 1) := by
    ext t; simp [hermiteReal, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  rw [heq, Polynomial.derivative_map, Polynomial.derivative_hermite_succ n] at h
  simpa [hermiteReal, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using h

@[fun_prop]
lemma continuous_hermiteReal (n : ℕ) : Continuous (hermiteReal n) := by
  unfold hermiteReal
  have heq : (fun x : ℝ ↦ Polynomial.aeval x (Polynomial.hermite n)) =
      fun x : ℝ ↦ ((Polynomial.hermite n).map (Int.castRingHom ℝ)).eval x := by
    ext x; simp [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  rw [heq]
  exact Polynomial.continuous _

@[fun_prop]
lemma measurable_hermiteReal (n : ℕ) : Measurable (hermiteReal n) :=
  (continuous_hermiteReal n).measurable

/-- Polynomial-growth predicate on `ℝ → ℝ`: `∃ C ≥ 0, ∃ d : ℕ, ∀ x, |h x| ≤ C * (1 + |x|^d)`.
This class contains all bounded functions (`d = 0`), all Lipschitz / affine functions (`d = 1`),
and all polynomials (including all Hermite polynomials). -/
def HasPolyGrowth (h : ℝ → ℝ) : Prop :=
  ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧ ∀ x : ℝ, |h x| ≤ C * (1 + |x| ^ d)

lemma HasPolyGrowth.of_bounded {h : ℝ → ℝ} {B : ℝ} (hb : ∀ x : ℝ, |h x| ≤ B) :
    HasPolyGrowth h := by
  refine ⟨max B 0, 0, le_max_right _ _, fun x ↦ ?_⟩
  have h1 : |h x| ≤ max B 0 := (hb x).trans (le_max_left _ _)
  simp only [pow_zero]
  linarith [le_max_right B 0]

lemma HasPolyGrowth.of_abs_le_linear {h : ℝ → ℝ} {A B : ℝ}
    (hb : ∀ x : ℝ, |h x| ≤ A + B * |x|) : HasPolyGrowth h := by
  refine ⟨max (max A B) 0, 1, le_max_right _ _, fun x ↦ ?_⟩
  have hA : A ≤ max (max A B) 0 := (le_max_left A B).trans (le_max_left _ _)
  have hB : B ≤ max (max A B) 0 := (le_max_right A B).trans (le_max_left _ _)
  have h1 : A + B * |x| ≤ max (max A B) 0 * (1 + |x| ^ 1) := by
    rw [pow_one]
    nlinarith [abs_nonneg x]
  exact (hb x).trans h1

/-- Every Lipschitz function on `ℝ` has polynomial growth (of degree `1`). -/
lemma HasPolyGrowth.of_lipschitz {h : ℝ → ℝ} {L : ℝ≥0} (hlip : LipschitzWith L h) :
    HasPolyGrowth h :=
  HasPolyGrowth.of_abs_le_linear (A := |h 0|) (B := (L : ℝ)) fun x ↦ by
    have h1 : |h x - h 0| ≤ (L : ℝ) * |x| := by
      simpa [Real.dist_eq] using hlip.dist_le_mul x 0
    have h2 : |h x| ≤ |h 0| + |h x - h 0| := by
      have := abs_add_le (h 0) (h x - h 0)
      rwa [add_sub_cancel] at this
    linarith only [h1, h2]

lemma HasPolyGrowth.const (c : ℝ) : HasPolyGrowth (fun _ ↦ c) :=
  HasPolyGrowth.of_bounded (B := |c|) fun _ ↦ le_rfl

lemma HasPolyGrowth.id : HasPolyGrowth (fun x : ℝ ↦ x) :=
  HasPolyGrowth.of_abs_le_linear (A := 0) (B := 1) fun x ↦ by simp

lemma HasPolyGrowth.pow (n : ℕ) : HasPolyGrowth (fun x : ℝ ↦ x ^ n) := by
  refine ⟨1, n, zero_le_one, fun x ↦ ?_⟩
  rw [abs_pow, one_mul]
  linarith

lemma HasPolyGrowth.neg {f : ℝ → ℝ} (hf : HasPolyGrowth f) :
    HasPolyGrowth (fun x ↦ -f x) := by
  rcases hf with ⟨C, d, hC, hb⟩
  exact ⟨C, d, hC, fun x ↦ by rw [abs_neg]; exact hb x⟩

lemma HasPolyGrowth.abs {f : ℝ → ℝ} (hf : HasPolyGrowth f) :
    HasPolyGrowth (fun x ↦ |f x|) := by
  rcases hf with ⟨C, d, hC, hb⟩
  exact ⟨C, d, hC, fun x ↦ by rw [abs_abs]; exact hb x⟩

lemma HasPolyGrowth.add {f g : ℝ → ℝ} (hf : HasPolyGrowth f) (hg : HasPolyGrowth g) :
    HasPolyGrowth (fun x ↦ f x + g x) := by
  rcases hf with ⟨C₁, d₁, hC₁, hf⟩
  rcases hg with ⟨C₂, d₂, hC₂, hg⟩
  refine ⟨2 * (C₁ + C₂), max d₁ d₂, by positivity, fun x ↦ ?_⟩
  have hpow : ∀ k ≤ max d₁ d₂, 1 + |x| ^ k ≤ 2 * (1 + |x| ^ max d₁ d₂) := fun k hk ↦ by
    by_cases hx : |x| ≤ 1
    · have : |x| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
      linarith [pow_nonneg (abs_nonneg x) (max d₁ d₂)]
    · have hx1 : 1 ≤ |x| := le_of_not_ge hx
      have hle : |x| ^ k ≤ |x| ^ max d₁ d₂ := pow_le_pow_right₀ hx1 hk
      have hnn : 0 ≤ |x| ^ max d₁ d₂ := pow_nonneg (abs_nonneg x) _
      linarith
  have h1 : |f x| ≤ C₁ * (2 * (1 + |x| ^ max d₁ d₂)) :=
    (hf x).trans (mul_le_mul_of_nonneg_left (hpow d₁ (le_max_left _ _)) hC₁)
  have h2 : |g x| ≤ C₂ * (2 * (1 + |x| ^ max d₁ d₂)) :=
    (hg x).trans (mul_le_mul_of_nonneg_left (hpow d₂ (le_max_right _ _)) hC₂)
  calc
    |f x + g x| ≤ |f x| + |g x| := abs_add_le _ _
    _ ≤ C₁ * (2 * (1 + |x| ^ max d₁ d₂)) + C₂ * (2 * (1 + |x| ^ max d₁ d₂)) := add_le_add h1 h2
    _ = 2 * (C₁ + C₂) * (1 + |x| ^ max d₁ d₂) := by ring

lemma HasPolyGrowth.const_mul {f : ℝ → ℝ} (c : ℝ) (hf : HasPolyGrowth f) :
    HasPolyGrowth (fun x ↦ c * f x) := by
  rcases hf with ⟨C, d, hC, hf⟩
  refine ⟨|c| * C, d, by positivity, fun x ↦ ?_⟩
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf x) (abs_nonneg c)

lemma HasPolyGrowth.mul {f g : ℝ → ℝ} (hf : HasPolyGrowth f) (hg : HasPolyGrowth g) :
    HasPolyGrowth (fun x ↦ f x * g x) := by
  rcases hf with ⟨C₁, d₁, hC₁, hf⟩
  rcases hg with ⟨C₂, d₂, hC₂, hg⟩
  refine ⟨4 * C₁ * C₂, d₁ + d₂, by positivity, fun x ↦ ?_⟩
  have hpow : (1 + |x| ^ d₁) * (1 + |x| ^ d₂) ≤ 4 * (1 + |x| ^ (d₁ + d₂)) := by
    by_cases hx : |x| ≤ 1
    · have h1 : |x| ^ d₁ ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
      have h2 : |x| ^ d₂ ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
      have h3 : 0 ≤ |x| ^ d₁ := pow_nonneg (abs_nonneg x) d₁
      have h4 : 0 ≤ |x| ^ d₂ := pow_nonneg (abs_nonneg x) d₂
      have h5 : 0 ≤ |x| ^ (d₁ + d₂) := pow_nonneg (abs_nonneg x) (d₁ + d₂)
      nlinarith
    · have hx1 : 1 ≤ |x| := le_of_not_ge hx
      have h1 : |x| ^ d₁ ≤ |x| ^ (d₁ + d₂) := pow_le_pow_right₀ hx1 (Nat.le_add_right _ _)
      have h2 : |x| ^ d₂ ≤ |x| ^ (d₁ + d₂) := pow_le_pow_right₀ hx1 (Nat.le_add_left _ _)
      have h3 : |x| ^ d₁ * |x| ^ d₂ = |x| ^ (d₁ + d₂) := (pow_add _ _ _).symm
      nlinarith
  calc
    |f x * g x| = |f x| * |g x| := abs_mul _ _
    _ ≤ (C₁ * (1 + |x| ^ d₁)) * (C₂ * (1 + |x| ^ d₂)) :=
        mul_le_mul (hf x) (hg x) (abs_nonneg _) (by positivity)
    _ = C₁ * C₂ * ((1 + |x| ^ d₁) * (1 + |x| ^ d₂)) := by ring
    _ ≤ C₁ * C₂ * (4 * (1 + |x| ^ (d₁ + d₂))) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = 4 * C₁ * C₂ * (1 + |x| ^ (d₁ + d₂)) := by ring

lemma HasPolyGrowth.sub {f g : ℝ → ℝ} (hf : HasPolyGrowth f) (hg : HasPolyGrowth g) :
    HasPolyGrowth (fun x ↦ f x - g x) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

lemma HasPolyGrowth.ite {P : ℝ → Prop} [DecidablePred P] {f g : ℝ → ℝ}
    (hf : HasPolyGrowth f) (hg : HasPolyGrowth g) :
    HasPolyGrowth (fun x ↦ if P x then f x else g x) := by
  rcases hf with ⟨C₁, d₁, hC₁, hf⟩
  rcases hg with ⟨C₂, d₂, hC₂, hg⟩
  refine ⟨2 * (C₁ + C₂), max d₁ d₂, by positivity, fun x ↦ ?_⟩
  have hpow : ∀ k ≤ max d₁ d₂, 1 + |x| ^ k ≤ 2 * (1 + |x| ^ max d₁ d₂) := fun k hk ↦ by
    by_cases hx : |x| ≤ 1
    · have : |x| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
      linarith [pow_nonneg (abs_nonneg x) (max d₁ d₂)]
    · have hx1 : 1 ≤ |x| := le_of_not_ge hx
      have hle : |x| ^ k ≤ |x| ^ max d₁ d₂ := pow_le_pow_right₀ hx1 hk
      have hnn : 0 ≤ |x| ^ max d₁ d₂ := pow_nonneg (abs_nonneg x) _
      linarith
  dsimp only
  split_ifs
  · exact (hf x).trans <|
      (mul_le_mul_of_nonneg_left (hpow d₁ (le_max_left _ _)) hC₁).trans <| by
        nlinarith [pow_nonneg (abs_nonneg x) (max d₁ d₂)]
  · exact (hg x).trans <|
      (mul_le_mul_of_nonneg_left (hpow d₂ (le_max_right _ _)) hC₂).trans <| by
        nlinarith [pow_nonneg (abs_nonneg x) (max d₁ d₂)]

lemma HasPolyGrowth.comp_mul_const {f : ℝ → ℝ} (c : ℝ) (hf : HasPolyGrowth f) :
    HasPolyGrowth (fun x ↦ f (c * x)) := by
  rcases hf with ⟨C, d, hC, hf⟩
  refine ⟨C * max 1 (|c| ^ d), d, by positivity, fun x ↦ ?_⟩
  have h1 : 1 + |c * x| ^ d ≤ max 1 (|c| ^ d) * (1 + |x| ^ d) := by
    rw [abs_mul, mul_pow]
    have hm1 : 1 ≤ max 1 (|c| ^ d) := le_max_left _ _
    have hm2 : |c| ^ d ≤ max 1 (|c| ^ d) := le_max_right _ _
    nlinarith [pow_nonneg (abs_nonneg x) d]
  calc
    |f (c * x)| ≤ C * (1 + |c * x| ^ d) := hf (c * x)
    _ ≤ C * (max 1 (|c| ^ d) * (1 + |x| ^ d)) := mul_le_mul_of_nonneg_left h1 hC
    _ = C * max 1 (|c| ^ d) * (1 + |x| ^ d) := by ring

lemma HasPolyGrowth.comp_add_const {f : ℝ → ℝ} (b : ℝ) (hf : HasPolyGrowth f) :
    HasPolyGrowth (fun x ↦ f (x + b)) := by
  rcases hf with ⟨C, d, hC, hf⟩
  refine ⟨C * (1 + (2 : ℝ) ^ d * max 1 (|b| ^ d)), d, by positivity, fun x ↦ ?_⟩
  have htri : |x + b| ≤ |x| + |b| := abs_add_le x b
  have hpow : |x + b| ^ d ≤ (2 : ℝ) ^ d * (|x| ^ d + |b| ^ d) := by
    have hmax : |x| + |b| ≤ 2 * max |x| |b| := by
      linarith [le_max_left |x| |b|, le_max_right |x| |b|]
    have h1 : |x + b| ^ d ≤ (2 * max |x| |b|) ^ d :=
      pow_le_pow_left₀ (abs_nonneg _) (htri.trans hmax) d
    have h2 : (max |x| |b|) ^ d ≤ |x| ^ d + |b| ^ d := by
      rcases le_total |x| |b| with h | h
      · rw [max_eq_right h]; linarith [pow_nonneg (abs_nonneg x) d]
      · rw [max_eq_left h]; linarith [pow_nonneg (abs_nonneg b) d]
    calc
      |x + b| ^ d ≤ (2 * max |x| |b|) ^ d := h1
      _ = (2 : ℝ) ^ d * (max |x| |b|) ^ d := mul_pow _ _ _
      _ ≤ (2 : ℝ) ^ d * (|x| ^ d + |b| ^ d) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
  have h1 : 1 + |x + b| ^ d ≤ (1 + (2 : ℝ) ^ d * max 1 (|b| ^ d)) * (1 + |x| ^ d) := by
    have hm1 : 1 ≤ max 1 (|b| ^ d) := le_max_left _ _
    have hm2 : |b| ^ d ≤ max 1 (|b| ^ d) := le_max_right _ _
    have h2d : (0 : ℝ) ≤ (2 : ℝ) ^ d := by positivity
    have hx : (0 : ℝ) ≤ |x| ^ d := pow_nonneg (abs_nonneg x) d
    have h2m : (2 : ℝ) ^ d ≤ (2 : ℝ) ^ d * max 1 (|b| ^ d) := le_mul_of_one_le_right h2d hm1
    have h2b : (2 : ℝ) ^ d * |b| ^ d ≤ (2 : ℝ) ^ d * max 1 (|b| ^ d) :=
      mul_le_mul_of_nonneg_left hm2 h2d
    nlinarith [hpow, h2m, h2b, hx]
  calc
    |f (x + b)| ≤ C * (1 + |x + b| ^ d) := hf (x + b)
    _ ≤ C * ((1 + (2 : ℝ) ^ d * max 1 (|b| ^ d)) * (1 + |x| ^ d)) :=
        mul_le_mul_of_nonneg_left h1 hC
    _ = C * (1 + (2 : ℝ) ^ d * max 1 (|b| ^ d)) * (1 + |x| ^ d) := by ring

lemma HasPolyGrowth.polynomial (P : Polynomial ℝ) : HasPolyGrowth (fun x ↦ P.eval x) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa [Polynomial.eval_add] using hp.add hq
  | monomial n a =>
    simpa [Polynomial.eval_monomial] using (HasPolyGrowth.pow n).const_mul a

lemma HasPolyGrowth.hermiteReal (n : ℕ) : HasPolyGrowth (ProbabilityTheory.hermiteReal n) := by
  have h := HasPolyGrowth.polynomial ((Polynomial.hermite n).map (Int.castRingHom ℝ))
  have heq : (fun x : ℝ ↦ ((Polynomial.hermite n).map (Int.castRingHom ℝ)).eval x) =
      ProbabilityTheory.hermiteReal n := by
    ext x; simp [ProbabilityTheory.hermiteReal, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  rwa [heq] at h

/-- Every real power `x ↦ x ^ n` lies in `L^p(N(m, v))` for every `p : ℝ≥0`. -/
lemma memLp_pow_gaussianReal (m : ℝ) (v : ℝ≥0) (n : ℕ) (p : ℝ≥0) :
    MemLp (fun x : ℝ ↦ x ^ n) p (gaussianReal m v) := by
  induction n generalizing p with
  | zero =>
    simpa using memLp_const (1 : ℝ) (p := (p : ℝ≥0∞)) (μ := gaussianReal m v)
  | succ n ih =>
    have hmul : (fun x : ℝ ↦ x ^ (n + 1)) = (fun x : ℝ ↦ x ^ n) * (id : ℝ → ℝ) := by
      ext x; simp [pow_succ]
    rw [hmul]
    have h1 : MemLp (fun x : ℝ ↦ x ^ n) ((2 * p : ℝ≥0) : ℝ≥0∞) (gaussianReal m v) := ih (2 * p)
    have h2 : MemLp (id : ℝ → ℝ) ((2 * p : ℝ≥0) : ℝ≥0∞) (gaussianReal m v) :=
      memLp_id_gaussianReal (2 * p)
    have htr : ENNReal.HolderTriple ((2 * p : ℝ≥0) : ℝ≥0∞) ((2 * p : ℝ≥0) : ℝ≥0∞) (p : ℝ≥0∞) := by
      constructor
      by_cases hp : p = 0
      · subst hp; simp
      · have hp' : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast hp
        rw [ENNReal.coe_mul, ENNReal.coe_ofNat, ENNReal.mul_inv (Or.inl two_ne_zero)
          (Or.inl ENNReal.ofNat_ne_top), ← two_mul, ← mul_assoc,
          ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    exact h1.mul h2

/-- Any measurable function of polynomial growth lies in `L^p(N(m, v))` for every `p : ℝ≥0`. -/
lemma HasPolyGrowth.memLp {h : ℝ → ℝ} (hm : Measurable h) (hg : HasPolyGrowth h)
    (m : ℝ) (v : ℝ≥0) (p : ℝ≥0) :
    MemLp h p (gaussianReal m v) := by
  rcases hg with ⟨C, d, hC, hb⟩
  have hdom : MemLp (fun x : ℝ ↦ C * (1 + |x| ^ d)) p (gaussianReal m v) := by
    have h1 : MemLp (fun _ : ℝ ↦ (1 : ℝ)) p (gaussianReal m v) := memLp_const 1
    have h2 : MemLp (fun x : ℝ ↦ |x| ^ d) p (gaussianReal m v) := by
      have habs : MemLp (fun x : ℝ ↦ x ^ d) p (gaussianReal m v) := memLp_pow_gaussianReal m v d p
      exact habs.abs.ae_eq (ae_of_all _ fun x ↦ by simp [Pi.abs_apply, abs_pow])
    exact (h1.add h2).const_mul C
  refine hdom.mono' hm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  exact hb x

lemma HasPolyGrowth.memLp_two {h : ℝ → ℝ} (hm : Measurable h) (hg : HasPolyGrowth h)
    (m : ℝ) (v : ℝ≥0) :
    MemLp h 2 (gaussianReal m v) :=
  hg.memLp hm m v 2

lemma HasPolyGrowth.integrable {h : ℝ → ℝ} (hm : Measurable h) (hg : HasPolyGrowth h)
    (m : ℝ) (v : ℝ≥0) :
    Integrable h (gaussianReal m v) :=
  memLp_one_iff_integrable.mp (hg.memLp hm m v 1)

/-- For any `L²(μ)` function `h`, `0 < ∫ x, h x ^ 2 ∂μ` holds iff `h` is not `μ`-a.e. zero. -/
lemma integral_sq_pos_iff_of_memLp {μ : Measure ℝ} {h : ℝ → ℝ} (hh : MemLp h 2 μ) :
    0 < ∫ x, h x ^ 2 ∂μ ↔ ¬ (h =ᵐ[μ] 0) := by
  have hnn : 0 ≤ ∫ x, h x ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  rw [lt_iff_le_and_ne, and_iff_right hnn, ne_comm, ne_eq,
    integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hh.integrable_sq]
  refine not_congr ⟨fun hsq ↦ ?_, fun h0 ↦ ?_⟩
  · filter_upwards [hsq] with x hx
    exact sq_eq_zero_iff.mp hx
  · filter_upwards [h0] with x hx
    simp only [Pi.zero_apply] at hx ⊢
    rw [hx, zero_pow two_ne_zero]

/-- A continuous `L²(N(m, v))` function (`v ≠ 0`) that is nonzero at some point has strictly
positive `L²` energy under `gaussianReal m v`. -/
lemma integral_sq_pos_of_continuous_gaussianReal {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    {h : ℝ → ℝ} (hc : Continuous h) (hh : MemLp h 2 (gaussianReal m v))
    (hne : ∃ x : ℝ, h x ≠ 0) :
    0 < ∫ x, h x ^ 2 ∂(gaussianReal m v) := by
  rw [integral_sq_pos_iff_of_memLp hh]
  intro hae
  obtain ⟨x₀, hx₀⟩ := hne
  set U : Set ℝ := {x : ℝ | h x ≠ 0}
  have hU_open : IsOpen U := isOpen_ne.preimage hc
  have hvol_pos : 0 < volume U := hU_open.measure_pos volume ⟨x₀, hx₀⟩
  have hgauss_zero : gaussianReal m v U = 0 := by
    have hae' : ∀ᵐ x ∂(gaussianReal m v), h x = 0 := hae
    exact ae_iff.mp hae'
  rw [gaussianReal_of_var_ne_zero m hv, withDensity_apply _ hU_open.measurableSet] at hgauss_zero
  have hpdf_zero : ∀ᵐ x ∂(volume.restrict U), gaussianPDF m v x = 0 :=
    (lintegral_eq_zero_iff (measurable_gaussianPDF m v)).mp hgauss_zero
  rw [ae_restrict_iff' hU_open.measurableSet] at hpdf_zero
  have hvol_zero : volume U = 0 := by
    have hnot : ∀ᵐ x ∂volume, x ∉ U := by
      filter_upwards [hpdf_zero] with x hx hmem
      exact absurd (hx hmem) (gaussianPDF_pos m hv x).ne'
    simpa [Set.compl_def] using ae_iff.mp hnot
  exact hvol_pos.ne' hvol_zero

lemma memLp_hermiteReal_gaussianReal (n : ℕ) (p : ℝ≥0) :
    MemLp (hermiteReal n) p (gaussianReal 0 1) :=
  (HasPolyGrowth.hermiteReal n).memLp (measurable_hermiteReal n) 0 1 p

lemma memLp_two_hermiteReal_gaussianReal (n : ℕ) :
    MemLp (hermiteReal n) 2 (gaussianReal 0 1) :=
  (HasPolyGrowth.hermiteReal n).memLp_two (measurable_hermiteReal n) 0 1

/-- Polynomial times standard Gaussian density vanishes at `±∞`. -/
lemma tendsto_poly_mul_gaussianPDFReal_zero_one_atTop {f : ℝ → ℝ} (hf : HasPolyGrowth f) :
    Tendsto (fun x : ℝ ↦ f x * gaussianPDFReal 0 1 x) atTop (𝓝 0) := by
  rcases hf with ⟨C, d, hC, hb⟩
  have hdom : Tendsto (fun r : ℝ ↦ (C * (1 + r ^ d)) * ((√(2 * π))⁻¹ * rexp (-(r ^ 2 / 2))))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ ↦ rexp (-(r ^ 2 / 2))) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      have hsq : Tendsto (fun r : ℝ ↦ r ^ 2 / 2) atTop atTop :=
        (tendsto_pow_atTop two_ne_zero).atTop_div_const zero_lt_two
      exact tendsto_neg_atTop_atBot.comp hsq
    have h2 : Tendsto (fun r : ℝ ↦ r ^ d * rexp (-(r ^ 2 / 2))) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun r : ℝ ↦ r ^ d * rexp (-r + 1 / 2)) ?_ ?_
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hr d) (Real.exp_pos _).le)]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg hr d)
        nlinarith [sq_nonneg (r - 1)]
      · have heq : (fun r : ℝ ↦ r ^ d * rexp (-r + 1 / 2)) =
            fun r : ℝ ↦ rexp (1 / 2) * (r ^ d * rexp (-r)) := by
          ext r; rw [Real.exp_add]; ring
        rw [heq]
        simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d).const_mul (rexp (1 / 2))
    have hcomb : Tendsto (fun r : ℝ ↦
        C * (√(2 * π))⁻¹ * (rexp (-(r ^ 2 / 2)) + r ^ d * rexp (-(r ^ 2 / 2)))) atTop (𝓝 0) := by
      simpa using (h1.add h2).const_mul (C * (√(2 * π))⁻¹)
    refine hcomb.congr fun r ↦ by ring
  have hzero : Tendsto (fun x : ℝ ↦ (C * (1 + |x| ^ d)) * gaussianPDFReal 0 1 x) atTop (𝓝 0) := by
    refine (hdom.comp tendsto_abs_atTop_atTop).congr fun x ↦ ?_
    simp only [Function.comp_apply, gaussianPDFReal_zero_one_eq, sq_abs]
    ring_nf
  refine squeeze_zero_norm (fun x ↦ ?_) hzero
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 x)]
  exact mul_le_mul_of_nonneg_right (hb x) (gaussianPDFReal_nonneg 0 1 x)

lemma tendsto_poly_mul_gaussianPDFReal_zero_one_atBot {f : ℝ → ℝ} (hf : HasPolyGrowth f) :
    Tendsto (fun x : ℝ ↦ f x * gaussianPDFReal 0 1 x) atBot (𝓝 0) := by
  have hneg : HasPolyGrowth (fun x : ℝ ↦ f (-x)) := by
    simpa using hf.comp_mul_const (-1)
  have htop := tendsto_poly_mul_gaussianPDFReal_zero_one_atTop hneg
  refine (htop.comp tendsto_neg_atBot_atTop).congr fun x ↦ ?_
  simp [gaussianPDFReal_zero_one_neg]

/-- **Gaussian Integration by Parts (Stein's Lemma):** for any differentiable `f : ℝ → ℝ` with
polynomial growth and integrable `f'`, `x ↦ x * f x` under `N(0, 1)`,
`∫ x, x * f x ∂(gaussianReal 0 1) = ∫ x, f' x ∂(gaussianReal 0 1)`. -/
theorem integral_mul_gaussianReal_eq_integral_deriv {f f' : ℝ → ℝ}
    (hderiv : ∀ x : ℝ, HasDerivAt f (f' x) x)
    (hpoly : HasPolyGrowth f)
    (hf'_int : Integrable f' (gaussianReal 0 1))
    (hxf_int : Integrable (fun x : ℝ ↦ x * f x) (gaussianReal 0 1)) :
    ∫ x, x * f x ∂(gaussianReal 0 1) = ∫ x, f' x ∂(gaussianReal 0 1) := by
  have hpdf_int : Integrable (fun x : ℝ ↦ (f' x - x * f x) * gaussianPDFReal 0 1 x) volume := by
    have hsub : Integrable (fun x : ℝ ↦ f' x - x * f x) (gaussianReal 0 1) := hf'_int.sub hxf_int
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integrable_withDensity_iff (measurable_gaussianPDF 0 1)
        (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at hsub
    refine hsub.congr (ae_of_all _ fun x ↦ ?_)
    simp [toReal_gaussianPDF]
  have hderiv_prod : ∀ x : ℝ,
      HasDerivAt (fun t : ℝ ↦ f t * gaussianPDFReal 0 1 t)
        ((f' x - x * f x) * gaussianPDFReal 0 1 x) x := fun x ↦ by
    convert (hderiv x).mul (hasDerivAt_gaussianPDFReal_zero_one x) using 1
    ring
  have hzero : ∫ x : ℝ, (f' x - x * f x) * gaussianPDFReal 0 1 x = 0 := by
    simpa using integral_of_hasDerivAt_of_tendsto hderiv_prod hpdf_int
      (tendsto_poly_mul_gaussianPDFReal_zero_one_atBot hpoly)
      (tendsto_poly_mul_gaussianPDFReal_zero_one_atTop hpoly)
  have hgauss : ∫ x, (f' x - x * f x) ∂(gaussianReal 0 1) = 0 := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    simpa [smul_eq_mul, mul_comm] using hzero
  rw [integral_sub hf'_int hxf_int] at hgauss
  linarith

/-- One-step lowering identity for Hermite inner products against any polynomial `P ∈ ℝ[X]`:
`∫ P(x) He_{n+1}(x) dN(0, 1) = ∫ P'(x) He_n(x) dN(0, 1)`. -/
lemma integral_poly_mul_hermiteReal_succ (P : Polynomial ℝ) (n : ℕ) :
    ∫ x, P.eval x * hermiteReal (n + 1) x ∂(gaussianReal 0 1) =
      ∫ x, (Polynomial.derivative P).eval x * hermiteReal n x ∂(gaussianReal 0 1) := by
  let Q : Polynomial ℝ := (Polynomial.hermite n).map (Int.castRingHom ℝ)
  have hQ_eval : ∀ x : ℝ, Q.eval x = hermiteReal n x := fun x ↦ by
    simp [Q, hermiteReal, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  have hQd_eval : ∀ x : ℝ, (Polynomial.derivative Q).eval x =
      Polynomial.aeval x (Polynomial.derivative (Polynomial.hermite n)) := fun x ↦ by
    simp [Q, Polynomial.derivative_map, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun t : ℝ ↦ P.eval t * hermiteReal n t)
        ((Polynomial.derivative P).eval x * hermiteReal n x +
          P.eval x * Polynomial.aeval x (Polynomial.derivative (Polynomial.hermite n))) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ ↦ P.eval t) ((Polynomial.derivative P).eval x) x :=
      P.hasDerivAt x
    have h2 : HasDerivAt (fun t : ℝ ↦ Q.eval t) ((Polynomial.derivative Q).eval x) x :=
      Q.hasDerivAt x
    simpa only [hQ_eval, hQd_eval] using h1.fun_mul h2
  have hstein := integral_mul_gaussianReal_eq_integral_deriv hderiv
    ((HasPolyGrowth.polynomial P).mul (HasPolyGrowth.hermiteReal n))
    (((HasPolyGrowth.polynomial (Polynomial.derivative P)).mul (HasPolyGrowth.hermiteReal n)).add
      ((HasPolyGrowth.polynomial P).mul
        (HasPolyGrowth.polynomial (Polynomial.derivative Q))) |>.integrable
        (by fun_prop) 0 1 |> fun h ↦ by simpa only [hQd_eval] using h)
    ((HasPolyGrowth.id.mul ((HasPolyGrowth.polynomial P).mul
      (HasPolyGrowth.hermiteReal n))).integrable (by fun_prop) 0 1)
  have h1_int : Integrable (fun x : ℝ ↦ x * (P.eval x * hermiteReal n x)) (gaussianReal 0 1) :=
    (HasPolyGrowth.id.mul ((HasPolyGrowth.polynomial P).mul
      (HasPolyGrowth.hermiteReal n))).integrable (by fun_prop) 0 1
  have h2_int : Integrable
      (fun x : ℝ ↦ P.eval x * Polynomial.aeval x (Polynomial.derivative (Polynomial.hermite n)))
      (gaussianReal 0 1) := by
    have h := ((HasPolyGrowth.polynomial P).mul
      (HasPolyGrowth.polynomial (Polynomial.derivative Q))).integrable (by fun_prop) 0 1
    simpa only [hQd_eval] using h
  have h3_int : Integrable
      (fun x : ℝ ↦ (Polynomial.derivative P).eval x * hermiteReal n x) (gaussianReal 0 1) :=
    ((HasPolyGrowth.polynomial (Polynomial.derivative P)).mul
      (HasPolyGrowth.hermiteReal n)).integrable (by fun_prop) 0 1
  have hrew : (fun x : ℝ ↦ P.eval x * hermiteReal (n + 1) x) =
      fun x : ℝ ↦ x * (P.eval x * hermiteReal n x) -
        P.eval x * Polynomial.aeval x (Polynomial.derivative (Polynomial.hermite n)) := by
    ext x; rw [hermiteReal_succ]; ring
  rw [hrew, integral_sub h1_int h2_int, hstein, integral_add h3_int h2_int]
  ring

/-- General polynomial-Hermite Gaussian integration identity:
`∫ P(x) He_n(x) dN(0, 1) = ∫ (derivative^[n] P)(x) dN(0, 1)`. -/
theorem integral_poly_mul_hermiteReal_eq_iterate_derivative (P : Polynomial ℝ) (n : ℕ) :
    ∫ x, P.eval x * hermiteReal n x ∂(gaussianReal 0 1) =
      ∫ x, (Polynomial.derivative^[n] P).eval x ∂(gaussianReal 0 1) := by
  induction n generalizing P with
  | zero => simp [hermiteReal_zero]
  | succ n ih =>
    rw [integral_poly_mul_hermiteReal_succ P n, ih (Polynomial.derivative P),
      Function.iterate_succ_apply]

/-- **Exact Gaussian Orthogonality & Norms of Probabilists' Hermite Polynomials:**
`∫ He_m(x) He_n(x) dN(0, 1) = if m = n then n! else 0`. -/
theorem integral_hermiteReal_mul_hermiteReal_gaussianReal (m n : ℕ) :
    ∫ x, hermiteReal m x * hermiteReal n x ∂(gaussianReal 0 1) =
      if m = n then (n ! : ℝ) else 0 := by
  have hmap_iter : ∀ (k : ℕ) (p : Polynomial ℤ),
      Polynomial.derivative^[k] (p.map (Int.castRingHom ℝ)) =
        (Polynomial.derivative^[k] p).map (Int.castRingHom ℝ) := by
    intro k p
    induction k generalizing p with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Polynomial.derivative_map, ih]
  have hcase : ∀ a b : ℕ, a ≤ b →
      ∫ x, hermiteReal a x * hermiteReal b x ∂(gaussianReal 0 1) =
        if a = b then (b ! : ℝ) else 0 := by
    intro a b hab
    let Pa : Polynomial ℝ := (Polynomial.hermite a).map (Int.castRingHom ℝ)
    have hPa : ∀ x : ℝ, Pa.eval x = hermiteReal a x := fun x ↦ by
      simp [Pa, hermiteReal, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    simp_rw [← hPa]
    rw [integral_poly_mul_hermiteReal_eq_iterate_derivative Pa b, hmap_iter]
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp [Polynomial.iterate_derivative_hermite_self]
    · simp [hlt.ne, Polynomial.iterate_derivative_hermite_of_lt hlt]
  rcases le_total m n with hle | hge
  · exact hcase m n hle
  · rw [show (fun x : ℝ ↦ hermiteReal m x * hermiteReal n x) =
        fun x : ℝ ↦ hermiteReal n x * hermiteReal m x from funext fun x ↦ mul_comm _ _,
      hcase n m hge]
    by_cases heq : m = n
    · subst heq; simp
    · simp [heq, Ne.symm heq]

/-! ### Section 2: Completeness & the Hermite `HilbertBasis` of `L²(N(0, 1))` -/

/-- Normalized `n`-th Hermite function `x ↦ He_n(x) / √(n!)` as an element of `L²(N(0, 1))`. -/
noncomputable def hermiteL2 (n : ℕ) : Lp ℝ 2 (gaussianReal 0 1) :=
  ((memLp_two_hermiteReal_gaussianReal n).const_mul (√(n ! : ℝ))⁻¹).toLp
    (fun x : ℝ ↦ (√(n ! : ℝ))⁻¹ * hermiteReal n x)

lemma hermiteL2_coeFn_ae (n : ℕ) :
    (hermiteL2 n : ℝ → ℝ) =ᵐ[gaussianReal 0 1] fun x : ℝ ↦ (√(n ! : ℝ))⁻¹ * hermiteReal n x :=
  MemLp.coeFn_toLp _

/-- The normalized Hermite functions form an orthonormal sequence in `L²(N(0, 1))`. -/
theorem orthonormal_hermiteL2 : Orthonormal ℝ hermiteL2 := by
  rw [orthonormal_iff_ite]
  intro m n
  rw [L2.inner_def]
  have hae : (fun x : ℝ ↦ inner ℝ ((hermiteL2 m : ℝ → ℝ) x) ((hermiteL2 n : ℝ → ℝ) x)) =ᵐ[
      gaussianReal 0 1]
      fun x : ℝ ↦ ((√(m ! : ℝ))⁻¹ * (√(n ! : ℝ))⁻¹) * (hermiteReal m x * hermiteReal n x) := by
    filter_upwards [hermiteL2_coeFn_ae m, hermiteL2_coeFn_ae n] with x hxm hxn
    rw [hxm, hxn, RCLike.inner_apply, conj_trivial]
    ring
  rw [integral_congr_ae hae, integral_const_mul,
    integral_hermiteReal_mul_hermiteReal_gaussianReal m n]
  by_cases h : m = n
  · subst h
    simp only [↓reduceIte]
    have hpos : (0 : ℝ) < (m ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    rw [← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  · simp [h]

/-- Every monomial `X^n` lies in the `ℝ`-linear span of `{He_0, ..., He_n}`. -/
private lemma monomial_mem_span_hermite (n : ℕ) :
    (Polynomial.X ^ n : Polynomial ℝ) ∈
      Submodule.span ℝ (Set.range fun k : ℕ ↦ (Polynomial.hermite k).map (Int.castRingHom ℝ)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    let Hn : Polynomial ℝ := (Polynomial.hermite n).map (Int.castRingHom ℝ)
    have hHn_mem : Hn ∈ Submodule.span ℝ
        (Set.range fun k : ℕ ↦ (Polynomial.hermite k).map (Int.castRingHom ℝ)) :=
      Submodule.subset_span ⟨n, rfl⟩
    have hHn_deg : Hn.natDegree = n := by
      dsimp only [Hn]
      rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, Polynomial.natDegree_hermite]
    have hHn_lead : Hn.leadingCoeff = 1 := by
      dsimp only [Hn]
      rw [Polynomial.leadingCoeff_map_of_injective Int.cast_injective,
        Polynomial.leadingCoeff_hermite, map_one]
    have hdiff_lt : (Polynomial.X ^ n - Hn).natDegree < n ∨ Polynomial.X ^ n - Hn = 0 := by
      by_cases h0 : Polynomial.X ^ n - Hn = 0
      · exact Or.inr h0
      · left
        refine lt_of_le_of_ne ?_ ?_
        · exact (Polynomial.natDegree_sub_le _ _).trans
            (max_le (by simp) hHn_deg.le)
        · intro heq
          have hcoeff : (Polynomial.X ^ n - Hn).coeff n = 0 := by
            rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_self, ← hHn_deg,
              Polynomial.coeff_natDegree, hHn_lead, sub_self]
          have hne :
              (Polynomial.X ^ n - Hn).coeff (Polynomial.X ^ n - Hn).natDegree ≠ 0 :=
            Polynomial.leadingCoeff_ne_zero.mpr h0
          rw [heq] at hne
          exact hne hcoeff
    have hdiff_mem : Polynomial.X ^ n - Hn ∈
        Submodule.span ℝ
          (Set.range fun k : ℕ ↦ (Polynomial.hermite k).map (Int.castRingHom ℝ)) := by
      rcases hdiff_lt with hlt | h0
      · have hsum := Polynomial.as_sum_range' (Polynomial.X ^ n - Hn) n hlt
        rw [hsum]
        refine Submodule.sum_mem _ fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul]
        exact Submodule.smul_mem _ _ (ih k hk)
      · rw [h0]; exact Submodule.zero_mem _
    have hadd : (Polynomial.X ^ n : Polynomial ℝ) = (Polynomial.X ^ n - Hn) + Hn := by ring
    rw [hadd]
    exact Submodule.add_mem _ hdiff_mem hHn_mem

/-- **Completeness of Probabilists' Hermite Polynomials in `L²(N(0, 1))`:**
if `g ∈ L²(N(0, 1))` is orthogonal to every `hermiteL2 n`, then `g = 0`.
Proved conceptually via `integral_tsum` and characteristic-function uniqueness
(`Measure.ext_of_charFun`). -/
theorem orthogonal_hermiteL2_eq_bot :
    (Submodule.span ℝ (Set.range hermiteL2))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro g hg
  -- Step 1: `g` is orthogonal to every polynomial `P` in the span of `hermite`
  have horth_hermite : ∀ k : ℕ, ∫ x, hermiteReal k x * (g : ℝ → ℝ) x ∂(gaussianReal 0 1) = 0 := by
    intro k
    have hinner : inner ℝ (hermiteL2 k) g = 0 :=
      Submodule.inner_right_of_mem_orthogonal
        (K := Submodule.span ℝ (Set.range hermiteL2))
        (Submodule.subset_span (Set.mem_range_self k)) hg
    rw [L2.inner_def] at hinner
    have hae : (fun x : ℝ ↦ inner ℝ ((hermiteL2 k : ℝ → ℝ) x) ((g : ℝ → ℝ) x)) =ᵐ[
        gaussianReal 0 1]
        fun x : ℝ ↦ (√(k ! : ℝ))⁻¹ * (hermiteReal k x * (g : ℝ → ℝ) x) := by
      filter_upwards [hermiteL2_coeFn_ae k] with x hxk
      rw [hxk, RCLike.inner_apply, conj_trivial]
      ring
    rw [integral_congr_ae hae, integral_const_mul] at hinner
    have hpos : (0 : ℝ) < (k ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    exact (mul_eq_zero.mp hinner).resolve_left (inv_ne_zero (Real.sqrt_pos.mpr hpos).ne')
  have horth_span : ∀ P : Polynomial ℝ,
      P ∈ Submodule.span ℝ (Set.range fun k : ℕ ↦ (Polynomial.hermite k).map (Int.castRingHom ℝ)) →
        ∫ x, P.eval x * (g : ℝ → ℝ) x ∂(gaussianReal 0 1) = 0 := by
    intro P hP
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
    · rintro _ ⟨k, rfl⟩
      have heq : (fun x : ℝ ↦ ((Polynomial.hermite k).map (Int.castRingHom ℝ)).eval x *
            (g : ℝ → ℝ) x) = fun x : ℝ ↦ hermiteReal k x * (g : ℝ → ℝ) x := by
        ext x; simp [hermiteReal, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      rw [heq]
      exact horth_hermite k
    · simp
    · intro p q _ _ hp hq
      have hg2 : MemLp (g : ℝ → ℝ) 2 (gaussianReal 0 1) := Lp.memLp g
      have hp_int : Integrable (fun x : ℝ ↦ p.eval x * (g : ℝ → ℝ) x) (gaussianReal 0 1) :=
        memLp_one_iff_integrable.mp
          (((HasPolyGrowth.polynomial p).memLp_two (by fun_prop) 0 1).mul hg2)
      have hq_int : Integrable (fun x : ℝ ↦ q.eval x * (g : ℝ → ℝ) x) (gaussianReal 0 1) :=
        memLp_one_iff_integrable.mp
          (((HasPolyGrowth.polynomial q).memLp_two (by fun_prop) 0 1).mul hg2)
      have hadd : (fun x : ℝ ↦ (p + q).eval x * (g : ℝ → ℝ) x) =
          fun x : ℝ ↦ p.eval x * (g : ℝ → ℝ) x + q.eval x * (g : ℝ → ℝ) x := by
        ext x; simp [Polynomial.eval_add, add_mul]
      rw [hadd, integral_add hp_int hq_int, hp, hq, add_zero]
    · intro c p _ hp
      have hsmul : (fun x : ℝ ↦ (c • p).eval x * (g : ℝ → ℝ) x) =
          fun x : ℝ ↦ c * (p.eval x * (g : ℝ → ℝ) x) := by
        ext x; simp [Polynomial.eval_smul, mul_assoc]
      rw [hsmul, integral_const_mul, hp, mul_zero]
  have horth_pow : ∀ n : ℕ, ∫ x, x ^ n * (g : ℝ → ℝ) x ∂(gaussianReal 0 1) = 0 := fun n ↦ by
    simpa [Polynomial.eval_pow, Polynomial.eval_X] using
      horth_span (Polynomial.X ^ n) (monomial_mem_span_hermite n)
  -- Step 2: Fourier transform `∫ exp (i t x) g(x) dN(0, 1) = 0` for all `t : ℝ` via `integral_tsum`
  have hg2 : MemLp (g : ℝ → ℝ) 2 (gaussianReal 0 1) := Lp.memLp g
  have hfourier : ∀ t : ℝ,
      ∫ x : ℝ, Complex.exp ((t * x : ℝ) * Complex.I) * ((g : ℝ → ℝ) x : ℂ)
        ∂(gaussianReal 0 1) = 0 := by
    intro t
    let F : ℕ → ℝ → ℂ := fun n x ↦
      (((t * x : ℝ) * Complex.I) ^ n / (n ! : ℂ)) * ((g : ℝ → ℝ) x : ℂ)
    have hF_int : ∀ n : ℕ, Integrable (F n) (gaussianReal 0 1) := by
      intro n
      have hreal : Integrable (fun x : ℝ ↦ x ^ n * (g : ℝ → ℝ) x) (gaussianReal 0 1) :=
        memLp_one_iff_integrable.mp (((HasPolyGrowth.pow n).memLp_two (by fun_prop) 0 1).mul hg2)
      have hrew : F n = fun x : ℝ ↦
          (((t : ℂ) * Complex.I) ^ n / (n ! : ℂ)) * (((x ^ n * (g : ℝ → ℝ) x : ℝ) : ℂ)) := by
        ext x; dsimp only [F]; push_cast; ring
      rw [hrew]
      exact hreal.ofReal.const_mul _
    have hnorm_sum : Summable (fun n : ℕ ↦ ∫ x : ℝ, ‖F n x‖ ∂(gaussianReal 0 1)) := by
      have hexp_L2 : MemLp (fun x : ℝ ↦ rexp (|t| * |x|)) 2 (gaussianReal 0 1) := by
        refine (memLp_two_iff_integrable_sq (by fun_prop)).mpr ?_
        have hpos_int : Integrable (fun x : ℝ ↦ rexp (2 * |t| * x)) (gaussianReal 0 1) := by
          simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (2 * |t|)
        have hneg_int : Integrable (fun x : ℝ ↦ rexp (-(2 * |t|) * x)) (gaussianReal 0 1) := by
          simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-(2 * |t|))
        refine (hpos_int.add hneg_int).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← Real.exp_nat_mul]
        have h1 : (2 : ℕ) * (|t| * |x|) = 2 * |t| * |x| := by push_cast; ring
        rw [h1]
        rcases le_or_gt 0 x with hx | hx
        · rw [abs_of_nonneg hx]
          change rexp (2 * |t| * x) ≤ rexp (2 * |t| * x) + rexp (-(2 * |t|) * x)
          linarith [Real.exp_pos (-(2 * |t|) * x)]
        · rw [abs_of_neg hx]
          have : 2 * |t| * -x = -(2 * |t|) * x := by ring
          rw [this]
          change rexp (-(2 * |t|) * x) ≤ rexp (2 * |t| * x) + rexp (-(2 * |t|) * x)
          linarith [Real.exp_pos (2 * |t| * x)]
      have hdom_int : Integrable (fun x : ℝ ↦ rexp (|t| * |x|) * |(g : ℝ → ℝ) x|)
          (gaussianReal 0 1) :=
        memLp_one_iff_integrable.mp (hexp_L2.mul hg2.abs)
      have htsum_eq : ∀ x : ℝ,
          HasSum (fun n : ℕ ↦ ‖F n x‖) (rexp (|t| * |x|) * |(g : ℝ → ℝ) x|) := by
        intro x
        have hrew : (fun n : ℕ ↦ ‖F n x‖) =
            fun n : ℕ ↦ ((|t| * |x|) ^ n / (n ! : ℝ)) * |(g : ℝ → ℝ) x| := by
          ext n
          simp only [F, norm_mul, norm_div, norm_pow, Complex.norm_real, Complex.norm_I,
            mul_one, Real.norm_eq_abs, Complex.norm_natCast]
        rw [hrew]
        have hhs : HasSum (fun n : ℕ ↦ (|t| * |x|) ^ n / (n ! : ℝ)) (rexp (|t| * |x|)) := by
          simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (|t| * |x|)
        exact hhs.mul_right |(g : ℝ → ℝ) x|
      refine summable_of_sum_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (c := ∫ x : ℝ, rexp (|t| * |x|) * |(g : ℝ → ℝ) x| ∂(gaussianReal 0 1)) fun s ↦ ?_
      rw [← integral_finsetSum s fun n _ ↦ (hF_int n).norm]
      have hsum_int : Integrable (fun x : ℝ ↦ ∑ n ∈ s, ‖F n x‖) (gaussianReal 0 1) := by
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s' ha ih =>
          have hfun : (fun x : ℝ ↦ ∑ n ∈ Finset.cons a s' ha, ‖F n x‖) =
              fun x : ℝ ↦ ‖F a x‖ + ∑ n ∈ s', ‖F n x‖ := by
            ext x; exact Finset.sum_cons ha
          rw [hfun]
          exact (hF_int a).norm.add ih
      exact integral_mono hsum_int hdom_int fun x ↦
        sum_le_hasSum s (fun n _ ↦ norm_nonneg _) (htsum_eq x)
    have htsum_pt : ∀ x : ℝ,
        ∑' n : ℕ, F n x = Complex.exp ((t * x : ℝ) * Complex.I) * ((g : ℝ → ℝ) x : ℂ) := by
      intro x
      have hhs : HasSum (fun n : ℕ ↦ ((t * x : ℝ) * Complex.I) ^ n / (n ! : ℂ))
          (Complex.exp ((t * x : ℝ) * Complex.I)) := by
        simpa [Complex.exp_eq_exp_ℂ] using
          NormedSpace.expSeries_div_hasSum_exp ((t * x : ℝ) * Complex.I)
      exact (hhs.mul_right ((g : ℝ → ℝ) x : ℂ)).tsum_eq
    have hsum := integral_tsum_of_summable_integral_norm hF_int hnorm_sum
    simp_rw [htsum_pt] at hsum
    rw [← hsum]
    have hzero_term : ∀ n : ℕ, ∫ x : ℝ, F n x ∂(gaussianReal 0 1) = 0 := fun n ↦ by
      have hrew : F n = fun x : ℝ ↦
          (((t : ℂ) * Complex.I) ^ n / (n ! : ℂ)) * (((x ^ n * (g : ℝ → ℝ) x : ℝ) : ℂ)) := by
        ext x; dsimp only [F]; push_cast; ring
      rw [hrew, integral_const_mul, integral_complex_ofReal, horth_pow n, Complex.ofReal_zero,
        mul_zero]
    simp [hzero_term]
  -- Step 3: Split `g = g⁺ - g⁻`, compare characteristic functions, apply `Measure.ext_of_charFun`
  let γ : Measure ℝ := gaussianReal (0 : ℝ) 1
  set gPos : ℝ → ℝ := fun x ↦ max ((g : ℝ → ℝ) x) 0
  set gNeg : ℝ → ℝ := fun x ↦ max (-((g : ℝ → ℝ) x)) 0
  have hg_int : Integrable (g : ℝ → ℝ) γ := hg2.integrable one_le_two
  have hgPos_int : Integrable gPos γ := hg_int.pos_part
  have hgNeg_int : Integrable gNeg γ := hg_int.neg.pos_part
  have hgPos_m : AEMeasurable (fun x ↦ ENNReal.ofReal (gPos x)) γ :=
    hgPos_int.aemeasurable.ennreal_ofReal
  have hgNeg_m : AEMeasurable (fun x ↦ ENNReal.ofReal (gNeg x)) γ :=
    hgNeg_int.aemeasurable.ennreal_ofReal
  set μPos : Measure ℝ := γ.withDensity (fun x ↦ ENNReal.ofReal (gPos x))
  set μNeg : Measure ℝ := γ.withDensity (fun x ↦ ENNReal.ofReal (gNeg x))
  have hfinPos : IsFiniteMeasure μPos := by
    constructor
    rw [show μPos Set.univ = ∫⁻ x, ENNReal.ofReal (gPos x) ∂γ by
      simp [μPos, withDensity_apply _ MeasurableSet.univ]]
    rw [← ofReal_integral_eq_lintegral_ofReal hgPos_int (ae_of_all _ fun x ↦ le_max_right _ _)]
    exact ENNReal.ofReal_lt_top
  have hfinNeg : IsFiniteMeasure μNeg := by
    constructor
    rw [show μNeg Set.univ = ∫⁻ x, ENNReal.ofReal (gNeg x) ∂γ by
      simp [μNeg, withDensity_apply _ MeasurableSet.univ]]
    rw [← ofReal_integral_eq_lintegral_ofReal hgNeg_int (ae_of_all _ fun x ↦ le_max_right _ _)]
    exact ENNReal.ofReal_lt_top
  have hchar : charFun μPos = charFun μNeg := by
    ext t
    rw [charFun_apply_real, charFun_apply_real,
      integral_withDensity_eq_integral_toReal_smul₀ hgPos_m
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul₀ hgNeg_m
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hP : (fun x : ℝ ↦ (ENNReal.ofReal (gPos x)).toReal •
          Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) =
        fun x : ℝ ↦ Complex.exp ((t * x : ℝ) * Complex.I) * (gPos x : ℂ) := by
      ext x
      rw [ENNReal.toReal_ofReal (le_max_right _ _), Complex.real_smul, mul_comm, Complex.ofReal_mul]
    have hN : (fun x : ℝ ↦ (ENNReal.ofReal (gNeg x)).toReal •
          Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) =
        fun x : ℝ ↦ Complex.exp ((t * x : ℝ) * Complex.I) * (gNeg x : ℂ) := by
      ext x
      rw [ENNReal.toReal_ofReal (le_max_right _ _), Complex.real_smul, mul_comm, Complex.ofReal_mul]
    rw [hP, hN]
    have hP_int :
        Integrable (fun x : ℝ ↦ Complex.exp ((t * x : ℝ) * Complex.I) * (gPos x : ℂ)) γ := by
      refine hgPos_int.norm.mono' ?_ (ae_of_all _ fun x ↦ ?_)
      · exact (Complex.continuous_exp.measurable.comp (by fun_prop)).aestronglyMeasurable.mul
          hgPos_int.ofReal.aestronglyMeasurable
      · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
    have hN_int :
        Integrable (fun x : ℝ ↦ Complex.exp ((t * x : ℝ) * Complex.I) * (gNeg x : ℂ)) γ := by
      refine hgNeg_int.norm.mono' ?_ (ae_of_all _ fun x ↦ ?_)
      · exact (Complex.continuous_exp.measurable.comp (by fun_prop)).aestronglyMeasurable.mul
          hgNeg_int.ofReal.aestronglyMeasurable
      · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
    have hdiff : (∫ x : ℝ, Complex.exp ((t * x : ℝ) * Complex.I) * (gPos x : ℂ) ∂γ) -
        (∫ x : ℝ, Complex.exp ((t * x : ℝ) * Complex.I) * (gNeg x : ℂ) ∂γ) = 0 := by
      rw [← integral_sub hP_int hN_int]
      have hsub : (fun x : ℝ ↦ Complex.exp ((t * x : ℝ) * Complex.I) * (gPos x : ℂ) -
            Complex.exp ((t * x : ℝ) * Complex.I) * (gNeg x : ℂ)) =
          fun x : ℝ ↦ Complex.exp ((t * x : ℝ) * Complex.I) * ((g : ℝ → ℝ) x : ℂ) := by
        ext x
        have hreal : gPos x - gNeg x = (g : ℝ → ℝ) x := by
          dsimp only [gPos, gNeg]
          rcases le_total 0 ((g : ℝ → ℝ) x) with h | h
          · rw [max_eq_left h, max_eq_right (by linarith)]; ring
          · rw [max_eq_right h, max_eq_left (by linarith)]; ring
        rw [← mul_sub, ← Complex.ofReal_sub, hreal]
      rw [hsub]
      exact hfourier t
    exact sub_eq_zero.mp hdiff
  have hμ_eq : μPos = μNeg := Measure.ext_of_charFun hchar
  -- Step 4: Test `μPos = μNeg` on `{g > 0}` and `{g < 0}` via a measurable representative of `g`
  obtain ⟨g₀, hg₀_meas, hg₀_ae⟩ := hg2.aestronglyMeasurable.aemeasurable
  have hpos_zero : ∀ᵐ x ∂γ, (g : ℝ → ℝ) x ≤ 0 := by
    let S : Set ℝ := {x : ℝ | 0 < g₀ x}
    have hS : MeasurableSet S := measurableSet_lt measurable_const hg₀_meas
    have hμNeg_S : μNeg S = 0 := by
      rw [show μNeg S = ∫⁻ x in S, ENNReal.ofReal (gNeg x) ∂γ from withDensity_apply _ hS]
      refine lintegral_eq_zero_iff' hgNeg_m.restrict |>.mpr ?_
      filter_upwards [ae_restrict_of_ae hg₀_ae, ae_restrict_mem hS] with x hx hmem
      simp only [Pi.zero_apply, gNeg, hx, ENNReal.ofReal_eq_zero, max_le_iff, le_refl, and_true]
      linarith [show (0 : ℝ) < g₀ x from hmem]
    have hμPos_S : ∫⁻ x in S, ENNReal.ofReal (gPos x) ∂γ = 0 := by
      rw [← withDensity_apply _ hS,
        show γ.withDensity (fun x ↦ ENNReal.ofReal (gPos x)) = μPos from rfl, hμ_eq, hμNeg_S]
    have hae_S : ∀ᵐ x ∂(γ.restrict S), ENNReal.ofReal (gPos x) = 0 :=
      (lintegral_eq_zero_iff' hgPos_m.restrict).mp hμPos_S
    rw [ae_restrict_iff' hS] at hae_S
    filter_upwards [hae_S, hg₀_ae] with x hx hgx
    by_contra hgt
    have hlt : 0 < g₀ x := by rw [← hgx]; exact lt_of_not_ge hgt
    have h0 := ENNReal.ofReal_eq_zero.mp (hx hlt)
    dsimp only [gPos] at h0
    linarith [le_max_left ((g : ℝ → ℝ) x) 0, hgx]
  have hneg_zero : ∀ᵐ x ∂γ, 0 ≤ (g : ℝ → ℝ) x := by
    let S : Set ℝ := {x : ℝ | g₀ x < 0}
    have hS : MeasurableSet S := measurableSet_lt hg₀_meas measurable_const
    have hμPos_S : μPos S = 0 := by
      rw [show μPos S = ∫⁻ x in S, ENNReal.ofReal (gPos x) ∂γ from withDensity_apply _ hS]
      refine lintegral_eq_zero_iff' hgPos_m.restrict |>.mpr ?_
      filter_upwards [ae_restrict_of_ae hg₀_ae, ae_restrict_mem hS] with x hx hmem
      simp only [Pi.zero_apply, gPos, hx, ENNReal.ofReal_eq_zero, max_le_iff, le_refl, and_true]
      linarith [show g₀ x < 0 from hmem]
    have hμNeg_S : ∫⁻ x in S, ENNReal.ofReal (gNeg x) ∂γ = 0 := by
      rw [← withDensity_apply _ hS,
        show γ.withDensity (fun x ↦ ENNReal.ofReal (gNeg x)) = μNeg from rfl, ← hμ_eq, hμPos_S]
    have hae_S : ∀ᵐ x ∂(γ.restrict S), ENNReal.ofReal (gNeg x) = 0 :=
      (lintegral_eq_zero_iff' hgNeg_m.restrict).mp hμNeg_S
    rw [ae_restrict_iff' hS] at hae_S
    filter_upwards [hae_S, hg₀_ae] with x hx hgx
    by_contra hlt
    have hgt : g₀ x < 0 := by rw [← hgx]; exact lt_of_not_ge hlt
    have h0 := ENNReal.ofReal_eq_zero.mp (hx hgt)
    dsimp only [gNeg] at h0
    linarith [le_max_left (-((g : ℝ → ℝ) x)) 0, hgx]
  have hae_zero : (g : ℝ → ℝ) =ᵐ[gaussianReal 0 1] (0 : Lp ℝ 2 (gaussianReal 0 1)) := by
    filter_upwards [hpos_zero, hneg_zero, Lp.coeFn_zero ℝ 2 (gaussianReal 0 1)] with x h1 h2 h3
    rw [h3, Pi.zero_apply]
    exact le_antisymm h1 h2
  exact Lp.ext_iff.mpr hae_zero

/-- **The Probabilists' Hermite Hilbert Basis of `L²(N(0, 1))`:**
complete orthonormal basis `hermiteHilbertBasis : HilbertBasis ℕ ℝ (Lp ℝ 2 (gaussianReal 0 1))`. -/
noncomputable def hermiteHilbertBasis : HilbertBasis ℕ ℝ (Lp ℝ 2 (gaussianReal 0 1)) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_hermiteL2 orthogonal_hermiteL2_eq_bot

@[simp]
lemma coe_hermiteHilbertBasis : (hermiteHilbertBasis : ℕ → Lp ℝ 2 (gaussianReal 0 1)) = hermiteL2 :=
  HilbertBasis.coe_mkOfOrthogonalEqBot orthonormal_hermiteL2 orthogonal_hermiteL2_eq_bot

/-- Explicit formula for the `n`-th Hermite coordinate of `h ∈ L²(N(0, 1))`. -/
lemma hermiteHilbertBasis_repr_apply {h : ℝ → ℝ} (hh : MemLp h 2 (gaussianReal 0 1)) (n : ℕ) :
    hermiteHilbertBasis.repr (hh.toLp h) n =
      (√(n ! : ℝ))⁻¹ * ∫ x, h x * hermiteReal n x ∂(gaussianReal 0 1) := by
  rw [HilbertBasis.repr_apply_apply, coe_hermiteHilbertBasis, L2.inner_def]
  have hae : (fun x : ℝ ↦ inner ℝ ((hermiteL2 n : ℝ → ℝ) x) ((hh.toLp h : ℝ → ℝ) x)) =ᵐ[
      gaussianReal 0 1]
      fun x : ℝ ↦ (√(n ! : ℝ))⁻¹ * (h x * hermiteReal n x) := by
    filter_upwards [hermiteL2_coeFn_ae n, hh.coeFn_toLp] with x hxn hhx
    rw [hxn, hhx, RCLike.inner_apply, conj_trivial]
    ring
  rw [integral_congr_ae hae, integral_const_mul]

/-- **Parseval's Identity for the Hermite Basis of `L²(N(0, 1))`:**
for every `h ∈ L²(N(0, 1))`,
`HasSum (fun n ↦ (∫ x, h x * He_n(x) dN(0, 1))² / n!) (∫ x, h(x)² dN(0, 1))`. -/
theorem hasSum_sq_hermiteCoeff {h : ℝ → ℝ} (hh : MemLp h 2 (gaussianReal 0 1)) :
    HasSum (fun n : ℕ ↦ (∫ x, h x * hermiteReal n x ∂(gaussianReal 0 1)) ^ 2 / (n ! : ℝ))
      (∫ x, h x ^ 2 ∂(gaussianReal 0 1)) := by
  have hparseval := hermiteHilbertBasis.hasSum_inner_mul_inner (hh.toLp h) (hh.toLp h)
  have hinner_self : inner ℝ (hh.toLp h) (hh.toLp h) = ∫ x, h x ^ 2 ∂(gaussianReal 0 1) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hh.coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, sq]
  rw [hinner_self] at hparseval
  refine hparseval.congr_fun fun n ↦ ?_
  have hcoord : inner ℝ (hermiteHilbertBasis n) (hh.toLp h) =
      (√(n ! : ℝ))⁻¹ * ∫ x, h x * hermiteReal n x ∂(gaussianReal 0 1) := by
    simpa [HilbertBasis.repr_apply_apply] using hermiteHilbertBasis_repr_apply hh n
  have hcoord' : inner ℝ (hh.toLp h) (hermiteHilbertBasis n) =
      (√(n ! : ℝ))⁻¹ * ∫ x, h x * hermiteReal n x ∂(gaussianReal 0 1) := by
    rw [real_inner_comm]
    exact hcoord
  rw [hcoord, hcoord']
  have hpos : (0 : ℝ) ≤ (n ! : ℝ) := Nat.cast_nonneg _
  rw [← sq, mul_pow, inv_pow, Real.sq_sqrt hpos, div_eq_inv_mul]

/-- `tsum` form of Parseval's identity for the Hermite basis of `L²(N(0, 1))`. -/
theorem integral_sq_eq_tsum_hermite {h : ℝ → ℝ} (hh : MemLp h 2 (gaussianReal 0 1)) :
    ∫ x, h x ^ 2 ∂(gaussianReal 0 1) =
      ∑' n : ℕ, (∫ x, h x * hermiteReal n x ∂(gaussianReal 0 1)) ^ 2 / (n ! : ℝ) :=
  (hasSum_sq_hermiteCoeff hh).tsum_eq.symm

/-! ### Section 3: Mehler Action & Linearized Score Spectral Diagonalization -/

/-- Auxiliary variance `s² + 1` as an element of `ℝ≥0` (variance of `s Z + V`). -/
noncomputable def varOneAdd (s : ℝ) : ℝ≥0 :=
  ⟨s ^ 2 + 1, by positivity⟩

@[simp]
lemma coe_varOneAdd (s : ℝ) : (varOneAdd s : ℝ) = s ^ 2 + 1 := rfl

lemma varOneAdd_ne_zero (s : ℝ) : varOneAdd s ≠ 0 := by
  intro h
  have h0 : s ^ 2 + 1 = 0 := congr_arg NNReal.toReal h
  have hpos : 0 < s ^ 2 + 1 := by positivity
  linarith

lemma gaussianPDFReal_varOneAdd_eq (s y : ℝ) :
    gaussianPDFReal 0 (varOneAdd s) y =
      (√(s ^ 2 + 1))⁻¹ * gaussianPDFReal 0 1 (y / √(s ^ 2 + 1)) := by
  have hs : 0 < s ^ 2 + 1 := by positivity
  rw [gaussianPDFReal_def, gaussianPDFReal_zero_one_eq]
  simp only [coe_varOneAdd, sub_zero, div_pow, Real.sq_sqrt hs.le]
  have hsqrt : √(2 * π * (s ^ 2 + 1)) = √(2 * π) * √(s ^ 2 + 1) :=
    Real.sqrt_mul (by positivity) (s ^ 2 + 1)
  rw [hsqrt, mul_inv]
  have hexp : -(y ^ 2 / (s ^ 2 + 1)) / 2 = -y ^ 2 / (2 * (s ^ 2 + 1)) := by
    field_simp [hs.ne']
  rw [hexp]
  ring

lemma hasDerivAt_gaussianPDFReal_varOneAdd (s y : ℝ) :
    HasDerivAt (gaussianPDFReal 0 (varOneAdd s))
      (-(y / (s ^ 2 + 1)) * gaussianPDFReal 0 (varOneAdd s) y) y := by
  have hs : 0 < s ^ 2 + 1 := by positivity
  have hr : 0 < √(s ^ 2 + 1) := Real.sqrt_pos.mpr hs
  have heq : gaussianPDFReal 0 (varOneAdd s) =
      fun t : ℝ ↦ (√(s ^ 2 + 1))⁻¹ * gaussianPDFReal 0 1 (t / √(s ^ 2 + 1)) :=
    funext (gaussianPDFReal_varOneAdd_eq s)
  rw [heq]
  have h1 : HasDerivAt (fun t : ℝ ↦ t / √(s ^ 2 + 1)) ((√(s ^ 2 + 1))⁻¹) y := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id y).div_const (√(s ^ 2 + 1))
  have h2 : HasDerivAt (fun t : ℝ ↦ gaussianPDFReal 0 1 (t / √(s ^ 2 + 1)))
      (-(y / √(s ^ 2 + 1)) * gaussianPDFReal 0 1 (y / √(s ^ 2 + 1)) * (√(s ^ 2 + 1))⁻¹) y := by
    simpa only [Function.comp_def] using
      (hasDerivAt_gaussianPDFReal_zero_one (y / √(s ^ 2 + 1))).comp y h1
  convert h2.const_mul (√(s ^ 2 + 1))⁻¹ using 1
  dsimp only
  have hsq : √(s ^ 2 + 1) ^ 2 = s ^ 2 + 1 := Real.sq_sqrt hs.le
  field_simp [hr.ne', hs.ne']
  rw [hsq]

/-- Derivative identity for scaled Hermite functions:
`d/dy [He_n(y / √(s²+1)) φ_{√(s²+1)}(y)] = -(√(s²+1))⁻¹ He_{n+1}(y / √(s²+1)) φ_{√(s²+1)}(y)`. -/
lemma hasDerivAt_hermiteReal_mul_gaussianPDFReal_varOneAdd (s : ℝ) (n : ℕ) (y : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ hermiteReal n (t / √(s ^ 2 + 1)) * gaussianPDFReal 0 (varOneAdd s) t)
      (-(√(s ^ 2 + 1))⁻¹ * hermiteReal (n + 1) (y / √(s ^ 2 + 1)) *
        gaussianPDFReal 0 (varOneAdd s) y) y := by
  have hs : 0 < s ^ 2 + 1 := by positivity
  have hr : 0 < √(s ^ 2 + 1) := Real.sqrt_pos.mpr hs
  have hsq : √(s ^ 2 + 1) ^ 2 = s ^ 2 + 1 := Real.sq_sqrt hs.le
  cases n with
  | zero =>
    simp only [hermiteReal_zero, one_mul, zero_add, hermiteReal_one]
    convert hasDerivAt_gaussianPDFReal_varOneAdd s y using 1
    field_simp [hr.ne', hs.ne']
    rw [hsq]
  | succ n =>
    have hdiv : HasDerivAt (fun t : ℝ ↦ t / √(s ^ 2 + 1)) ((√(s ^ 2 + 1))⁻¹) y := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id y).div_const (√(s ^ 2 + 1))
    have hH : HasDerivAt (fun t : ℝ ↦ hermiteReal (n + 1) (t / √(s ^ 2 + 1)))
        (((n + 1 : ℕ) : ℝ) * hermiteReal n (y / √(s ^ 2 + 1)) * (√(s ^ 2 + 1))⁻¹) y := by
      simpa only [Function.comp_def] using
        (hasDerivAt_hermiteReal_succ n (y / √(s ^ 2 + 1))).comp y hdiv
    convert hH.fun_mul (hasDerivAt_gaussianPDFReal_varOneAdd s y) using 1
    rw [hermiteReal_succ_succ n (y / √(s ^ 2 + 1))]
    field_simp [hr.ne', hs.ne']
    linear_combination
      (y * hermiteReal (n + 1) (y / √(s ^ 2 + 1)) * gaussianPDFReal 0 (varOneAdd s) y) * hsq

/-- Differentiation under the integral sign for `y ↦ ∫ z, h(z) φ(y - s z) dN(0, 1)(z)`. -/
lemma hasDerivAt_integral_mul_gaussianPDFReal_scaled (s : ℝ) {h : ℝ → ℝ}
    (hh : Integrable h (gaussianReal 0 1)) (y : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ ∫ z, h z * gaussianPDFReal 0 1 (t - s * z) ∂(gaussianReal 0 1))
      (∫ z, h z * (-(y - s * z) * gaussianPDFReal 0 1 (y - s * z)) ∂(gaussianReal 0 1)) y := by
  let F : ℝ → ℝ → ℝ := fun t z ↦ h z * gaussianPDFReal 0 1 (t - s * z)
  let F' : ℝ → ℝ → ℝ := fun t z ↦ h z * (-(t - s * z) * gaussianPDFReal 0 1 (t - s * z))
  let bound : ℝ → ℝ := fun z ↦ (√(2 * π))⁻¹ * |h z|
  have hF_meas : ∀ᶠ t in 𝓝 y, AEStronglyMeasurable (F t) (gaussianReal 0 1) :=
    Eventually.of_forall fun t ↦ hh.aestronglyMeasurable.mul (by fun_prop)
  have hF_int : Integrable (F y) (gaussianReal 0 1) := by
    refine (hh.norm.const_mul (√(2 * π))⁻¹).mono' (hh.aestronglyMeasurable.mul (by fun_prop))
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 _), mul_comm]
    exact mul_le_mul_of_nonneg_right (gaussianPDFReal_zero_one_le _) (abs_nonneg _)
  have hF'_meas : AEStronglyMeasurable (F' y) (gaussianReal 0 1) :=
    hh.aestronglyMeasurable.mul (by fun_prop)
  have hbound_int : Integrable bound (gaussianReal 0 1) :=
    hh.norm.const_mul (√(2 * π))⁻¹
  have hbound : ∀ᵐ z ∂(gaussianReal 0 1), ∀ t ∈ Metric.ball y 1, ‖F' t z‖ ≤ bound z :=
    ae_of_all _ fun z t _ ↦ by
      dsimp only [F', bound]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, mul_comm,
        ← abs_mul (t - s * z) (gaussianPDFReal 0 1 (t - s * z))]
      exact mul_le_mul_of_nonneg_right (abs_mul_gaussianPDFReal_zero_one_le _) (abs_nonneg _)
  have hdiff : ∀ᵐ z ∂(gaussianReal 0 1), ∀ t ∈ Metric.ball y 1,
      HasDerivAt (fun u ↦ F u z) (F' t z) t :=
    ae_of_all _ fun z t _ ↦ by
      have hsub : HasDerivAt (fun u : ℝ ↦ u - s * z) 1 t := (hasDerivAt_id t).sub_const (s * z)
      have hphi : HasDerivAt (fun u : ℝ ↦ gaussianPDFReal 0 1 (u - s * z))
          (-(t - s * z) * gaussianPDFReal 0 1 (t - s * z) * 1) t := by
        simpa only [Function.comp_def] using
          (hasDerivAt_gaussianPDFReal_zero_one (t - s * z)).comp t hsub
      simpa only [F, F', mul_one] using hphi.const_mul (h z)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds y zero_lt_one)
    hF_meas hF_int hF'_meas hbound hbound_int hdiff).2

/-- Second derivative under the integral sign for `y ↦ ∫ z, h(z) φ(y - s z) dN(0, 1)(z)`. -/
lemma hasDerivAt_deriv_integral_mul_gaussianPDFReal_scaled (s : ℝ) {h : ℝ → ℝ}
    (hh : Integrable h (gaussianReal 0 1)) (y : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ ∫ z, h z * (-(t - s * z) * gaussianPDFReal 0 1 (t - s * z))
        ∂(gaussianReal 0 1))
      (∫ z, h z * (((y - s * z) ^ 2 - 1) * gaussianPDFReal 0 1 (y - s * z))
        ∂(gaussianReal 0 1)) y := by
  let F : ℝ → ℝ → ℝ := fun t z ↦ h z * (-(t - s * z) * gaussianPDFReal 0 1 (t - s * z))
  let F' : ℝ → ℝ → ℝ := fun t z ↦ h z * (((t - s * z) ^ 2 - 1) * gaussianPDFReal 0 1 (t - s * z))
  let bound : ℝ → ℝ := fun z ↦ (3 * (√(2 * π))⁻¹) * |h z|
  have hF_meas : ∀ᶠ t in 𝓝 y, AEStronglyMeasurable (F t) (gaussianReal 0 1) :=
    Eventually.of_forall fun t ↦ hh.aestronglyMeasurable.mul (by fun_prop)
  have hF_int : Integrable (F y) (gaussianReal 0 1) := by
    refine (hh.norm.const_mul (√(2 * π))⁻¹).mono' (hh.aestronglyMeasurable.mul (by fun_prop))
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, mul_comm,
      ← abs_mul (y - s * z) (gaussianPDFReal 0 1 (y - s * z))]
    exact mul_le_mul_of_nonneg_right (abs_mul_gaussianPDFReal_zero_one_le _) (abs_nonneg _)
  have hF'_meas : AEStronglyMeasurable (F' y) (gaussianReal 0 1) :=
    hh.aestronglyMeasurable.mul (by fun_prop)
  have hbound_int : Integrable bound (gaussianReal 0 1) :=
    hh.norm.const_mul (3 * (√(2 * π))⁻¹)
  have hbound : ∀ᵐ z ∂(gaussianReal 0 1), ∀ t ∈ Metric.ball y 1, ‖F' t z‖ ≤ bound z :=
    ae_of_all _ fun z t _ ↦ by
      dsimp only [F', bound]
      rw [Real.norm_eq_abs, abs_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have hsplit : ((t - s * z) ^ 2 - 1) * gaussianPDFReal 0 1 (t - s * z) =
          (t - s * z) ^ 2 * gaussianPDFReal 0 1 (t - s * z) -
            gaussianPDFReal 0 1 (t - s * z) := by ring
      rw [hsplit]
      have h1 := sq_mul_gaussianPDFReal_zero_one_le (t - s * z)
      have h2 := gaussianPDFReal_zero_one_le (t - s * z)
      have hp := gaussianPDFReal_nonneg 0 1 (t - s * z)
      calc
        |(t - s * z) ^ 2 * gaussianPDFReal 0 1 (t - s * z) - gaussianPDFReal 0 1 (t - s * z)|
          ≤ |(t - s * z) ^ 2 * gaussianPDFReal 0 1 (t - s * z)| +
              |gaussianPDFReal 0 1 (t - s * z)| := abs_sub _ _
        _ = (t - s * z) ^ 2 * gaussianPDFReal 0 1 (t - s * z) +
              gaussianPDFReal 0 1 (t - s * z) := by
            rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) hp), abs_of_nonneg hp]
        _ ≤ 2 * (√(2 * π))⁻¹ + (√(2 * π))⁻¹ := add_le_add h1 h2
        _ = 3 * (√(2 * π))⁻¹ := by ring
  have hdiff : ∀ᵐ z ∂(gaussianReal 0 1), ∀ t ∈ Metric.ball y 1,
      HasDerivAt (fun u ↦ F u z) (F' t z) t :=
    ae_of_all _ fun z t _ ↦ by
      have hsub : HasDerivAt (fun u : ℝ ↦ u - s * z) 1 t := (hasDerivAt_id t).sub_const (s * z)
      have hneg : HasDerivAt (fun u : ℝ ↦ -(u - s * z)) (-1) t := hsub.fun_neg
      have hphi : HasDerivAt (fun u : ℝ ↦ gaussianPDFReal 0 1 (u - s * z))
          (-(t - s * z) * gaussianPDFReal 0 1 (t - s * z) * 1) t := by
        simpa only [Function.comp_def] using
          (hasDerivAt_gaussianPDFReal_zero_one (t - s * z)).comp t hsub
      have hprod := hneg.fun_mul hphi
      convert hprod.const_mul (h z) using 1
      dsimp only [F']
      ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds y zero_lt_one)
    hF_meas hF_int hF'_meas hbound hbound_int hdiff).2

/-- **Exact Ornstein–Uhlenbeck / Mehler Eigenfunction Identity:**
for every `s : ℝ`, `n : ℕ`, and `y : ℝ`,
`∫ z, He_n(z) φ(y - s z) dN(0, 1)(z) = (s / √(s² + 1))ⁿ He_n(y / √(s² + 1)) φ_{√(s² + 1)}(y)`. -/
theorem integral_hermiteReal_mul_gaussianPDFReal (s : ℝ) (n : ℕ) (y : ℝ) :
    ∫ z, hermiteReal n z * gaussianPDFReal 0 1 (y - s * z) ∂(gaussianReal 0 1) =
      (s / √(s ^ 2 + 1)) ^ n * hermiteReal n (y / √(s ^ 2 + 1)) *
        gaussianPDFReal 0 (varOneAdd s) y := by
  induction n generalizing y with
  | zero =>
    simp only [hermiteReal_zero, one_mul, pow_zero]
    let vs : ℝ≥0 := NNReal.mk (s ^ 2) (sq_nonneg s)
    have hmap : (gaussianReal 0 1).map (fun z : ℝ ↦ s * z) = gaussianReal 0 vs := by
      rw [gaussianReal_map_const_mul s, mul_zero]
      congr 1; ext; simp [vs]
    have hdens := gaussianNoiseDensity_gaussianReal 0 vs y
    unfold gaussianNoiseDensity at hdens
    rw [← hmap, integral_map (by fun_prop) (by fun_prop)] at hdens
    have hv_eq : vs + 1 = varOneAdd s := by
      ext; simp [vs, coe_varOneAdd]
    rw [hv_eq] at hdens
    exact hdens
  | succ n ih =>
    -- Apply Stein's lemma to `z ↦ He_n(z) * φ(y - s * z)`
    let Q : Polynomial ℝ := (Polynomial.hermite n).map (Int.castRingHom ℝ)
    have hQ : ∀ z : ℝ, Q.eval z = hermiteReal n z := fun z ↦ by
      simp [Q, hermiteReal, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    have hQd : ∀ z : ℝ, (Polynomial.derivative Q).eval z =
        Polynomial.aeval z (Polynomial.derivative (Polynomial.hermite n)) := fun z ↦ by
      simp [Q, Polynomial.derivative_map, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    have hderiv_z : ∀ z : ℝ,
        HasDerivAt (fun u : ℝ ↦ hermiteReal n u * gaussianPDFReal 0 1 (y - s * u))
          (Polynomial.aeval z (Polynomial.derivative (Polynomial.hermite n)) *
              gaussianPDFReal 0 1 (y - s * z) +
            hermiteReal n z * (s * (y - s * z) * gaussianPDFReal 0 1 (y - s * z))) z := by
      intro z
      have h1 : HasDerivAt (hermiteReal n)
          (Polynomial.aeval z (Polynomial.derivative (Polynomial.hermite n))) z := by
        simpa only [hQ, hQd] using Q.hasDerivAt z
      have hlin : HasDerivAt (fun u : ℝ ↦ y - s * u) (-s) z := by
        simpa using (hasDerivAt_const z y).fun_sub ((hasDerivAt_id z).const_mul s)
      have h2 : HasDerivAt (fun u : ℝ ↦ gaussianPDFReal 0 1 (y - s * u))
          (s * (y - s * z) * gaussianPDFReal 0 1 (y - s * z)) z := by
        have hcomp : HasDerivAt (fun u : ℝ ↦ gaussianPDFReal 0 1 (y - s * u))
            (-(y - s * z) * gaussianPDFReal 0 1 (y - s * z) * (-s)) z := by
          simpa only [Function.comp_def] using
            (hasDerivAt_gaussianPDFReal_zero_one (y - s * z)).comp z hlin
        convert hcomp using 1
        ring
      exact h1.fun_mul h2
    have hpoly_phi : HasPolyGrowth (fun z : ℝ ↦ gaussianPDFReal 0 1 (y - s * z)) :=
      HasPolyGrowth.of_bounded (B := (√(2 * π))⁻¹) fun z ↦ by
        rw [abs_of_nonneg (gaussianPDFReal_nonneg 0 1 _)]
        exact gaussianPDFReal_zero_one_le _
    have hpoly_dphi :
        HasPolyGrowth (fun z : ℝ ↦ s * (y - s * z) * gaussianPDFReal 0 1 (y - s * z)) :=
      HasPolyGrowth.of_bounded (B := |s| * (√(2 * π))⁻¹) fun z ↦ by
        rw [mul_assoc, abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_mul_gaussianPDFReal_zero_one_le _) (abs_nonneg s)
    have hpoly_Hd : HasPolyGrowth
        (fun z : ℝ ↦ Polynomial.aeval z (Polynomial.derivative (Polynomial.hermite n))) := by
      have h := HasPolyGrowth.polynomial (Polynomial.derivative Q)
      simpa only [hQd] using h
    have h1_int : Integrable
        (fun z : ℝ ↦ Polynomial.aeval z (Polynomial.derivative (Polynomial.hermite n)) *
          gaussianPDFReal 0 1 (y - s * z)) (gaussianReal 0 1) :=
      (hpoly_Hd.mul hpoly_phi).integrable (by fun_prop) 0 1
    have h2_int : Integrable
        (fun z : ℝ ↦ hermiteReal n z * (s * (y - s * z) * gaussianPDFReal 0 1 (y - s * z)))
        (gaussianReal 0 1) :=
      ((HasPolyGrowth.hermiteReal n).mul hpoly_dphi).integrable (by fun_prop) 0 1
    have h3_int : Integrable
        (fun z : ℝ ↦ z * (hermiteReal n z * gaussianPDFReal 0 1 (y - s * z)))
        (gaussianReal 0 1) :=
      (HasPolyGrowth.id.mul ((HasPolyGrowth.hermiteReal n).mul hpoly_phi)).integrable
        (by fun_prop) 0 1
    have hstein := integral_mul_gaussianReal_eq_integral_deriv hderiv_z
      ((HasPolyGrowth.hermiteReal n).mul hpoly_phi) (h1_int.add h2_int) h3_int
    have hrew : (fun z : ℝ ↦ hermiteReal (n + 1) z * gaussianPDFReal 0 1 (y - s * z)) =
        fun z : ℝ ↦ z * (hermiteReal n z * gaussianPDFReal 0 1 (y - s * z)) -
          Polynomial.aeval z (Polynomial.derivative (Polynomial.hermite n)) *
            gaussianPDFReal 0 1 (y - s * z) := by
      ext z; rw [hermiteReal_succ]; ring
    have hstep : ∫ z, hermiteReal (n + 1) z * gaussianPDFReal 0 1 (y - s * z)
          ∂(gaussianReal 0 1) =
        (-s) * ∫ z, hermiteReal n z * (-(y - s * z) * gaussianPDFReal 0 1 (y - s * z))
          ∂(gaussianReal 0 1) := by
      rw [hrew, integral_sub h3_int h1_int, hstein, integral_add h1_int h2_int,
        add_sub_cancel_left, ← integral_const_mul]
      congr 1; ext z; ring
    -- Evaluate the right-hand integral by differentiating the induction hypothesis in `y`
    have hder1 := hasDerivAt_integral_mul_gaussianPDFReal_scaled s
      ((HasPolyGrowth.hermiteReal n).integrable (measurable_hermiteReal n) 0 1) y
    have hfun_eq : (fun t : ℝ ↦
          ∫ z, hermiteReal n z * gaussianPDFReal 0 1 (t - s * z) ∂(gaussianReal 0 1)) =
        fun t : ℝ ↦ (s / √(s ^ 2 + 1)) ^ n *
          (hermiteReal n (t / √(s ^ 2 + 1)) * gaussianPDFReal 0 (varOneAdd s) t) := by
      ext t; rw [ih t]; ring
    rw [hfun_eq] at hder1
    have hder2 := (hasDerivAt_hermiteReal_mul_gaussianPDFReal_varOneAdd s n y).const_mul
      ((s / √(s ^ 2 + 1)) ^ n)
    have hval := hder1.unique hder2
    rw [hstep, hval]
    rw [pow_succ]
    ring

/-- Linearized score kernel `K(s, y, z) = (1 - (y - s z)² + y/(s² + 1) · (y - s z)) φ(y - s z)`
arising from differentiating `R_ε(y) = p_ε'(y) + y/(s² + 1) p_ε(y)` at `ε = 0`. -/
noncomputable def linScoreKernel (s y z : ℝ) : ℝ :=
  (1 - (y - s * z) ^ 2 + (y / (s ^ 2 + 1)) * (y - s * z)) * gaussianPDFReal 0 1 (y - s * z)

/-- Linearized score residual `Ṙ_{s, h}(y) = ∫ h(z) K(s, y, z) dN(0, 1)(z)`. -/
noncomputable def linScoreResidual (s : ℝ) (h : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ z, h z * linScoreKernel s y z ∂(gaussianReal 0 1)

/-- For every `h ∈ L¹(N(0, 1))`, `linScoreResidual s h y = -(q_h''(y) + y/(s² + 1) · q_h'(y))`. -/
lemma linScoreResidual_eq_neg_deriv2_sub (s : ℝ) {h : ℝ → ℝ}
    (hh : Integrable h (gaussianReal 0 1)) (y : ℝ) :
    linScoreResidual s h y =
      -(deriv (deriv fun t : ℝ ↦
          ∫ z, h z * gaussianPDFReal 0 1 (t - s * z) ∂(gaussianReal 0 1)) y +
        (y / (s ^ 2 + 1)) *
          deriv (fun t : ℝ ↦
            ∫ z, h z * gaussianPDFReal 0 1 (t - s * z) ∂(gaussianReal 0 1)) y) := by
  have hd1 : deriv (fun t : ℝ ↦
        ∫ z, h z * gaussianPDFReal 0 1 (t - s * z) ∂(gaussianReal 0 1)) =
      fun t : ℝ ↦ ∫ z, h z * (-(t - s * z) * gaussianPDFReal 0 1 (t - s * z))
        ∂(gaussianReal 0 1) :=
    funext fun t ↦ (hasDerivAt_integral_mul_gaussianPDFReal_scaled s hh t).deriv
  have hd2 : deriv (deriv fun t : ℝ ↦
        ∫ z, h z * gaussianPDFReal 0 1 (t - s * z) ∂(gaussianReal 0 1)) y =
      ∫ z, h z * (((y - s * z) ^ 2 - 1) * gaussianPDFReal 0 1 (y - s * z))
        ∂(gaussianReal 0 1) := by
    rw [hd1]
    exact (hasDerivAt_deriv_integral_mul_gaussianPDFReal_scaled s hh y).deriv
  rw [hd2, hd1]
  have hint1 : Integrable
      (fun z : ℝ ↦ h z * (((y - s * z) ^ 2 - 1) * gaussianPDFReal 0 1 (y - s * z)))
      (gaussianReal 0 1) := by
    refine (hh.norm.const_mul (3 * (√(2 * π))⁻¹)).mono'
      (hh.aestronglyMeasurable.mul (by fun_prop)) (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have hsplit : ((y - s * z) ^ 2 - 1) * gaussianPDFReal 0 1 (y - s * z) =
        (y - s * z) ^ 2 * gaussianPDFReal 0 1 (y - s * z) -
          gaussianPDFReal 0 1 (y - s * z) := by ring
    rw [hsplit]
    have h1 := sq_mul_gaussianPDFReal_zero_one_le (y - s * z)
    have h2 := gaussianPDFReal_zero_one_le (y - s * z)
    have hp := gaussianPDFReal_nonneg 0 1 (y - s * z)
    calc
      |(y - s * z) ^ 2 * gaussianPDFReal 0 1 (y - s * z) - gaussianPDFReal 0 1 (y - s * z)|
        ≤ |(y - s * z) ^ 2 * gaussianPDFReal 0 1 (y - s * z)| +
            |gaussianPDFReal 0 1 (y - s * z)| := abs_sub _ _
      _ = (y - s * z) ^ 2 * gaussianPDFReal 0 1 (y - s * z) +
            gaussianPDFReal 0 1 (y - s * z) := by
          rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) hp), abs_of_nonneg hp]
      _ ≤ 2 * (√(2 * π))⁻¹ + (√(2 * π))⁻¹ := add_le_add h1 h2
      _ = 3 * (√(2 * π))⁻¹ := by ring
  have hint2 : Integrable
      (fun z : ℝ ↦ (y / (s ^ 2 + 1)) *
        (h z * (-(y - s * z) * gaussianPDFReal 0 1 (y - s * z)))) (gaussianReal 0 1) := by
    have hbase : Integrable
        (fun z : ℝ ↦ h z * (-(y - s * z) * gaussianPDFReal 0 1 (y - s * z)))
        (gaussianReal 0 1) := by
      refine (hh.norm.const_mul (√(2 * π))⁻¹).mono'
        (hh.aestronglyMeasurable.mul (by fun_prop)) (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, mul_comm,
        ← abs_mul (y - s * z) (gaussianPDFReal 0 1 (y - s * z))]
      exact mul_le_mul_of_nonneg_right (abs_mul_gaussianPDFReal_zero_one_le _) (abs_nonneg _)
    exact hbase.const_mul (y / (s ^ 2 + 1))
  rw [← integral_const_mul, ← integral_add hint1 hint2, ← integral_neg]
  unfold linScoreResidual linScoreKernel
  congr 1; ext z; ring

/-- **Exact Eigenfunction Identity of `linScoreResidual` on Probabilists' Hermite Polynomials:**
`linScoreResidual s (He_n) y = ((n + 1) (s / √(s²+1))ⁿ / (s²+1)) He_n(y / √(s²+1)) φ_{√(s²+1)}(y)`.
-/
theorem linScoreResidual_hermiteReal (s : ℝ) (n : ℕ) (y : ℝ) :
    linScoreResidual s (hermiteReal n) y =
      (((n + 1 : ℕ) : ℝ) * (s / √(s ^ 2 + 1)) ^ n / (s ^ 2 + 1)) *
        hermiteReal n (y / √(s ^ 2 + 1)) * gaussianPDFReal 0 (varOneAdd s) y := by
  have hs : 0 < s ^ 2 + 1 := by positivity
  have hr : 0 < √(s ^ 2 + 1) := Real.sqrt_pos.mpr hs
  have hsq : √(s ^ 2 + 1) * √(s ^ 2 + 1) = s ^ 2 + 1 := Real.mul_self_sqrt hs.le
  rw [linScoreResidual_eq_neg_deriv2_sub s
    ((HasPolyGrowth.hermiteReal n).integrable (measurable_hermiteReal n) 0 1) y]
  have hq : (fun t : ℝ ↦
        ∫ z, hermiteReal n z * gaussianPDFReal 0 1 (t - s * z) ∂(gaussianReal 0 1)) =
      fun t : ℝ ↦ (s / √(s ^ 2 + 1)) ^ n *
        (hermiteReal n (t / √(s ^ 2 + 1)) * gaussianPDFReal 0 (varOneAdd s) t) := by
    ext t; rw [integral_hermiteReal_mul_gaussianPDFReal s n t]; ring
  rw [hq]
  have hd1 : deriv (fun t : ℝ ↦ (s / √(s ^ 2 + 1)) ^ n *
        (hermiteReal n (t / √(s ^ 2 + 1)) * gaussianPDFReal 0 (varOneAdd s) t)) =
      fun t : ℝ ↦ ((s / √(s ^ 2 + 1)) ^ n * -(√(s ^ 2 + 1))⁻¹) *
        (hermiteReal (n + 1) (t / √(s ^ 2 + 1)) * gaussianPDFReal 0 (varOneAdd s) t) := by
    ext t
    have h := (hasDerivAt_hermiteReal_mul_gaussianPDFReal_varOneAdd s n t).const_mul
      ((s / √(s ^ 2 + 1)) ^ n)
    rw [h.deriv]
    ring
  rw [hd1]
  have hd2 : deriv (fun t : ℝ ↦ ((s / √(s ^ 2 + 1)) ^ n * -(√(s ^ 2 + 1))⁻¹) *
        (hermiteReal (n + 1) (t / √(s ^ 2 + 1)) * gaussianPDFReal 0 (varOneAdd s) t)) y =
      ((s / √(s ^ 2 + 1)) ^ n * -(√(s ^ 2 + 1))⁻¹) *
        (-(√(s ^ 2 + 1))⁻¹ * hermiteReal (n + 2) (y / √(s ^ 2 + 1)) *
          gaussianPDFReal 0 (varOneAdd s) y) :=
    ((hasDerivAt_hermiteReal_mul_gaussianPDFReal_varOneAdd s (n + 1) y).const_mul _).deriv
  rw [hd2, hermiteReal_succ_succ n (y / √(s ^ 2 + 1))]
  have hsq2 : √(s ^ 2 + 1) ^ 2 = s ^ 2 + 1 := Real.sq_sqrt hs.le
  field_simp [hr.ne', hs.ne']
  linear_combination
    ((s / √(s ^ 2 + 1)) ^ n * gaussianPDFReal 0 (varOneAdd s) y *
      (y * hermiteReal (n + 1) (y / √(s ^ 2 + 1)) -
        √(s ^ 2 + 1) * ↑(n + 1) * hermiteReal n (y / √(s ^ 2 + 1)))) * hsq2

/-- Scaled linearized score kernel on standard Gaussian coordinates `(w, z) ∈ ℝ × ℝ`:
`K_s(w, z) = linScoreKernel s (√(s² + 1) w) z / φ_{√(s² + 1)}(√(s² + 1) w)`. -/
noncomputable def linScoreOpKernel (s w z : ℝ) : ℝ :=
  linScoreKernel s (√(s ^ 2 + 1) * w) z /
    gaussianPDFReal 0 (varOneAdd s) (√(s ^ 2 + 1) * w)

/-- Linearized score operator acting on functions `h : ℝ → ℝ`:
`(T_s h)(w) = ∫ z, h(z) K_s(w, z) dN(0, 1)(z) = linScoreResidual s h (√(s²+1) w) / φ_s(√(s²+1) w)`.
-/
noncomputable def linScoreOp (s : ℝ) (h : ℝ → ℝ) (w : ℝ) : ℝ :=
  linScoreResidual s h (√(s ^ 2 + 1) * w) /
    gaussianPDFReal 0 (varOneAdd s) (√(s ^ 2 + 1) * w)

lemma linScoreOp_eq_integral_kernel (s : ℝ) (h : ℝ → ℝ) (w : ℝ) :
    linScoreOp s h w = ∫ z, h z * linScoreOpKernel s w z ∂(gaussianReal 0 1) := by
  unfold linScoreOp linScoreResidual linScoreOpKernel
  rw [← integral_div]
  congr 1; ext z; ring

/-- Exact closed form of the scaled kernel `linScoreOpKernel s w z`. -/
lemma linScoreOpKernel_eq (s w z : ℝ) :
    linScoreOpKernel s w z =
      √(s ^ 2 + 1) *
        (1 - (√(s ^ 2 + 1) * w - s * z) ^ 2 +
          (w / √(s ^ 2 + 1)) * (√(s ^ 2 + 1) * w - s * z)) *
        rexp (-(s ^ 2 * w ^ 2 - 2 * s * √(s ^ 2 + 1) * w * z + s ^ 2 * z ^ 2) / 2) := by
  have hs : 0 < s ^ 2 + 1 := by positivity
  have hr : 0 < √(s ^ 2 + 1) := Real.sqrt_pos.mpr hs
  have hsq : √(s ^ 2 + 1) ^ 2 = s ^ 2 + 1 := Real.sq_sqrt hs.le
  unfold linScoreOpKernel linScoreKernel
  rw [gaussianPDFReal_varOneAdd_eq s (√(s ^ 2 + 1) * w),
    mul_div_cancel_left₀ _ hr.ne', gaussianPDFReal_zero_one_eq, gaussianPDFReal_zero_one_eq]
  have hpi : (√(2 * π))⁻¹ ≠ 0 := by positivity
  have hexp_pos : rexp (-w ^ 2 / 2) ≠ 0 := (Real.exp_pos _).ne'
  have hratio : ((√(2 * π))⁻¹ * rexp (-(√(s ^ 2 + 1) * w - s * z) ^ 2 / 2)) /
      ((√(s ^ 2 + 1))⁻¹ * ((√(2 * π))⁻¹ * rexp (-w ^ 2 / 2))) =
      √(s ^ 2 + 1) *
        rexp (-(s ^ 2 * w ^ 2 - 2 * s * √(s ^ 2 + 1) * w * z + s ^ 2 * z ^ 2) / 2) := by
    have hdiv : rexp (-(√(s ^ 2 + 1) * w - s * z) ^ 2 / 2) / rexp (-w ^ 2 / 2) =
        rexp (-(s ^ 2 * w ^ 2 - 2 * s * √(s ^ 2 + 1) * w * z + s ^ 2 * z ^ 2) / 2) := by
      rw [← Real.exp_sub]
      congr 1
      linear_combination -(w ^ 2 / 2) * hsq
    rw [div_eq_mul_inv, mul_inv, inv_inv, mul_inv]
    calc
      (√(2 * π))⁻¹ * rexp (-(√(s ^ 2 + 1) * w - s * z) ^ 2 / 2) *
          (√(s ^ 2 + 1) * ((√(2 * π))⁻¹⁻¹ * (rexp (-w ^ 2 / 2))⁻¹))
        = √(s ^ 2 + 1) * ((√(2 * π))⁻¹ * (√(2 * π))⁻¹⁻¹) *
            (rexp (-(√(s ^ 2 + 1) * w - s * z) ^ 2 / 2) / rexp (-w ^ 2 / 2)) := by
          rw [div_eq_mul_inv]; ring
      _ = √(s ^ 2 + 1) *
            rexp (-(s ^ 2 * w ^ 2 - 2 * s * √(s ^ 2 + 1) * w * z + s ^ 2 * z ^ 2) / 2) := by
          rw [mul_inv_cancel₀ hpi, mul_one, hdiv]
  have hfrac : √(s ^ 2 + 1) * w / (s ^ 2 + 1) = w / √(s ^ 2 + 1) := by
    field_simp [hr.ne', hs.ne']
    rw [hsq]
  rw [mul_div_assoc, hratio, hfrac]
  ring

/-- **Hilbert–Schmidt Square-Integrability of the Linearized Score Kernel:**
for every `s : ℝ`, `linScoreOpKernel s ∈ L²(N(0, 1) ⊗ N(0, 1))`. -/
theorem integrable_sq_linScoreOpKernel (s : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ (linScoreOpKernel s p.1 p.2) ^ 2)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have hs : 0 < s ^ 2 + 1 := by positivity
  have hr : 0 < √(s ^ 2 + 1) := Real.sqrt_pos.mpr hs
  have hsq : √(s ^ 2 + 1) ^ 2 = s ^ 2 + 1 := Real.sq_sqrt hs.le
  set r : ℝ := √(s ^ 2 + 1)
  set α : ℝ := (r - |s|) ^ 2
  have hr_gt : |s| < r := by
    have h1 : |s| ^ 2 < r ^ 2 := by rw [sq_abs, hsq]; linarith
    nlinarith [abs_nonneg s, hr]
  have hα_pos : 0 < α := sq_pos_of_pos (sub_pos.mpr hr_gt)
  -- Dominate directly in `(gaussianReal 0 1).prod (gaussianReal 0 1)` by a separable product
  have h1d_vol : Integrable (fun u : ℝ ↦ (1 + u ^ 4) * rexp (-α * u ^ 2 / 2)) volume := by
    let v : ℝ≥0 := NNReal.mk α⁻¹ (by positivity)
    have hv_ne : v ≠ 0 := by
      intro h; have : α⁻¹ = 0 := congr_arg NNReal.toReal h; exact (inv_pos.mpr hα_pos).ne' this
    have hint_g : Integrable (fun u : ℝ ↦ 1 + u ^ 4) (gaussianReal 0 v) :=
      ((HasPolyGrowth.const 1).add (HasPolyGrowth.pow 4)).integrable (by fun_prop) 0 v
    rw [gaussianReal_of_var_ne_zero 0 hv_ne,
      integrable_withDensity_iff (measurable_gaussianPDF 0 v)
        (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at hint_g
    have hconst : 0 < √(2 * π * α⁻¹) := by positivity
    refine (hint_g.const_mul (√(2 * π * α⁻¹))).congr (ae_of_all _ fun u ↦ ?_)
    dsimp only
    rw [toReal_gaussianPDF, gaussianPDFReal_def]
    dsimp only
    have hv_coe : (v : ℝ) = α⁻¹ := rfl
    rw [hv_coe, sub_zero]
    have hrew : -u ^ 2 / (2 * α⁻¹) = -α * u ^ 2 / 2 := by field_simp [hα_pos.ne']
    rw [hrew]
    field_simp [hconst.ne']
  have h1d_gauss : Integrable (fun u : ℝ ↦ (1 + u ^ 4) * rexp ((1 - α) * u ^ 2 / 2))
      (gaussianReal 0 1) := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integrable_withDensity_iff (measurable_gaussianPDF 0 1)
        (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
    refine (h1d_vol.const_mul (√(2 * π))⁻¹).congr (ae_of_all _ fun u ↦ ?_)
    simp only [toReal_gaussianPDF, gaussianPDFReal_zero_one_eq]
    have hexp : (1 - α) * u ^ 2 / 2 + -u ^ 2 / 2 = -α * u ^ 2 / 2 := by ring
    calc
      (√(2 * π))⁻¹ * ((1 + u ^ 4) * rexp (-α * u ^ 2 / 2))
        = (1 + u ^ 4) * (rexp ((1 - α) * u ^ 2 / 2) * rexp (-u ^ 2 / 2)) * (√(2 * π))⁻¹ := by
          rw [← Real.exp_add, hexp]; ring
      _ = (1 + u ^ 4) * rexp ((1 - α) * u ^ 2 / 2) * ((√(2 * π))⁻¹ * rexp (-u ^ 2 / 2)) := by ring
  have h2d : Integrable
      (fun p : ℝ × ℝ ↦ ((1 + p.1 ^ 4) * rexp ((1 - α) * p.1 ^ 2 / 2)) *
        ((1 + p.2 ^ 4) * rexp ((1 - α) * p.2 ^ 2 / 2)))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    h1d_gauss.mul_prod h1d_gauss
  set C : ℝ := r ^ 2 * (1 + 2 * r ^ 2 + 2 * s ^ 2 + r ^ 2 + |s| / r) ^ 2
  have hC_nn : 0 ≤ C := by positivity
  refine (h2d.const_mul (4 * C)).mono' ?_ (ae_of_all _ fun p ↦ ?_)
  · have hm1 : Measurable fun p : ℝ × ℝ ↦ (linScoreOpKernel s p.1 p.2) ^ 2 := by
      unfold linScoreOpKernel linScoreKernel; fun_prop
    exact hm1.aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), linScoreOpKernel_eq]
    set w := p.1
    set z := p.2
    -- Polynomial factor bound: `|1 - (rw - sz)² + (w/r)(rw - sz)| ≤ M * (1 + w² + z²)`
    set M : ℝ := 1 + 2 * r ^ 2 + 2 * s ^ 2 + r ^ 2 + |s| / r
    have hpoly_le : |1 - (r * w - s * z) ^ 2 + (w / r) * (r * w - s * z)| ≤
        M * (1 + w ^ 2 + z ^ 2) := by
      have h1 : (r * w - s * z) ^ 2 ≤ 2 * r ^ 2 * w ^ 2 + 2 * s ^ 2 * z ^ 2 := by
        nlinarith [sq_nonneg (r * w + s * z)]
      have h2 : |(w / r) * (r * w - s * z)| ≤ w ^ 2 + (|s| / r) * (w ^ 2 + z ^ 2) := by
        have hrw : (w / r) * (r * w - s * z) = w ^ 2 - (s / r) * (w * z) := by
          field_simp [hr.ne']
        rw [hrw]
        have habs_wz : |w * z| ≤ w ^ 2 + z ^ 2 := by
          rw [abs_mul]; nlinarith [sq_nonneg (|w| - |z|), sq_abs w, sq_abs z]
        calc
          |w ^ 2 - (s / r) * (w * z)| ≤ |w ^ 2| + |(s / r) * (w * z)| := abs_sub _ _
          _ = w ^ 2 + (|s| / r) * |w * z| := by
              rw [abs_of_nonneg (sq_nonneg w), abs_mul, abs_div, abs_of_pos hr]
          _ ≤ w ^ 2 + (|s| / r) * (w ^ 2 + z ^ 2) := by gcongr
      have hr2_ge : 1 ≤ r ^ 2 := by rw [hsq]; linarith [sq_nonneg s]
      calc
        |1 - (r * w - s * z) ^ 2 + (w / r) * (r * w - s * z)|
          ≤ |1 - (r * w - s * z) ^ 2| + |(w / r) * (r * w - s * z)| := abs_add_le _ _
        _ ≤ (1 + (r * w - s * z) ^ 2) + |(w / r) * (r * w - s * z)| := by
            gcongr
            exact (abs_sub _ _).trans (by rw [abs_one, abs_of_nonneg (sq_nonneg _)])
        _ ≤ (1 + (2 * r ^ 2 * w ^ 2 + 2 * s ^ 2 * z ^ 2)) +
              (w ^ 2 + (|s| / r) * (w ^ 2 + z ^ 2)) := by linarith
        _ ≤ M * (1 + w ^ 2 + z ^ 2) := by
            dsimp only [M]
            nlinarith [sq_nonneg w, sq_nonneg z, sq_nonneg r, sq_nonneg s,
              div_nonneg (abs_nonneg s) hr.le]
    have hpoly_sq : (1 - (r * w - s * z) ^ 2 + (w / r) * (r * w - s * z)) ^ 2 ≤
        M ^ 2 * (4 * ((1 + w ^ 4) * (1 + z ^ 4))) := by
      have hsq1 : (1 - (r * w - s * z) ^ 2 + (w / r) * (r * w - s * z)) ^ 2 ≤
          (M * (1 + w ^ 2 + z ^ 2)) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hpoly_le 2
      have hsq2 : (1 + w ^ 2 + z ^ 2) ^ 2 ≤ 4 * ((1 + w ^ 4) * (1 + z ^ 4)) := by
        nlinarith [sq_nonneg (w ^ 2 - 1), sq_nonneg (z ^ 2 - 1), sq_nonneg (w ^ 2 - z ^ 2),
          sq_nonneg (w ^ 2 * z ^ 2)]
      have hM0 : 0 ≤ M ^ 2 := sq_nonneg M
      calc
        (1 - (r * w - s * z) ^ 2 + (w / r) * (r * w - s * z)) ^ 2
          ≤ M ^ 2 * (1 + w ^ 2 + z ^ 2) ^ 2 := by simpa [mul_pow] using hsq1
        _ ≤ M ^ 2 * (4 * ((1 + w ^ 4) * (1 + z ^ 4))) := mul_le_mul_of_nonneg_left hsq2 hM0
    -- Exponential quadratic form bound
    have hexp_le :
        (rexp (-(s ^ 2 * w ^ 2 - 2 * s * r * w * z + s ^ 2 * z ^ 2) / 2)) ^ 2 ≤
        rexp ((1 - α) * w ^ 2 / 2) * rexp ((1 - α) * z ^ 2 / 2) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have habs_wz : 2 * |s| * r * (w * z) ≤ |s| * r * (w ^ 2 + z ^ 2) := by
        nlinarith [sq_nonneg (w - z), mul_nonneg (abs_nonneg s) hr.le]
      have habs_wz2 : -(2 * |s| * r * (w * z)) ≤ |s| * r * (w ^ 2 + z ^ 2) := by
        nlinarith [sq_nonneg (w + z), mul_nonneg (abs_nonneg s) hr.le]
      have hquad : 2 * s * r * w * z ≤ |s| * r * (w ^ 2 + z ^ 2) := by
        rcases le_or_gt 0 s with hs0 | hs0
        · rw [abs_of_nonneg hs0] at habs_wz ⊢; linarith
        · rw [abs_of_neg hs0] at habs_wz2 ⊢; linarith
      have hα_eq : α = 2 * s ^ 2 + 1 - 2 * |s| * r := by
        dsimp only [α]
        linear_combination hsq + sq_abs s
      have hmain : α * (w ^ 2 + z ^ 2) ≤
          (2 * s ^ 2 + 1) * (w ^ 2 + z ^ 2) - 4 * s * r * w * z := by
        rw [hα_eq]; linarith
      push_cast
      linarith
    have hsplit_lhs :
        (r * (1 - (r * w - s * z) ^ 2 + (w / r) * (r * w - s * z)) *
            rexp (-(s ^ 2 * w ^ 2 - 2 * s * r * w * z + s ^ 2 * z ^ 2) / 2)) ^ 2 =
        r ^ 2 * (1 - (r * w - s * z) ^ 2 + (w / r) * (r * w - s * z)) ^ 2 *
          (rexp (-(s ^ 2 * w ^ 2 - 2 * s * r * w * z + s ^ 2 * z ^ 2) / 2)) ^ 2 := by ring
    rw [hsplit_lhs]
    have hsplit_rhs :
        4 * C * ((1 + w ^ 4) * rexp ((1 - α) * w ^ 2 / 2) *
          ((1 + z ^ 4) * rexp ((1 - α) * z ^ 2 / 2))) =
        r ^ 2 * (M ^ 2 * (4 * ((1 + w ^ 4) * (1 + z ^ 4)))) *
          (rexp ((1 - α) * w ^ 2 / 2) * rexp ((1 - α) * z ^ 2 / 2)) := by
      dsimp only [C, M]; ring
    rw [hsplit_rhs]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hpoly_sq (sq_nonneg r)) hexp_le
      (sq_nonneg _) (by positivity)

/-- Hilbert–Schmidt `L²` bound on `linScoreOp s`:
for every `h ∈ L²(N(0, 1))`, `linScoreOp s h ∈ L²(N(0, 1))` and
`∫ w, (linScoreOp s h w)² dN(0, 1) ≤ C_HS(s) * ∫ z, h(z)² dN(0, 1)`. -/
theorem memLp_linScoreOp_and_norm_le (s : ℝ) {h : ℝ → ℝ} (hh : MemLp h 2 (gaussianReal 0 1)) :
    MemLp (linScoreOp s h) 2 (gaussianReal 0 1) ∧
      ∫ w, (linScoreOp s h w) ^ 2 ∂(gaussianReal 0 1) ≤
        (∫ p, (linScoreOpKernel s p.1 p.2) ^ 2 ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) *
          ∫ z, h z ^ 2 ∂(gaussianReal 0 1) := by
  have hK_int := integrable_sq_linScoreOpKernel s
  have hK_slice : ∀ᵐ w ∂(gaussianReal 0 1),
      Integrable (fun z : ℝ ↦ (linScoreOpKernel s w z) ^ 2) (gaussianReal 0 1) :=
    hK_int.prod_right_ae
  have hK_meas : Measurable (fun p : ℝ × ℝ ↦ linScoreOpKernel s p.1 p.2) := by
    unfold linScoreOpKernel linScoreKernel; fun_prop
  have hOp_meas : AEStronglyMeasurable (linScoreOp s h) (gaussianReal 0 1) := by
    have hh_int : Integrable h (gaussianReal 0 1) := hh.integrable one_le_two
    have hsm : StronglyMeasurable fun w : ℝ ↦
        ∫ z, (hh.aestronglyMeasurable.mk h z) * linScoreKernel s (√(s ^ 2 + 1) * w) z
          ∂(gaussianReal 0 1) := by
      refine StronglyMeasurable.integral_prod_right ?_
      exact (hh.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable measurable_snd).mul
        (by unfold linScoreKernel; fun_prop)
    have hae : linScoreOp s h =ᵐ[gaussianReal 0 1] fun w : ℝ ↦
        (∫ z, (hh.aestronglyMeasurable.mk h z) * linScoreKernel s (√(s ^ 2 + 1) * w) z
          ∂(gaussianReal 0 1)) / gaussianPDFReal 0 (varOneAdd s) (√(s ^ 2 + 1) * w) := by
      refine ae_of_all _ fun w ↦ ?_
      unfold linScoreOp linScoreResidual
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [hh.aestronglyMeasurable.ae_eq_mk] with z hz
      rw [hz]
    exact ((hsm.div (by fun_prop)).aestronglyMeasurable).congr hae.symm
  have hpt : ∀ᵐ w ∂(gaussianReal 0 1),
      (linScoreOp s h w) ^ 2 ≤
        (∫ z, (linScoreOpKernel s w z) ^ 2 ∂(gaussianReal 0 1)) *
          ∫ z, h z ^ 2 ∂(gaussianReal 0 1) := by
    filter_upwards [hK_slice] with w hw
    rw [linScoreOp_eq_integral_kernel]
    have hK_L2 : MemLp (fun z : ℝ ↦ linScoreOpKernel s w z) 2 (gaussianReal 0 1) :=
      (memLp_two_iff_integrable_sq (hK_meas.comp (measurable_const.prodMk measurable_id)
        |>.aestronglyMeasurable)).mpr hw
    have hcs := abs_real_inner_le_norm (hh.toLp h) (hK_L2.toLp (fun z ↦ linScoreOpKernel s w z))
    have hinner : inner ℝ (hh.toLp h) (hK_L2.toLp (fun z ↦ linScoreOpKernel s w z)) =
        ∫ z, h z * linScoreOpKernel s w z ∂(gaussianReal 0 1) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hh.coeFn_toLp, hK_L2.coeFn_toLp] with z hz1 hz2
      rw [hz1, hz2, RCLike.inner_apply, conj_trivial, mul_comm]
    have hnorm_h : ‖hh.toLp h‖ ^ 2 = ∫ z, h z ^ 2 ∂(gaussianReal 0 1) := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hh.coeFn_toLp] with z hz
      rw [hz, RCLike.inner_apply, conj_trivial, sq]
    have hnorm_K : ‖hK_L2.toLp (fun z ↦ linScoreOpKernel s w z)‖ ^ 2 =
        ∫ z, (linScoreOpKernel s w z) ^ 2 ∂(gaussianReal 0 1) := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hK_L2.coeFn_toLp] with z hz
      rw [hz, RCLike.inner_apply, conj_trivial, sq]
    rw [hinner] at hcs
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hcs 2
    rw [sq_abs, mul_pow, hnorm_h, hnorm_K, mul_comm] at hsq
    exact hsq
  have hdom : Integrable (fun w : ℝ ↦
      (∫ z, (linScoreOpKernel s w z) ^ 2 ∂(gaussianReal 0 1)) *
        ∫ z, h z ^ 2 ∂(gaussianReal 0 1)) (gaussianReal 0 1) :=
    (hK_int.integral_prod_left).mul_const _
  have hsq_int : Integrable (fun w : ℝ ↦ (linScoreOp s h w) ^ 2) (gaussianReal 0 1) := by
    refine hdom.mono' (hOp_meas.pow 2) ?_
    filter_upwards [hpt] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hw
  refine ⟨(memLp_two_iff_integrable_sq hOp_meas).mpr hsq_int, ?_⟩
  have hle := integral_mono_ae hsq_int hdom hpt
  rw [integral_mul_const, ← integral_prod _ hK_int] at hle
  exact hle

/-- Bounded linear operator `linScoreCLM s : L²(N(0, 1)) →L[ℝ] L²(N(0, 1))` induced by
`linScoreOp s`. -/
noncomputable def linScoreCLM (s : ℝ) :
    Lp ℝ 2 (gaussianReal 0 1) →L[ℝ] Lp ℝ 2 (gaussianReal 0 1) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_linScoreOp_and_norm_le s (Lp.memLp f)).1.toLp (linScoreOp s f)
      map_add' := fun f g ↦ by
        refine Lp.ext_iff.mpr ?_
        filter_upwards [(memLp_linScoreOp_and_norm_le s (Lp.memLp (f + g))).1.coeFn_toLp,
          (memLp_linScoreOp_and_norm_le s (Lp.memLp f)).1.coeFn_toLp,
          (memLp_linScoreOp_and_norm_le s (Lp.memLp g)).1.coeFn_toLp,
          Lp.coeFn_add ((memLp_linScoreOp_and_norm_le s (Lp.memLp f)).1.toLp (linScoreOp s f))
            ((memLp_linScoreOp_and_norm_le s (Lp.memLp g)).1.toLp (linScoreOp s g))]
          with w hfg hf hg hadd
        rw [hfg, hadd, Pi.add_apply, hf, hg]
        unfold linScoreOp linScoreResidual
        rw [← add_div]
        congr 1
        have hK_int : ∀ {u : ℝ → ℝ}, MemLp u 2 (gaussianReal 0 1) →
            Integrable (fun z ↦ u z * linScoreKernel s (√(s ^ 2 + 1) * w) z)
              (gaussianReal 0 1) := by
          intro u hu
          have hKb : HasPolyGrowth (fun z ↦ linScoreKernel s (√(s ^ 2 + 1) * w) z) := by
            refine HasPolyGrowth.of_bounded
              (B := (3 + |√(s ^ 2 + 1) * w| / (s ^ 2 + 1)) * (√(2 * π))⁻¹) fun z ↦ ?_
            unfold linScoreKernel
            set u₀ := √(s ^ 2 + 1) * w - s * z
            have h1 := gaussianPDFReal_zero_one_le u₀
            have h2 := sq_mul_gaussianPDFReal_zero_one_le u₀
            have h3 := abs_mul_gaussianPDFReal_zero_one_le u₀
            have hp := gaussianPDFReal_nonneg 0 1 u₀
            have hrew : (1 - u₀ ^ 2 + √(s ^ 2 + 1) * w / (s ^ 2 + 1) * u₀) *
                  gaussianPDFReal 0 1 u₀ =
                gaussianPDFReal 0 1 u₀ - u₀ ^ 2 * gaussianPDFReal 0 1 u₀ +
                  (√(s ^ 2 + 1) * w / (s ^ 2 + 1)) * (u₀ * gaussianPDFReal 0 1 u₀) := by ring
            rw [hrew]
            calc
              |gaussianPDFReal 0 1 u₀ - u₀ ^ 2 * gaussianPDFReal 0 1 u₀ +
                  (√(s ^ 2 + 1) * w / (s ^ 2 + 1)) * (u₀ * gaussianPDFReal 0 1 u₀)|
                ≤ |gaussianPDFReal 0 1 u₀ - u₀ ^ 2 * gaussianPDFReal 0 1 u₀| +
                    |(√(s ^ 2 + 1) * w / (s ^ 2 + 1)) * (u₀ * gaussianPDFReal 0 1 u₀)| :=
                  abs_add_le _ _
              _ ≤ (gaussianPDFReal 0 1 u₀ + u₀ ^ 2 * gaussianPDFReal 0 1 u₀) +
                    (|√(s ^ 2 + 1) * w| / (s ^ 2 + 1)) * |u₀ * gaussianPDFReal 0 1 u₀| := by
                  gcongr
                  · exact (abs_sub _ _).trans (by
                      rw [abs_of_nonneg hp, abs_of_nonneg (mul_nonneg (sq_nonneg _) hp)])
                  · rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < s ^ 2 + 1)]
              _ ≤ ((√(2 * π))⁻¹ + 2 * (√(2 * π))⁻¹) +
                    (|√(s ^ 2 + 1) * w| / (s ^ 2 + 1)) * (√(2 * π))⁻¹ := by
                  gcongr
              _ = (3 + |√(s ^ 2 + 1) * w| / (s ^ 2 + 1)) * (√(2 * π))⁻¹ := by ring
          have hK_L2 : MemLp (fun z ↦ linScoreKernel s (√(s ^ 2 + 1) * w) z) 2
              (gaussianReal 0 1) :=
            hKb.memLp_two (by unfold linScoreKernel; fun_prop) 0 1
          exact memLp_one_iff_integrable.mp (hu.mul hK_L2)
        rw [← integral_add (hK_int (Lp.memLp f)) (hK_int (Lp.memLp g))]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add f g] with z hz
        rw [hz, Pi.add_apply, add_mul]
      map_smul' := fun c f ↦ by
        refine Lp.ext_iff.mpr ?_
        filter_upwards [(memLp_linScoreOp_and_norm_le s (Lp.memLp (c • f))).1.coeFn_toLp,
          (memLp_linScoreOp_and_norm_le s (Lp.memLp f)).1.coeFn_toLp,
          Lp.coeFn_smul c ((memLp_linScoreOp_and_norm_le s (Lp.memLp f)).1.toLp (linScoreOp s f))]
          with w hcf hf hsmul
        rw [hcf, RingHom.id_apply, hsmul, Pi.smul_apply, smul_eq_mul, hf]
        unfold linScoreOp linScoreResidual
        rw [← mul_div_assoc, ← integral_const_mul]
        congr 1
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c f] with z hz
        rw [hz, Pi.smul_apply, smul_eq_mul, mul_assoc] }
    (√(∫ p, (linScoreOpKernel s p.1 p.2) ^ 2
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1))))
    fun f ↦ by
      have hbd := (memLp_linScoreOp_and_norm_le s (Lp.memLp f)).2
      have hnorm_lhs :
          ‖(memLp_linScoreOp_and_norm_le s (Lp.memLp f)).1.toLp (linScoreOp s f)‖ ^ 2 =
          ∫ w, (linScoreOp s f w) ^ 2 ∂(gaussianReal 0 1) := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(memLp_linScoreOp_and_norm_le s (Lp.memLp f)).1.coeFn_toLp] with w hw
        rw [hw, RCLike.inner_apply, conj_trivial, sq]
      have hnorm_f : ‖f‖ ^ 2 = ∫ z, ((f : ℝ → ℝ) z) ^ 2 ∂(gaussianReal 0 1) := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae (ae_of_all _ fun z ↦ by
          dsimp only; rw [RCLike.inner_apply, conj_trivial, sq])
      have hC_nn : 0 ≤ ∫ p, (linScoreOpKernel s p.1 p.2) ^ 2
          ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := integral_nonneg fun _ ↦ sq_nonneg _
      have hsq_le :
          ‖(memLp_linScoreOp_and_norm_le s (Lp.memLp f)).1.toLp (linScoreOp s f)‖ ^ 2 ≤
          (√(∫ p, (linScoreOpKernel s p.1 p.2) ^ 2
            ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) * ‖f‖) ^ 2 := by
        rw [hnorm_lhs, mul_pow, Real.sq_sqrt hC_nn, hnorm_f]
        exact hbd
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hrhs_nn : 0 ≤ √(∫ p, (linScoreOpKernel s p.1 p.2) ^ 2
          ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) * ‖f‖ :=
        mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg f)
      have hlhs_nn : 0 ≤
          ‖(memLp_linScoreOp_and_norm_le s (Lp.memLp f)).1.toLp (linScoreOp s f)‖ :=
        norm_nonneg _
      nlinarith

lemma linScoreCLM_apply_toLp (s : ℝ) {h : ℝ → ℝ} (hh : MemLp h 2 (gaussianReal 0 1)) :
    (linScoreCLM s (hh.toLp h) : ℝ → ℝ) =ᵐ[gaussianReal 0 1] linScoreOp s h := by
  have h1 := (memLp_linScoreOp_and_norm_le s (Lp.memLp (hh.toLp h))).1.coeFn_toLp
  filter_upwards [h1] with w hw
  rw [show (linScoreCLM s (hh.toLp h) : ℝ → ℝ) w =
      ((memLp_linScoreOp_and_norm_le s (Lp.memLp (hh.toLp h))).1.toLp
        (linScoreOp s (hh.toLp h)) : ℝ → ℝ) w from rfl, hw]
  unfold linScoreOp linScoreResidual
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hh.coeFn_toLp] with z hz
  rw [hz]

/-- Exact diagonal action of `linScoreCLM s` on every Hermite basis vector `hermiteL2 n`:
`linScoreCLM s (hermiteL2 n) = ((n + 1) (s / √(s² + 1))ⁿ / (s² + 1)) • hermiteL2 n`. -/
theorem linScoreCLM_hermiteL2 (s : ℝ) (n : ℕ) :
    linScoreCLM s (hermiteL2 n) =
      (((n + 1 : ℕ) : ℝ) * (s / √(s ^ 2 + 1)) ^ n / (s ^ 2 + 1)) • hermiteL2 n := by
  have hs : 0 < s ^ 2 + 1 := by positivity
  have hr : 0 < √(s ^ 2 + 1) := Real.sqrt_pos.mpr hs
  refine Lp.ext_iff.mpr ?_
  have hclm := linScoreCLM_apply_toLp s
    ((memLp_two_hermiteReal_gaussianReal n).const_mul (√(n ! : ℝ))⁻¹)
  filter_upwards [hclm, Lp.coeFn_smul (((n + 1 : ℕ) : ℝ) * (s / √(s ^ 2 + 1)) ^ n / (s ^ 2 + 1))
      (hermiteL2 n), hermiteL2_coeFn_ae n] with w hw hsmul hn
  rw [show hermiteL2 n = ((memLp_two_hermiteReal_gaussianReal n).const_mul (√(n ! : ℝ))⁻¹).toLp _
      from rfl] at *
  rw [hw, hsmul, Pi.smul_apply, smul_eq_mul, hn]
  unfold linScoreOp linScoreResidual
  have hpull : (∫ z, (√(n ! : ℝ))⁻¹ * hermiteReal n z *
        linScoreKernel s (√(s ^ 2 + 1) * w) z ∂(gaussianReal 0 1)) =
      (√(n ! : ℝ))⁻¹ * linScoreResidual s (hermiteReal n) (√(s ^ 2 + 1) * w) := by
    unfold linScoreResidual
    rw [← integral_const_mul]
    congr 1; ext z; ring
  rw [hpull, linScoreResidual_hermiteReal s n (√(s ^ 2 + 1) * w), mul_div_cancel_left₀ _ hr.ne']
  have hpdf_pos : 0 < gaussianPDFReal 0 (varOneAdd s) (√(s ^ 2 + 1) * w) :=
    gaussianPDFReal_pos 0 (varOneAdd s) _ (varOneAdd_ne_zero s)
  field_simp [hpdf_pos.ne']

/-- **Exact Spectral Diagonalization of `linScoreOp s` on ALL of `L²(N(0, 1))`:**
for every `h ∈ L²(N(0, 1))`,
`∫ w, (linScoreOp s h w)² dN(0, 1) = ∑' n, ((n+1)² (s²/(s²+1))ⁿ / (s²+1)²) (⟨h, He_n⟩² / n!)`.
-/
theorem hasSum_sq_linScoreOp (s : ℝ) {h : ℝ → ℝ} (hh : MemLp h 2 (gaussianReal 0 1)) :
    HasSum
      (fun n : ℕ ↦
        (((n + 1 : ℕ) : ℝ) ^ 2 * (s ^ 2 / (s ^ 2 + 1)) ^ n / (s ^ 2 + 1) ^ 2) *
          ((∫ z, h z * hermiteReal n z ∂(gaussianReal 0 1)) ^ 2 / (n ! : ℝ)))
      (∫ w, (linScoreOp s h w) ^ 2 ∂(gaussianReal 0 1)) := by
  set f := hh.toLp h
  set Tf := linScoreCLM s f
  have hcoord_Tf : ∀ n : ℕ,
      hermiteHilbertBasis.repr Tf n =
        (((n + 1 : ℕ) : ℝ) * (s / √(s ^ 2 + 1)) ^ n / (s ^ 2 + 1)) *
          hermiteHilbertBasis.repr f n := by
    intro n
    have hsum_f : HasSum (fun k : ℕ ↦ hermiteHilbertBasis.repr f k • hermiteHilbertBasis k) f :=
      hermiteHilbertBasis.hasSum_repr f
    have hsum_Tf : HasSum
        (fun k : ℕ ↦ linScoreCLM s (hermiteHilbertBasis.repr f k • hermiteHilbertBasis k)) Tf :=
      hsum_f.map (linScoreCLM s).toLinearMap (linScoreCLM s).continuous
    have hsum_inner : HasSum
        (fun k : ℕ ↦ inner ℝ (hermiteHilbertBasis n)
          (linScoreCLM s (hermiteHilbertBasis.repr f k • hermiteHilbertBasis k)))
        (inner ℝ (hermiteHilbertBasis n) Tf) :=
      hsum_Tf.map (innerSL ℝ (hermiteHilbertBasis n)).toLinearMap
        (innerSL ℝ (hermiteHilbertBasis n)).continuous
    have hterm : ∀ k : ℕ,
        inner ℝ (hermiteHilbertBasis n)
          (linScoreCLM s (hermiteHilbertBasis.repr f k • hermiteHilbertBasis k)) =
        if k = n then
          (((n + 1 : ℕ) : ℝ) * (s / √(s ^ 2 + 1)) ^ n / (s ^ 2 + 1)) *
            hermiteHilbertBasis.repr f n
        else 0 := by
      intro k
      rw [map_smul, coe_hermiteHilbertBasis, linScoreCLM_hermiteL2 s k, inner_smul_right,
        inner_smul_right, orthonormal_iff_ite.mp orthonormal_hermiteL2 n k]
      by_cases hkn : k = n
      · subst hkn; simp [mul_comm]
      · simp [hkn, Ne.symm hkn]
    simp_rw [hterm] at hsum_inner
    have hsingle := hasSum_ite_eq n
      ((((n + 1 : ℕ) : ℝ) * (s / √(s ^ 2 + 1)) ^ n / (s ^ 2 + 1)) *
        hermiteHilbertBasis.repr f n)
    rw [HilbertBasis.repr_apply_apply]
    exact hsum_inner.unique hsingle
  have hparseval := hermiteHilbertBasis.hasSum_inner_mul_inner Tf Tf
  have hnorm_Tf : inner ℝ Tf Tf = ∫ w, (linScoreOp s h w) ^ 2 ∂(gaussianReal 0 1) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [linScoreCLM_apply_toLp s hh] with w hw
    rw [show (Tf : ℝ → ℝ) w = (linScoreCLM s (hh.toLp h) : ℝ → ℝ) w from rfl, hw,
      RCLike.inner_apply, conj_trivial, sq]
  rw [hnorm_Tf] at hparseval
  refine hparseval.congr_fun fun n ↦ ?_
  have h1 : inner ℝ (hermiteHilbertBasis n) Tf = hermiteHilbertBasis.repr Tf n :=
    (HilbertBasis.repr_apply_apply hermiteHilbertBasis Tf n).symm
  have h2 : inner ℝ Tf (hermiteHilbertBasis n) = hermiteHilbertBasis.repr Tf n := by
    rw [real_inner_comm]; exact h1
  rw [h1, h2, hcoord_Tf n, hermiteHilbertBasis_repr_apply hh n]
  have hs : 0 ≤ s ^ 2 + 1 := by positivity
  have hfac : (0 : ℝ) ≤ (n ! : ℝ) := Nat.cast_nonneg _
  have hpow : ((s / √(s ^ 2 + 1)) ^ n) ^ 2 = (s ^ 2 / (s ^ 2 + 1)) ^ n := by
    rw [← pow_mul, mul_comm n 2, pow_mul, div_pow, Real.sq_sqrt hs]
  calc
    (((n + 1 : ℕ) : ℝ) ^ 2 * (s ^ 2 / (s ^ 2 + 1)) ^ n / (s ^ 2 + 1) ^ 2) *
        ((∫ z, h z * hermiteReal n z ∂(gaussianReal 0 1)) ^ 2 / (n ! : ℝ))
      = ((((n + 1 : ℕ) : ℝ) * (s / √(s ^ 2 + 1)) ^ n / (s ^ 2 + 1)) *
          ((√(n ! : ℝ))⁻¹ * ∫ z, h z * hermiteReal n z ∂(gaussianReal 0 1))) ^ 2 := by
        have h1 : (((n + 1 : ℕ) : ℝ) * (s / √(s ^ 2 + 1)) ^ n / (s ^ 2 + 1)) ^ 2 =
            ((n + 1 : ℕ) : ℝ) ^ 2 * (s ^ 2 / (s ^ 2 + 1)) ^ n / (s ^ 2 + 1) ^ 2 := by
          rw [div_pow, mul_pow, hpow]
        have h2 : ((√(n ! : ℝ))⁻¹ * ∫ z, h z * hermiteReal n z ∂(gaussianReal 0 1)) ^ 2 =
            (∫ z, h z * hermiteReal n z ∂(gaussianReal 0 1)) ^ 2 / (n ! : ℝ) := by
          rw [mul_pow, inv_pow, Real.sq_sqrt hfac, div_eq_inv_mul]
        rw [mul_pow, h1, h2]
    _ = ((((n + 1 : ℕ) : ℝ) * (s / √(s ^ 2 + 1)) ^ n / (s ^ 2 + 1)) *
          ((√(n ! : ℝ))⁻¹ * ∫ z, h z * hermiteReal n z ∂(gaussianReal 0 1))) *
        ((((n + 1 : ℕ) : ℝ) * (s / √(s ^ 2 + 1)) ^ n / (s ^ 2 + 1)) *
          ((√(n ! : ℝ))⁻¹ * ∫ z, h z * hermiteReal n z ∂(gaussianReal 0 1))) := sq _

/-- Integrability of `(linScoreResidual s h y)² / φ_s(y)` over `ℝ` for every `h ∈ L²(N(0, 1))`. -/
lemma integrable_sq_linScoreResidual_div_density (s : ℝ) {h : ℝ → ℝ}
    (hh : MemLp h 2 (gaussianReal 0 1)) :
    Integrable
      (fun y : ℝ ↦ (linScoreResidual s h y) ^ 2 / gaussianPDFReal 0 (varOneAdd s) y) volume := by
  have hs : 0 < s ^ 2 + 1 := by positivity
  have hr : 0 < √(s ^ 2 + 1) := Real.sqrt_pos.mpr hs
  have hOp_sq : Integrable (fun w : ℝ ↦ (linScoreOp s h w) ^ 2) (gaussianReal 0 1) :=
    (memLp_linScoreOp_and_norm_le s hh).1.integrable_sq
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at hOp_sq
  have hcomp : Integrable (fun w : ℝ ↦
      (linScoreResidual s h (√(s ^ 2 + 1) * w)) ^ 2 /
        gaussianPDFReal 0 (varOneAdd s) (√(s ^ 2 + 1) * w)) volume := by
    refine (hOp_sq.const_mul (√(s ^ 2 + 1))⁻¹).congr (ae_of_all _ fun w ↦ ?_)
    dsimp only [linScoreOp]
    rw [toReal_gaussianPDF, gaussianPDFReal_varOneAdd_eq s (√(s ^ 2 + 1) * w),
      mul_div_cancel_left₀ _ hr.ne']
    have hp : 0 < gaussianPDFReal 0 1 w := gaussianPDFReal_pos 0 1 w one_ne_zero
    field_simp [hr.ne', hp.ne']
  exact (integrable_comp_mul_left_iff
    (g := fun y : ℝ ↦ (linScoreResidual s h y) ^ 2 / gaussianPDFReal 0 (varOneAdd s) y)
    hr.ne').mp hcomp

/-- **Exact `y`-Integral Spectral Formula for the Linearized Score Residual:**
for every `s : ℝ` and every `h ∈ L²(N(0, 1))`,
`∫ y, (linScoreResidual s h y)² / φ_s(y) = ∑' n, ((n+1)² (s²/(s²+1))ⁿ / (s²+1)²) (⟨h, He_n⟩² / n!)`.
-/
theorem integral_sq_linScoreResidual_div_density_eq_tsum (s : ℝ) {h : ℝ → ℝ}
    (hh : MemLp h 2 (gaussianReal 0 1)) :
    ∫ y, (linScoreResidual s h y) ^ 2 / gaussianPDFReal 0 (varOneAdd s) y =
      ∑' n : ℕ,
        (((n + 1 : ℕ) : ℝ) ^ 2 * (s ^ 2 / (s ^ 2 + 1)) ^ n / (s ^ 2 + 1) ^ 2) *
          ((∫ z, h z * hermiteReal n z ∂(gaussianReal 0 1)) ^ 2 / (n ! : ℝ)) := by
  have hs : 0 < s ^ 2 + 1 := by positivity
  have hr : 0 < √(s ^ 2 + 1) := Real.sqrt_pos.mpr hs
  rw [(hasSum_sq_linScoreOp s hh).tsum_eq]
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hchange := Measure.integral_comp_mul_left
    (fun y : ℝ ↦ (linScoreResidual s h y) ^ 2 / gaussianPDFReal 0 (varOneAdd s) y) (√(s ^ 2 + 1))
  rw [abs_of_pos (inv_pos.mpr hr)] at hchange
  have hsmul : (√(s ^ 2 + 1))⁻¹ *
      ∫ y, (linScoreResidual s h y) ^ 2 / gaussianPDFReal 0 (varOneAdd s) y =
      ∫ w, (linScoreResidual s h (√(s ^ 2 + 1) * w)) ^ 2 /
        gaussianPDFReal 0 (varOneAdd s) (√(s ^ 2 + 1) * w) := by
    simpa [smul_eq_mul] using hchange.symm
  have hEq : ∫ y, (linScoreResidual s h y) ^ 2 / gaussianPDFReal 0 (varOneAdd s) y =
      √(s ^ 2 + 1) * ∫ w, (linScoreResidual s h (√(s ^ 2 + 1) * w)) ^ 2 /
        gaussianPDFReal 0 (varOneAdd s) (√(s ^ 2 + 1) * w) := by
    rw [← hsmul, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  rw [hEq, ← integral_const_mul]
  congr 1; ext w
  simp only [smul_eq_mul, linScoreOp]
  rw [gaussianPDFReal_varOneAdd_eq s (√(s ^ 2 + 1) * w), mul_div_cancel_left₀ _ hr.ne']
  have hpdf_pos : 0 < gaussianPDFReal 0 1 w := gaussianPDFReal_pos 0 1 w one_ne_zero
  field_simp [hr.ne', hpdf_pos.ne']


end ProbabilityTheory
