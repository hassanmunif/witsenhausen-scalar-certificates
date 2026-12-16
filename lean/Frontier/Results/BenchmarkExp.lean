/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Directed integer evaluation of Gaussian densities

A supporting line for the exponential at zero gives both sides after
reflection and inversion. Repeated squaring with directed integer division
allows evaluation using only natural number arithmetic.
-/

@[expose] public section

open ProbabilityTheory Real

namespace Frontier.Benchmark.Dyadic

/-- Iterate squaring with downward rounding at scale q. -/
def sqLo (q u : ℕ) : ℕ → ℕ
  | 0 => u
  | k + 1 => (sqLo q u k) ^ 2 / q

/-- Iterate squaring with upward rounding at scale q. -/
def sqHi (q u : ℕ) : ℕ → ℕ
  | 0 => u
  | k + 1 => (sqHi q u k) ^ 2 / q + 1

/-- Lower approximation to exp(−n/d) at scale q with k squarings. -/
def expLo (q n d k : ℕ) : ℕ :=
  let t := 2 ^ k * d
  sqLo q (q * (t - n) / t) k

/-- Upper approximation to exp(−n/d) at scale q with k squarings. -/
def expHi (q n d k : ℕ) : ℕ :=
  let t := 2 ^ k * d
  sqHi q (q * t / (t + n) + 1) k

private theorem down (a : ℕ) {b : ℕ} (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / b := by
  rw [le_div_iff₀ (by positivity : 0 < (b : ℝ))]
  exact_mod_cast Nat.div_mul_le_self a b

private theorem up (a : ℕ) {b : ℕ} (hb : 0 < b) :
    (a : ℝ) / b ≤ ((a / b + 1 : ℕ) : ℝ) := by
  rw [div_le_iff₀ (by positivity : 0 < (b : ℝ)), mul_comm]
  exact_mod_cast (Nat.lt_mul_div_succ a hb).le

private theorem sqLo_spec {q : ℕ} (hq : 0 < q) (u k : ℕ) :
    (sqLo q u k : ℝ) / q ≤ ((u : ℝ) / q) ^ (2 ^ k : ℕ) := by
  induction k with
  | zero => simp [sqLo]
  | succ k ih =>
    rw [sqLo, pow_succ 2 k, pow_mul]
    refine le_trans (div_le_div_of_nonneg_right (down _ hq) (by positivity)) ?_
    rw [Nat.cast_pow]
    convert pow_le_pow_left₀ (by positivity) ih 2 using 1
    ring

private theorem sqHi_spec {q : ℕ} (hq : 0 < q) (u k : ℕ) :
    ((u : ℝ) / q) ^ (2 ^ k : ℕ) ≤ (sqHi q u k : ℝ) / q := by
  induction k with
  | zero => simp [sqHi]
  | succ k ih =>
    rw [sqHi, pow_succ 2 k, pow_mul]
    refine le_trans ?_ (div_le_div_of_nonneg_right (up _ hq) (by positivity))
    rw [Nat.cast_pow]
    convert pow_le_pow_left₀ (by positivity) ih 2 using 1
    ring

private theorem seedLo {q d : ℕ} (hq : 0 < q) (hd : 0 < d) (n : ℕ) :
    ((q * (d - n) / d : ℕ) : ℝ) / q ≤ exp (-(n : ℝ) / d) := by
  by_cases hn : n ≤ d
  · refine le_trans ?_ (add_one_le_exp _)
    refine le_trans (div_le_div_of_nonneg_right (down _ hd) (by positivity)) ?_
    rw [Nat.cast_mul, Nat.cast_sub hn]
    field_simp
    linarith
  · simp [Nat.sub_eq_zero_of_le (le_of_not_ge hn), (exp_pos _).le]

private theorem seedHi {q d : ℕ} (hq : 0 < q) (hd : 0 < d) (n : ℕ) :
    exp (-(n : ℝ) / d) ≤ ((q * d / (d + n) + 1 : ℕ) : ℝ) / q := by
  rw [neg_div, exp_neg]
  refine le_trans (inv_anti₀ (by positivity) (add_one_le_exp _)) ?_
  refine le_trans ?_ (div_le_div_of_nonneg_right (up _ (by positivity)) (by positivity))
  push_cast
  field_simp
  linarith

/-- Both bounds are valid at any positive scale and any number of squarings. -/
theorem exp_spec {q d : ℕ} (hq : 0 < q) (hd : 0 < d) (n k : ℕ) :
    (expLo q n d k : ℝ) / q ≤ exp (-(n : ℝ) / d) ∧
      exp (-(n : ℝ) / d) ≤ (expHi q n d k : ℝ) / q := by
  have ht : 0 < 2 ^ k * d := by positivity
  have he : exp (-(n : ℝ) / d) =
      exp (-(n : ℝ) / (↑(2 ^ k * d : ℕ) : ℝ)) ^ (2 ^ k : ℕ) := by
    rw [← exp_nat_mul]
    congr 1
    push_cast
    field_simp
  rw [he]
  exact ⟨(sqLo_spec hq _ k).trans (pow_le_pow_left₀ (by positivity) (seedLo hq ht n) _),
    (pow_le_pow_left₀ (exp_pos _).le (seedHi hq ht n) _).trans (sqHi_spec hq _ k)⟩

/-- Internal fixed-point scale. -/
def precision : ℕ := 2 ^ 96

/-- Lower approximation to the unnormalized source density. -/
def sourceLo (p n d : ℕ) : ℕ :=
  p * expLo precision (n ^ 2) (50 * d ^ 2) 40 / precision

/-- Upper approximation to the unnormalized source density. -/
def sourceHi (p n d : ℕ) : ℕ :=
  min p (p * expHi precision (n ^ 2) (50 * d ^ 2) 40 / precision + 1)

/-- Lower approximation to the standard normal density. -/
def densityLo (p n d : ℕ) : ℕ :=
  p * 398942280401432677 * expLo precision (n ^ 2) (2 * d ^ 2) 40 /
    (10 ^ 18 * precision)

/-- Upper approximation to the standard normal density. -/
def densityHi (p n d : ℕ) : ℕ :=
  p * 398942280401432678 * expHi precision (n ^ 2) (2 * d ^ 2) 40 /
    (10 ^ 18 * precision) + 1

/-- A rational enclosure of the standard normal density at zero. -/
theorem normalizer :
    398942280401432677 / 1000000000000000000 ≤ (√(2 * π))⁻¹ ∧
      (√(2 * π))⁻¹ ≤ 398942280401432678 / 1000000000000000000 := by
  constructor
  · rw [le_inv_comm₀ (by norm_num) (by positivity), Real.sqrt_le_iff]
    exact ⟨by norm_num, by linarith [Real.pi_lt_d20]⟩
  · rw [inv_le_comm₀ (by positivity) (by norm_num), Real.le_sqrt (by norm_num) (by positivity)]
    linarith [Real.pi_gt_d20]

private theorem scale {p a b t : ℕ} (hp : 0 < p) (ht : 0 < t) :
    ((p * a / t : ℕ) : ℝ) / p ≤ (a : ℝ) / t ∧
      (b : ℝ) / t ≤ ((p * b / t + 1 : ℕ) : ℝ) / p := by
  constructor
  · refine le_trans (div_le_div_of_nonneg_right (down _ ht) (by positivity)) ?_
    rw [Nat.cast_mul]
    field_simp
    exact le_rfl
  · refine le_trans ?_ (div_le_div_of_nonneg_right (up _ ht) (by positivity))
    rw [Nat.cast_mul]
    field_simp
    exact le_rfl

/-- Integer bounds on the raw source weight for variance 25. -/
theorem source_spec {p n d : ℕ} (hp : 0 < p) (hd : 0 < d) :
    (sourceLo p n d : ℝ) / p ≤ exp (-((n : ℝ) / d) ^ 2 / 50) ∧
      exp (-((n : ℝ) / d) ^ 2 / 50) ≤ (sourceHi p n d : ℝ) / p := by
  have hq : 0 < precision := by decide
  obtain ⟨hl, hh⟩ := exp_spec hq (show 0 < 50 * d ^ 2 by positivity) (n ^ 2) 40
  have he : -((n : ℝ) / d) ^ 2 / 50 = -(↑(n ^ 2 : ℕ) : ℝ) / ↑(50 * d ^ 2 : ℕ) := by
    push_cast
    ring
  rw [he]
  obtain ⟨h₁, h₂⟩ := scale hp hq (a := expLo precision (n ^ 2) (50 * d ^ 2) 40)
    (b := expHi precision (n ^ 2) (50 * d ^ 2) 40)
  refine ⟨h₁.trans hl, ?_⟩
  have hp' : 0 < (p : ℝ) := by positivity
  rw [sourceHi, Nat.cast_min, le_div_iff₀ hp']
  refine le_min ?_ ((le_div_iff₀ hp').mp (hh.trans h₂))
  have hneg : -(↑(n ^ 2 : ℕ) : ℝ) / ↑(50 * d ^ 2 : ℕ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by simp) (by positivity)
  simpa using mul_le_mul_of_nonneg_right (exp_le_one_iff.mpr hneg) hp'.le

/-- Integer bounds on the exact density used in finite decoder observations. -/
theorem density_spec {p n d : ℕ} (hp : 0 < p) (hd : 0 < d) :
    (densityLo p n d : ℝ) / p ≤ gaussianPDFReal 0 1 ((n : ℝ) / d) ∧
      gaussianPDFReal 0 1 ((n : ℝ) / d) ≤ (densityHi p n d : ℝ) / p := by
  have hq : 0 < precision := by decide
  obtain ⟨hl, hh⟩ := exp_spec hq (show 0 < 2 * d ^ 2 by positivity) (n ^ 2) 40
  have he : -((n : ℝ) / d) ^ 2 / 2 = -(↑(n ^ 2 : ℕ) : ℝ) / ↑(2 * d ^ 2 : ℕ) := by
    push_cast
    ring
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, he]
  push_cast at hl hh
  obtain ⟨h₁, h₂⟩ := scale hp (show 0 < 10 ^ 18 * precision by positivity)
    (a := 398942280401432677 * expLo precision (n ^ 2) (2 * d ^ 2) 40)
    (b := 398942280401432678 * expHi precision (n ^ 2) (2 * d ^ 2) 40)
  unfold densityLo densityHi
  rw [mul_assoc, mul_assoc]
  constructor
  · refine h₁.trans ?_
    push_cast
    rw [← div_mul_div_comm]
    exact mul_le_mul normalizer.1 hl (by positivity) (by positivity)
  · refine le_trans ?_ h₂
    push_cast
    rw [← div_mul_div_comm]
    exact mul_le_mul normalizer.2 hh (exp_pos _).le (by positivity)

/-- Source bounds at signed inputs with rational absolute value. -/
theorem source_abs_spec {p n d : ℕ} {x : ℝ} (hp : 0 < p) (hd : 0 < d)
    (hx : |x| = (n : ℝ) / d) :
    (sourceLo p n d : ℝ) / p ≤ exp (-x ^ 2 / 50) ∧
      exp (-x ^ 2 / 50) ≤ (sourceHi p n d : ℝ) / p := by
  have h := source_spec (n := n) hp hd
  rwa [← hx, sq_abs] at h

/-- Restore the source normalization using a rational lower multiplier. -/
theorem source_pdf_lower {p n d : ℕ} {x : ℝ} (hp : 0 < p) (hd : 0 < d)
    (hx : |x| = (n : ℝ) / d) :
    ((sourceLo p n d : ℝ) / p) / (5 * 2.506628274632) ≤ gaussianPDFReal 0 25 x := by
  have hl : 1 / 2.506628274632 ≤ (√(2 * π))⁻¹ := le_trans (by norm_num) normalizer.1
  have hs : √(2 * π * 25) = √(2 * π) * 5 := by
    rw [Real.sqrt_mul (by positivity), show (25 : ℝ) = 5 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
  have h := mul_le_mul hl (source_abs_spec hp hd hx).1 (by positivity) (by positivity)
  convert div_le_div_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 5) using 1
  · ring
  · norm_num [gaussianPDFReal, hs]
    ring

/-- Density bounds at signed inputs with rational absolute value. -/
theorem density_abs_spec {p n d : ℕ} {x : ℝ} (hp : 0 < p) (hd : 0 < d)
    (hx : |x| = (n : ℝ) / d) :
    (densityLo p n d : ℝ) / p ≤ gaussianPDFReal 0 1 x ∧
      gaussianPDFReal 0 1 x ≤ (densityHi p n d : ℝ) / p := by
  have h := density_spec (n := n) hp hd
  simpa only [← hx, gaussianPDFReal, sub_zero, sq_abs] using h

private theorem upExact (a : ℕ) {b : ℕ} (hb : 0 < b) :
    (a : ℝ) / b ≤ (((a + b - 1) / b : ℕ) : ℝ) := by
  have h := Nat.lt_mul_div_succ (a + b - 1) hb
  rw [Nat.mul_add, Nat.mul_one] at h
  have h' : a ≤ b * ((a + b - 1) / b) := by omega
  rw [div_le_iff₀ (by positivity : 0 < (b : ℝ)), mul_comm]
  exact_mod_cast h'

/-- Multiply two nonnegative intervals with exact integer ceiling on the upper side. -/
theorem mul_spec {p a b c e : ℕ} {x y : ℝ} (hp : 0 < p)
    (hx : (a : ℝ) / p ≤ x ∧ x ≤ (b : ℝ) / p)
    (hy : (c : ℝ) / p ≤ y ∧ y ≤ (e : ℝ) / p) :
    ((a * c / p : ℕ) : ℝ) / p ≤ x * y ∧
      x * y ≤ (((b * e + p - 1) / p : ℕ) : ℝ) / p := by
  have hy₀ : 0 ≤ y := le_trans (by positivity) hy.1
  have hx₀ : 0 ≤ x := le_trans (by positivity) hx.1
  constructor
  · refine le_trans (div_le_div_of_nonneg_right (down _ hp) (by positivity)) ?_
    rw [Nat.cast_mul]
    convert mul_le_mul hx.1 hy.1 (by positivity) hx₀ using 1
    ring
  · refine le_trans ?_ (div_le_div_of_nonneg_right (upExact _ hp) (by positivity))
    rw [Nat.cast_mul]
    convert mul_le_mul hx.2 hy.2 hy₀ (by positivity) using 1
    ring

/-- Lower likelihood mass for a raw Gaussian prior at n/d and noise at i/o. -/
def massLo (p n d i o : ℕ) : ℕ := sourceLo p n d * densityLo p i o / p

/-- Upper likelihood mass for the same coordinates. -/
def massHi (p n d i o : ℕ) : ℕ := (sourceHi p n d * densityHi p i o + p - 1) / p

/-- Joint likelihood bounds at signed inputs with rational absolute values. -/
theorem mass_spec {p n d i o : ℕ} {x y : ℝ} (hp : 0 < p) (hd : 0 < d) (ho : 0 < o)
    (hx : |x| = (n : ℝ) / d) (hy : |y| = (i : ℝ) / o) :
    (massLo p n d i o : ℝ) / p ≤ exp (-x ^ 2 / 50) * gaussianPDFReal 0 1 y ∧
      exp (-x ^ 2 / 50) * gaussianPDFReal 0 1 y ≤ (massHi p n d i o : ℝ) / p :=
  mul_spec hp (source_abs_spec hp hd hx) (density_abs_spec hp ho hy)

private theorem sqLo_mono (q k : ℕ) {a b : ℕ} (h : a ≤ b) :
    sqLo q a k ≤ sqLo q b k := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [sqLo, sqLo]
    gcongr

/-- Downward rounding preserves monotonicity in the input numerator. -/
theorem expLo_anti (q d k : ℕ) {a b : ℕ} (h : a ≤ b) :
    expLo q b d k ≤ expLo q a d k := by
  unfold expLo
  apply sqLo_mono
  gcongr

/-- Monotonicity of the lower source table. -/
theorem sourceLo_anti (p d : ℕ) {a b : ℕ} (h : a ≤ b) :
    sourceLo p b d ≤ sourceLo p a d := by
  unfold sourceLo
  exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (expLo_anti _ _ _ (Nat.pow_le_pow_left h _)))

/-- Monotonicity of the lower noise table. -/
theorem densityLo_anti (p d : ℕ) {a b : ℕ} (h : a ≤ b) :
    densityLo p b d ≤ densityLo p a d := by
  unfold densityLo
  exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (expLo_anti _ _ _ (Nat.pow_le_pow_left h _)))

/-- Minimum lower weight for spacing 46/25, phase denominator 6 and half-width 9. -/
theorem sourceLo_grid {n : ℕ} (hn : n ≤ 1311) :
    9527584 ≤ sourceLo (2 ^ 32) n 75 := by
  refine le_trans ?_ (sourceLo_anti _ _ hn)
  decide +kernel

/-- Exact positive support of the lower noise table at step 1/15. -/
theorem densityLo_grid (n : ℕ) : 0 < densityLo (2 ^ 32) n 15 ↔ n ≤ 97 := by
  constructor
  · intro hn
    by_contra! h
    have h₀ : densityLo (2 ^ 32) 98 15 = 0 := by decide +kernel
    exact hn.not_ge ((densityLo_anti _ _ (show 98 ≤ n from h)).trans h₀.le)
  · intro hn
    refine lt_of_lt_of_le ?_ (densityLo_anti _ _ hn)
    decide +kernel

example : densityLo (2 ^ 32) 1 1 = 1039256348 := by decide +kernel
example : densityHi (2 ^ 32) 1 1 = 1039256349 := by decide +kernel

end Frontier.Benchmark.Dyadic
