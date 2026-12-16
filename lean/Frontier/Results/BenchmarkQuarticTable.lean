/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.BenchmarkInputs
public import Frontier.Results.BenchmarkQuarticDensity

/-!
# Directed arithmetic for the five-point noise correction

All rational checks use natural numbers. Three reciprocal terms have
positive coefficients, and the two nearest neighbors have negative
coefficients. The direction of rounding is reversed on those two terms.
-/

@[expose] public section

open ProbabilityTheory Real

namespace Frontier.Benchmark.Quartic

/-- Density numerators at the center, the two outer points, and the two
inner points of the fourth difference. -/
structure Five where
  center : ℕ
  outerL : ℕ
  outerR : ℕ
  innerL : ℕ
  innerR : ℕ

namespace Five

variable (v : Five)

/-- All denominators of the directed rational expression are positive. -/
def Positive : Prop :=
  0 < v.center ∧ 0 < v.outerL ∧ 0 < v.outerR ∧ 0 < v.innerL ∧ 0 < v.innerR

instance : Decidable v.Positive := by unfold Positive; infer_instance

/-- Common denominator. -/
def den : ℕ := v.center * v.outerL * v.outerR * v.innerL * v.innerR

/-- Positive part of the numerator. -/
def plus : ℕ :=
  (54 * v.outerL * v.outerR + v.center * (v.outerL + v.outerR)) * v.innerL * v.innerR

/-- Magnitude of the negative part of the numerator. -/
def minus : ℕ := 4 * v.center * v.outerL * v.outerR * (v.innerL + v.innerR)

/-- Reciprocal expression for a given integer density scale. -/
noncomputable def value (p : ℕ) : ℝ :=
  54 * ((p : ℝ) / v.center) + p / (v.outerL : ℝ) + p / (v.outerR : ℝ) -
    4 * ((p : ℝ) / v.innerL) - 4 * ((p : ℝ) / v.innerR)

theorem den_pos (h : v.Positive) : 0 < (v.den : ℝ) := by
  obtain ⟨ha, hb, hc, hd, he⟩ := h
  unfold den
  positivity

theorem clear_den (p : ℕ) (h : v.Positive) :
    v.value p * (v.den : ℝ) = p * ((v.plus : ℝ) - v.minus) := by
  obtain ⟨ha, hb, hc, hd, he⟩ := h
  unfold value den plus minus
  push_cast
  field_simp
  ring

theorem upper_test {l : ℕ} (p : ℕ) (h : v.Positive)
    (ht : l * v.plus ≤ 48 * v.den + l * v.minus) :
    (l : ℝ) * v.value p ≤ 48 * p := by
  apply le_of_mul_le_mul_right _ (v.den_pos h)
  rw [mul_assoc, v.clear_den p h]
  have hx : (l : ℝ) * v.plus ≤ 48 * (v.den : ℝ) + l * (v.minus : ℝ) := by exact_mod_cast ht
  linarith only [mul_le_mul_of_nonneg_left hx (show 0 ≤ (p : ℝ) from Nat.cast_nonneg p)]

theorem lower_test {u : ℕ} (p : ℕ) (h : v.Positive)
    (ht : 48 * v.den + u * v.minus ≤ u * v.plus) :
    48 * (p : ℝ) ≤ u * v.value p := by
  apply le_of_mul_le_mul_right _ (v.den_pos h)
  rw [mul_assoc (u : ℝ), v.clear_den p h]
  have hx : 48 * (v.den : ℝ) + u * (v.minus : ℝ) ≤ (u : ℝ) * v.plus := by exact_mod_cast ht
  linarith only [mul_le_mul_of_nonneg_left hx (show 0 ≤ (p : ℝ) from Nat.cast_nonneg p)]

end Five

/-- Take like-directed bounds on the outside and opposite bounds on the inside. -/
def stencil (f g : ℕ → ℕ) (z : ℕ) : Five :=
  ⟨f z, f (Inputs.gap z 2), f (z + 2), g (Inputs.gap z 1), g (z + 1)⟩

/-- Lower Gaussian density numerator on a grid of spacing n/d. -/
def baseLo (p n d z : ℕ) : ℕ := Dyadic.densityLo p (n * z) d

/-- Upper Gaussian density numerator on a grid of spacing n/d. -/
def baseHi (p n d z : ℕ) : ℕ := Dyadic.densityHi p (n * z) d

/-- Check the whole rational enclosure for a single physical offset. -/
def Accept (p n d z l u : ℕ) : Prop :=
  let v := stencil (baseLo p n d) (baseHi p n d) z
  let w := stencil (baseHi p n d) (baseLo p n d) z
  v.Positive ∧ w.Positive ∧ l * v.plus ≤ 48 * v.den + l * v.minus ∧
    48 * w.den + u * w.minus ≤ u * w.plus

instance (p n d z l u : ℕ) : Decidable (Accept p n d z l u) := by
  unfold Accept
  infer_instance

variable {p n d z l u : ℕ} {e x : ℝ}

private theorem inverse_bounds (hp : 0 < p) (hd : 0 < d)
    (hx : |x| = (z : ℝ) * ((n : ℝ) / d)) (h : 0 < baseLo p n d z) :
    (p : ℝ) / baseHi p n d z ≤ inversePhi x ∧ inversePhi x ≤ (p : ℝ) / baseLo p n d z := by
  have he : |x| = (↑(n * z : ℕ) : ℝ) / d := by rw [hx, Nat.cast_mul]; ring
  obtain ⟨hl, hh⟩ := Dyadic.density_abs_spec hp hd he
  have hpos : 0 < (baseLo p n d z : ℝ) / p := by positivity
  have hu := one_div_le_one_div_of_le hpos hl
  have hv := one_div_le_one_div_of_le (gaussianPDFReal_pos _ _ _ one_ne_zero) hh
  simpa only [one_div, inv_div, inversePhi, baseLo, baseHi] using And.intro hv hu

/-- The factor 48 clears the denominator in the fourth-difference correction. -/
theorem reciprocal (e x : ℝ) :
    48 / rho e x = 54 * inversePhi x + inversePhi (x - 2 * e) +
      inversePhi (x + 2 * e) - 4 * inversePhi (x - e) - 4 * inversePhi (x + e) := by
  rw [rho, div_inv_eq_mul, fourth]
  ring

private theorem abs_left (z j : ℕ) (he : 0 ≤ e) :
    |(z : ℝ) * e - j * e| = (Inputs.gap z j : ℝ) * e := by
  rw [← sub_mul, abs_mul, abs_of_nonneg he, Inputs.gap_cast]

private theorem abs_right (z j : ℕ) (he : 0 ≤ e) :
    |(z : ℝ) * e + j * e| = ((z + j : ℕ) : ℝ) * e := by
  rw [Nat.cast_add, add_mul, abs_of_nonneg (by positivity)]

/-- Soundness of the directed five-point enclosure. The neighbors of zero
are reflected using their absolute values. -/
theorem accept_spec (hp : 0 < p) (hd : 0 < d) (h : Accept p n d z l u) :
    (l : ℝ) / p ≤ rho ((n : ℝ) / d) (z * ((n : ℝ) / d)) ∧
      rho ((n : ℝ) / d) (z * ((n : ℝ) / d)) ≤ (u : ℝ) / p := by
  let e := (n : ℝ) / d
  let x := z * e
  let v := stencil (baseLo p n d) (baseHi p n d) z
  let w := stencil (baseHi p n d) (baseLo p n d) z
  obtain ⟨hv, hw, hl, hu⟩ := h
  have he : 0 ≤ e := by unfold e; positivity
  have hx : 0 ≤ x := mul_nonneg (Nat.cast_nonneg _) he
  have h₀ := inverse_bounds (n := n) (z := z) hp hd (abs_of_nonneg hx) hv.1
  have h₁ := inverse_bounds hp hd (abs_left z 2 he) hv.2.1
  have h₂ := inverse_bounds hp hd (abs_right z 2 he) hv.2.2.1
  have h₃ := inverse_bounds hp hd (abs_left z 1 he) hw.2.2.2.1
  have h₄ := inverse_bounds hp hd (abs_right z 1 he) hw.2.2.2.2
  simp only [Nat.cast_ofNat, Nat.cast_one, one_mul] at h₁ h₂ h₃ h₄
  have hc : w.value p ≤ 48 / rho e x ∧ 48 / rho e x ≤ v.value p := by
    rw [reciprocal]
    unfold Five.value
    simp only [v, w, stencil]
    dsimp only [x, e] at h₀ h₁ h₂ h₃ h₄ ⊢
    constructor
    · linarith only [h₀.1, h₁.1, h₂.1, h₃.2, h₄.2]
    · linarith only [h₀.2, h₁.2, h₂.2, h₃.1, h₄.1]
  have hleft := (mul_le_mul_of_nonneg_left hc.2 (Nat.cast_nonneg l)).trans
    (v.upper_test p hv hl)
  have hright := (w.lower_test p hw hu).trans
    (mul_le_mul_of_nonneg_left hc.1 (Nat.cast_nonneg u))
  have hr := rho_pos e x
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  rw [← mul_div_assoc, div_le_iff₀ hr] at hleft
  rw [← mul_div_assoc, le_div_iff₀ hr] at hright
  change (l : ℝ) / p ≤ rho e x ∧ rho e x ≤ (u : ℝ) / p
  rw [div_le_iff₀ hp', le_div_iff₀ hp']
  constructor <;> linarith only [hleft, hright]

end Frontier.Benchmark.Quartic
