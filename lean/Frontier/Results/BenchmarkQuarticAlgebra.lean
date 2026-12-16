/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Convex.Deriv

/-!
# Quadratic interpolation on an exponential weight

Interpolate a finitely supported sequence on the cells around the integers.
After pairing opposite displacements, the squared norm grows by a term of
fourth order in the logarithmic weight spacing.
-/

@[expose] public section

open Finset Real

namespace Frontier.Benchmark.Quartic

noncomputable section

/-- All the cells hit by a quadratic interpolant supported at the knots in `J`. -/
def pad (J : Finset ℤ) : Finset ℤ :=
  J.biUnion fun i ↦ {i - 1, i, i + 1}

/-- Three-point interpolation, with the local variable measured in mesh steps. -/
def interp (v : ℤ → ℝ) (k : ℤ) (t : ℝ) : ℝ :=
  t * (t - 1) / 2 * v (k - 1) + (1 - t ^ 2) * v k + t * (t + 1) / 2 * v (k + 1)

variable {J : Finset ℤ} {v : ℤ → ℝ}

private lemma sum_shift (hv : ∀ k ∉ J, v k = 0) {a : ℤ} (ha : -1 ≤ a) (hb : a ≤ 1) :
    ∑ k ∈ pad J, v (k + a) = ∑ k ∈ J, v k := by
  let f := fun k : ℤ ↦ k + a
  have sub : J ⊆ (pad J).image f := by
    intro k hk
    refine mem_image.mpr ⟨k - a, mem_biUnion.mpr ⟨k, hk, ?_⟩, by dsimp [f]; omega⟩
    simp only [mem_insert, mem_singleton]
    omega
  have hi : Set.InjOn f (pad J) := fun _ _ _ _ h ↦ add_right_cancel h
  exact (sum_image hi).symm.trans (sum_subset sub (fun k _ hk ↦ hv k hk)).symm

/-- Every input value has total coefficient one across the enlarged set of cells. -/
theorem sum_interp (hv : ∀ k ∉ J, v k = 0) (t : ℝ) :
    ∑ k ∈ pad J, interp v k t = ∑ k ∈ J, v k := by
  have hm := sum_shift hv (a := -1) (by decide) (by decide)
  have hz := sum_shift hv (a := 0) (by decide) (by decide)
  have hp := sum_shift hv (a := 1) (by decide) (by decide)
  simp only [add_zero] at hz
  simp only [interp, sum_add_distrib, ← mul_sum, sub_eq_add_neg, hm, hp, hz]
  ring

private def second (v : ℤ → ℝ) (k : ℤ) := v (k - 1) - 2 * v k + v (k + 1)

private def energy (J : Finset ℤ) (v : ℤ → ℝ) := ∑ k ∈ pad J, v k ^ 2

private def mixed (J : Finset ℤ) (v : ℤ → ℝ) := ∑ k ∈ pad J, v k * second v k

private def bend (J : Finset ℤ) (v : ℤ → ℝ) := ∑ k ∈ pad J, second v k ^ 2

private lemma tri_point (a b c l m r : ℝ) :
    (a * l + b * m + c * r) ^ 2 =
      (a + b + c) ^ 2 * m ^ 2 +
      (a * b + b * c + 4 * a * c) * (m * (l - 2 * m + r)) +
      a * c * (l - 2 * m + r) ^ 2 +
      (a ^ 2 - a * c) * (l ^ 2 - m ^ 2) + (c ^ 2 - a * c) * (r ^ 2 - m ^ 2) +
      (a - c) * b * (l * m - m * r) := by
  ring

private lemma tri_sum (hv : ∀ k ∉ J, v k = 0) (a b c : ℝ) :
    ∑ k ∈ pad J, (a * v (k - 1) + b * v k + c * v (k + 1)) ^ 2 =
      (a + b + c) ^ 2 * energy J v +
      (a * b + b * c + 4 * a * c) * mixed J v + a * c * bend J v := by
  have hs (k : ℤ) (hk : k ∉ J) : v k ^ 2 = 0 := by simp [hv k hk]
  have hc (k : ℤ) (hk : k ∉ J) : v k * v (k + 1) = 0 := by simp [hv k hk]
  have hm := sum_shift hs (a := -1) (by decide) (by decide)
  have hz := sum_shift hs (a := 0) (by decide) (by decide)
  have hp := sum_shift hs (a := 1) (by decide) (by decide)
  have he := sum_shift hc (a := -1) (by decide) (by decide)
  have hf := sum_shift hc (a := 0) (by decide) (by decide)
  simp only [add_zero] at hz hf
  simp only [show ∀ k : ℤ, k + -1 = k - 1 from fun _ ↦ rfl, sub_add_cancel] at hm he
  simp only [energy, mixed, bend, second, tri_point, sum_add_distrib, ← mul_sum,
    sum_sub_distrib, hm, hz, hp, he, hf]
  ring

private def twist (v : ℤ → ℝ) (u : ℝ) (k : ℤ) := exp (k * u) * v k

private def weighted (J : Finset ℤ) (v : ℤ → ℝ) (u t : ℝ) :=
  ∑ k ∈ pad J, exp (2 * ((k : ℝ) + t) * u) * interp v k t ^ 2

private lemma twist_point (v : ℤ → ℝ) (u t : ℝ) (k : ℤ) :
    exp (2 * ((k : ℝ) + t) * u) * interp v k t ^ 2 =
      exp (2 * t * u) *
        (t * (t - 1) / 2 * exp u * twist v u (k - 1) + (1 - t ^ 2) * twist v u k +
          t * (t + 1) / 2 * exp (-u) * twist v u (k + 1)) ^ 2 := by
  have hm : exp u * twist v u (k - 1) = exp (k * u) * v (k - 1) := by
    rw [twist, ← mul_assoc, ← exp_add, Int.cast_sub, Int.cast_one]
    congr 2
    ring
  have hp : exp (-u) * twist v u (k + 1) = exp (k * u) * v (k + 1) := by
    rw [twist, ← mul_assoc, ← exp_add, Int.cast_add, Int.cast_one]
    congr 2
    ring
  rw [mul_assoc (t * (t - 1) / 2), mul_assoc (t * (t + 1) / 2), hm, hp,
    show 2 * ((k : ℝ) + t) * u = 2 * t * u + (k * u + k * u) by ring,
    exp_add, exp_add, twist, interp]
  ring

private lemma one_side (hv : ∀ k ∉ J, v k = 0) (u t : ℝ) :
    weighted J v u t = exp (2 * t * u) *
      ((1 + t ^ 2 * (cosh u - 1) - t * sinh u) ^ 2 * energy J (twist v u) +
        t * (1 - t ^ 2) * (t * (cosh u - 1) - sinh u) * mixed J (twist v u) -
        t ^ 2 * (1 - t ^ 2) / 4 * bend J (twist v u)) := by
  have hs (k : ℤ) (hk : k ∉ J) : twist v u k = 0 := by simp [twist, hv k hk]
  simp only [weighted, twist_point, ← mul_sum]
  rw [tri_sum hs]
  have h : exp u * exp (-u) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  let a := t * (t - 1) / 2 * exp u
  let c := t * (t + 1) / 2 * exp (-u)
  have hac : a * c = -(t ^ 2 * (1 - t ^ 2) / 4) := by
    unfold a c
    rw [mul_mul_mul_comm, h]
    ring
  have hs' : a + c = t ^ 2 * cosh u - t * sinh u := by
    unfold a c
    rw [Real.cosh_eq, Real.sinh_eq]
    ring
  have he : a + (1 - t ^ 2) + c = 1 + t ^ 2 * (cosh u - 1) - t * sinh u := by
    linarith only [hs']
  have hb : a * (1 - t ^ 2) + (1 - t ^ 2) * c + 4 * a * c =
      t * (1 - t ^ 2) * (t * (cosh u - 1) - sinh u) := by
    rw [show a * (1 - t ^ 2) + (1 - t ^ 2) * c = (1 - t ^ 2) * (a + c) by ring,
      hs', mul_assoc 4, hac]
    ring
  rw [he, hb, hac, neg_mul, ← sub_eq_add_neg]

private lemma convex_sinh : ConvexOn ℝ (Set.Ici 0) sinh := by
  refine convexOn_of_deriv2_nonneg' (convex_Ici _) Real.differentiable_sinh.differentiableOn
    ?_ (fun y hy ↦ ?_)
  · rw [Real.deriv_sinh]
    exact Real.differentiable_cosh.differentiableOn
  · rw [Function.iterate_succ_apply, Function.iterate_one, Real.deriv_sinh, Real.deriv_cosh]
    exact Real.sinh_nonneg_iff.mpr hy

private lemma sinh_scale {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (u : ℝ) :
    |sinh (t * u)| ≤ t * |sinh u| := by
  have hp := convex_sinh.2 (abs_nonneg u) (le_refl 0) ht (sub_nonneg.mpr ht')
    (by ring : t + (1 - t) = 1)
  rw [Real.abs_sinh, Real.abs_sinh, abs_mul, abs_of_nonneg ht]
  simpa only [smul_eq_mul, mul_zero, add_zero, Real.sinh_zero] using hp

/-- Tangent inequality for positive shifts, used also for the Gaussian score. -/
theorem sinh_tangent {u : ℝ} (hu : 0 ≤ u) : sinh u ≤ u * cosh u := by
  rcases hu.eq_or_lt with h | h
  · simp [← h]
  · have hs := convex_sinh.slope_le_of_hasDerivAt (le_refl 0) hu h (Real.hasDerivAt_sinh u)
    rwa [slope_def_field, Real.sinh_zero, sub_zero, sub_zero, div_le_iff₀ h, mul_comm] at hs

private lemma pair_cross {t : ℝ} (ht : 0 ≤ t) (u : ℝ) :
    2 * t * sinh u ^ 2 ≤ sinh u * sinh (2 * t * u) * cosh u := by
  have bound (z : ℝ) (hz : 0 ≤ z) :
      2 * t * sinh z ^ 2 ≤ sinh z * sinh (2 * t * z) * cosh z := by
    have hc := Real.cosh_pos z
    have hs := Real.sinh_nonneg_iff.mpr hz
    have ht' := Real.self_le_sinh_iff.mpr (by positivity : 0 ≤ 2 * t * z)
    calc
      _ = 2 * t * sinh z * sinh z := by ring
      _ ≤ 2 * t * sinh z * (z * cosh z) := by gcongr; exact sinh_tangent hz
      _ = sinh z * (2 * t * z) * cosh z := by ring
      _ ≤ _ := by gcongr
  rcases le_total 0 u with hu | hu
  · exact bound u hu
  · have hs := bound (-u) (neg_nonneg.mpr hu)
    rwa [mul_neg, Real.sinh_neg, Real.sinh_neg, neg_sq, neg_mul_neg, Real.cosh_neg] at hs

private def avgCoeff (u t : ℝ) :=
  cosh (2 * t * u) * ((1 + t ^ 2 * (cosh u - 1)) ^ 2 + t ^ 2 * sinh u ^ 2) -
    2 * t * sinh u * sinh (2 * t * u) * (1 + t ^ 2 * (cosh u - 1))

private def diffCoeff (u t : ℝ) :=
  sinh u * sinh (2 * t * u) - t * (cosh u - 1) * cosh (2 * t * u)

private lemma complete_coeff (u t : ℝ) :
    avgCoeff u t + (1 - t ^ 2) * diffCoeff u t ^ 2 / cosh (2 * t * u) =
      cosh (2 * t * u) * (1 + 2 * t ^ 2 * sinh u ^ 2) -
        2 * t * (sinh u * sinh (2 * t * u) * cosh u) +
        (1 - t ^ 2) * sinh u ^ 2 * sinh (2 * t * u) ^ 2 / cosh (2 * t * u) := by
  have hc := Real.cosh_pos (2 * t * u)
  unfold avgCoeff diffCoeff
  field_simp
  linear_combination t ^ 2 * cosh (2 * t * u) ^ 2 * Real.cosh_sq u

private lemma coeff_le {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) (u : ℝ) :
    avgCoeff u t + (1 - t ^ 2) * diffCoeff u t ^ 2 / cosh (2 * t * u) ≤
      1 + 4 * t ^ 2 * sinh u ^ 4 := by
  have hu : sinh (2 * t * u) ^ 2 ≤ 4 * t ^ 2 * sinh u ^ 2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) (sinh_scale (t := 2 * t)
      (by positivity) (by linarith) u) 2
    rw [sq_abs, mul_pow, sq_abs] at hh
    exact hh.trans_eq (by ring)
  have hc : cosh (2 * t * u) ≤ 1 + 2 * t ^ 2 * sinh u ^ 2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) (sinh_scale ht (by linarith) u) 2
    rw [sq_abs, mul_pow, sq_abs] at hh
    rw [mul_assoc, Real.cosh_two_mul, Real.cosh_sq]
    linarith only [hh]
  have hb : 0 ≤ 1 - t ^ 2 := by nlinarith
  rw [complete_coeff]
  calc
    _ ≤ (1 + 2 * t ^ 2 * sinh u ^ 2) * (1 + 2 * t ^ 2 * sinh u ^ 2) -
          2 * t * (2 * t * sinh u ^ 2) +
          (1 - t ^ 2) * sinh u ^ 2 * (4 * t ^ 2 * sinh u ^ 2) / 1 := by
      exact add_le_add (sub_le_sub
        (mul_le_mul_of_nonneg_right hc (by positivity))
        (mul_le_mul_of_nonneg_left (pair_cross ht u) (by positivity)))
        (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hu (by positivity))
          zero_lt_one (Real.one_le_cosh _))
    _ = _ := by ring

private lemma complete_square (J : Finset ℤ) (f : ℤ → ℝ) (t X T : ℝ)
    (ht : 0 ≤ 1 - t ^ 2) (hT : 0 < T) :
    -t * (1 - t ^ 2) * X * mixed J f -
        t ^ 2 * (1 - t ^ 2) * T / 4 * bend J f ≤
      (1 - t ^ 2) * X ^ 2 / T * energy J f := by
  unfold mixed bend energy
  rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun k _ ↦ ?_
  have h := mul_nonneg ht (sq_nonneg (X * f k + t * T / 2 * second f k))
  field_simp
  linarith only [h]

private lemma pair_eq (u t A B D : ℝ) :
    (exp (2 * t * u) * ((1 + t ^ 2 * (cosh u - 1) - t * sinh u) ^ 2 * A +
       t * (1 - t ^ 2) * (t * (cosh u - 1) - sinh u) * B -
       t ^ 2 * (1 - t ^ 2) / 4 * D) +
     exp (2 * -t * u) * ((1 + (-t) ^ 2 * (cosh u - 1) - -t * sinh u) ^ 2 * A +
       -t * (1 - (-t) ^ 2) * (-t * (cosh u - 1) - sinh u) * B -
       (-t) ^ 2 * (1 - (-t) ^ 2) / 4 * D)) / 2 =
    avgCoeff u t * A + (-t * (1 - t ^ 2) * diffCoeff u t * B -
      t ^ 2 * (1 - t ^ 2) * cosh (2 * t * u) / 4 * D) := by
  rw [show 2 * -t * u = -(2 * t * u) by ring, ← Real.cosh_add_sinh, ← Real.cosh_sub_sinh]
  unfold avgCoeff diffCoeff
  ring

/-- A paired squared interpolation estimate for every real exponential weight. -/
theorem weighted_square (hv : ∀ k ∉ J, v k = 0)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) (u : ℝ) :
    ((∑ k ∈ pad J, exp (2 * ((k : ℝ) + t) * u) * interp v k t ^ 2) +
      (∑ k ∈ pad J, exp (2 * ((k : ℝ) + -t) * u) * interp v k (-t) ^ 2)) / 2 ≤
      (1 + 4 * t ^ 2 * sinh u ^ 4) * ∑ k ∈ J, exp (2 * (k : ℝ) * u) * v k ^ 2 := by
  have he : energy J (twist v u) = ∑ k ∈ J, exp (2 * (k : ℝ) * u) * v k ^ 2 := by
    have hs (k : ℤ) (hk : k ∉ J) : twist v u k ^ 2 = 0 := by simp [twist, hv k hk]
    have hz := sum_shift hs (a := 0) (by decide) (by decide)
    simp only [add_zero] at hz
    refine hz.trans (sum_congr rfl fun k _ ↦ ?_)
    rw [twist, mul_pow, mul_assoc, two_mul, exp_add, sq]
  change (weighted J v u t + weighted J v u (-t)) / 2 ≤ _
  rw [one_side hv, one_side hv, pair_eq, ← he]
  have hb : 0 ≤ 1 - t ^ 2 := by nlinarith
  have hc := complete_square J (twist v u) t (diffCoeff u t) _
    hb (Real.cosh_pos (2 * t * u))
  refine (add_le_add le_rfl hc).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (coeff_le ht ht' u)
    (sum_nonneg fun _ _ ↦ sq_nonneg _)

end

end Frontier.Benchmark.Quartic
