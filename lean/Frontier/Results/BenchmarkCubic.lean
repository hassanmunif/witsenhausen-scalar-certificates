/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.BenchmarkGrid
public import Frontier.Results.BenchmarkContinuous
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A cubic lower envelope for all Gaussian source translates

For each offset within a source cell, four nonnegative Bernstein weights
combine two exact rational source rows and their reflections. Translation
changes the prior alone. The weighted average integrates to a fixed linear
combination of the two lower bounds.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Witsenhausen Finset Real

namespace Frontier.Benchmark.Generic.Grid

noncomputable section

/-- A one-sided polynomial approximation valid on both sides of zero.
Multiplying by the reciprocal exponential gives a function maximized at zero. -/
theorem cubic_le_exp (x : ℝ) : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ exp x := by
  let f (z : ℝ) := (1 + z + z ^ 2 / 2 + z ^ 3 / 6) * exp (-z)
  have hd (z : ℝ) : HasDerivAt f (-z ^ 3 * exp (-z) / 6) z := by
    have hc := (((hasDerivAt_id' z).const_add (1 : ℝ)).add
      ((hasDerivAt_pow 2 z).div_const 2)).add ((hasDerivAt_pow 3 z).div_const 6)
    convert hc.mul ((hasDerivAt_id' z).neg.exp) using 1
    norm_num
    ring
  have hm : IsMaxOn f Set.univ 0 := by
    have hdiff : Differentiable ℝ f := fun z ↦ (hd z).differentiableAt
    refine isMaxOn_univ_of_deriv (hd 0).continuousAt hdiff.differentiableOn
      hdiff.differentiableOn ?_ ?_
    · intro z hz
      have hs : 0 ≤ -z := neg_nonneg.mpr (Set.mem_Iio.mp hz).le
      rw [(hd z).deriv, show -z ^ 3 = (-z) ^ 3 by ring]
      positivity
    · intro z hz
      have hs := (Set.mem_Ioi.mp hz).le
      rw [(hd z).deriv, neg_mul, neg_div]
      exact neg_nonpos.mpr (by positivity)
  have h : f x ≤ f 0 := hm (Set.mem_univ x)
  simp only [f, exp_zero, add_zero, zero_pow (by decide : 2 ≠ 0),
    zero_pow (by decide : 3 ≠ 0), zero_div, div_one, exp_neg, ← div_eq_mul_inv] at h
  exact (div_le_one (exp_pos x)).mp h

/-- Convex combination in the cubic Bernstein basis. -/
def blend (u a b c e : ℝ) : ℝ :=
  (1 - u) ^ 3 * a + 3 * u * (1 - u) ^ 2 * b +
    3 * u ^ 2 * (1 - u) * c + u ^ 3 * e

theorem blend_mono {u a b c e a' b' c' e' : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') (he : e ≤ e') :
    blend u a b c e ≤ blend u a' b' c' e' := by
  have h₀ := hu.1
  have h₁ := sub_nonneg.mpr hu.2
  unfold blend
  exact add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left ha (by positivity))
    (mul_le_mul_of_nonneg_left hb (by positivity)))
    (mul_le_mul_of_nonneg_left hc (by positivity)))
    (mul_le_mul_of_nonneg_left he (by positivity))

theorem blend_exp (u v : ℝ) :
    blend u (tilt 0 v) (tilt 1 v) (tilt 1 (-v)) (tilt 0 (-v)) ≤ exp (v * (1 - 2 * u)) := by
  refine le_trans (le_of_eq ?_) (cubic_le_exp _)
  norm_num [tilt, blend]
  ring

variable (G : Grid)

/-- Normalized position of a shift inside a cell. -/
def unitShift (z : ℝ) : ℝ := (z + G.d / 2) / G.d

/-- Common factor of the four weights. -/
def attenuation (z : ℝ) : ℝ := 1 / (5 * 2.506629) * (1 - z ^ 2 / 50)

/-- Convex interpolation of the exact priors and their reflected rows. -/
def mix (z : ℝ) (i : ℕ) : ℝ :=
  blend (G.unitShift z) (G.prior 0 i) (G.prior 1 i)
    (G.prior 1 (G.n - 1 - i)) (G.prior 0 (G.n - 1 - i))

/-- Polynomial on the source cell for arbitrary lower bounds on the two rows. -/
def profile (V : ℕ → ℝ) (z : ℝ) : ℝ :=
  attenuation z * blend (G.unitShift z) (V 0) (V 1) (V 1) (V 0)

/-- Exact integral of the two pairs of Bernstein weights against arbitrary row bounds. -/
def combine (V : ℕ → ℝ) : ℝ :=
  G.d / (5 * 2.506629) *
    ((1 - 7 * (G.d / 2) ^ 2 / 750) / 2 * V 0 +
      (1 - (G.d / 2) ^ 2 / 250) / 2 * V 1)

/-- The continuous minorant to integrate over one whole source cell. -/
def envelope (z : ℝ) : ℝ := G.profile G.rowLower z

variable {G} {z : ℝ} {i : ℕ}

theorem x_reflect (hi : i < G.n) : G.x (G.n - 1 - i) = -G.x i := by
  unfold x
  have hn : i ≤ 2 * G.half := by unfold n at hi; omega
  rw [n, Nat.add_sub_cancel, Nat.cast_sub hn, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem Spec.unitShift_mem (H : G.Spec) (hz : z ∈ Set.Icc (-(G.d / 2)) (G.d / 2)) :
    G.unitShift z ∈ Set.Icc (0 : ℝ) 1 := by
  unfold unitShift
  exact ⟨div_nonneg (by linarith only [hz.1]) H.d_pos.le,
    (div_le_one H.d_pos).mpr (by linarith only [hz.2])⟩

theorem Spec.attenuation_nonneg (H : G.Spec) (hz : z ∈ Set.Icc (-(G.d / 2)) (G.d / 2)) :
    0 ≤ attenuation z := by
  have hz' : z ^ 2 ≤ (G.d / 2) ^ 2 := sq_le_sq.mpr
    ((abs_le.mpr hz).trans (le_abs_self _))
  exact mul_nonneg (by norm_num) (by linarith only [hz', H.d_sq])

theorem Spec.mix_le (H : G.Spec) (C : G.Cubic)
    (hz : z ∈ Set.Icc (-(G.d / 2)) (G.d / 2)) (hi : i < G.n) :
    G.mix z i ≤ exp (-(G.x i) ^ 2 / 50) * exp (-(G.x i * z) / 25) := by
  have hr : G.n - 1 - i < G.n := by omega
  have hr₀ := C 0 (by decide) _ hr
  have hr₁ := C 1 (by decide) _ hr
  rw [x_reflect hi, neg_sq, neg_mul, neg_div] at hr₀ hr₁
  refine (blend_mono (H.unitShift_mem hz) (C 0 (by decide) i hi)
    (C 1 (by decide) i hi) hr₁ hr₀).trans ?_
  have he : G.x i * G.d / 50 * (1 - 2 * G.unitShift z) = -(G.x i * z) / 25 := by
    have hd := H.d_pos
    unfold unitShift
    field_simp
    ring
  have hb := mul_le_mul_of_nonneg_left (blend_exp (G.unitShift z) (G.x i * G.d / 50))
    (exp_pos (-(G.x i) ^ 2 / 50)).le
  rw [he] at hb
  refine le_trans (le_of_eq ?_) hb
  unfold blend
  ring_nf

/-- The envelope is pointwise below the true density, even at the boundary. -/
theorem Spec.density_le (H : G.Spec) (C : G.Cubic)
    (hz : z ∈ Set.Icc (-(G.d / 2)) (G.d / 2)) (hi : i < G.n) :
    attenuation z * G.mix z i ≤ gaussianPDFReal 0 25 (G.x i + z) := by
  refine (mul_le_mul_of_nonneg_left (H.mix_le C hz hi) (H.attenuation_nonneg hz)).trans ?_
  refine le_trans ?_ (Inputs.source_ineq _)
  have he : 1 - z ^ 2 / 50 ≤ exp (-z ^ 2 / 50) := by linarith only [add_one_le_exp (-z ^ 2 / 50)]
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 1 / (5 * 2.506629)))
    (by positivity : 0 ≤ exp (-(G.x i) ^ 2 / 50) * exp (-(G.x i * z) / 25))) ?_
  rw [mul_assoc, ← exp_add, ← exp_add]
  exact le_of_eq (by ring_nf)

/-- The integrated comparison function is polynomial in the shift. -/
theorem profile_continuous (G : Grid) (V : ℕ → ℝ) : Continuous (G.profile V) := by
  unfold profile attenuation blend unitShift
  fun_prop

theorem envelope_continuous (G : Grid) : Continuous G.envelope :=
  G.profile_continuous G.rowLower

private theorem primitive (A B c z : ℝ) :
    HasDerivAt (fun x : ℝ ↦ c * (A * x + (B - A / 50) * x ^ 3 / 3 - B / 50 * x ^ 5 / 5))
      (c * (1 - z ^ 2 / 50) * (A + B * z ^ 2)) z := by
  convert ((((hasDerivAt_id' z).const_mul A).add
    (((hasDerivAt_pow 3 z).const_mul (B - A / 50)).div_const 3)).sub
    (((hasDerivAt_pow 5 z).const_mul (B / 50)).div_const 5)).const_mul c using 1
  norm_num
  ring

private theorem even_blend (a b z d : ℝ) (hd : 0 < d) :
    blend ((z + d / 2) / d) a b b a = (a + 3 * b) / 4 + 3 * (a - b) / d ^ 2 * z ^ 2 := by
  unfold blend
  field_simp
  ring

/-- Integrating the two Bernstein pairs gives the advertised rational factors. -/
theorem Spec.profile_integral (H : G.Spec) (V : ℕ → ℝ) :
    (∫ z in -(G.d / 2)..(G.d / 2), G.profile V z) = G.combine V := by
  let A := (V 0 + 3 * V 1) / 4
  let B := 3 * (V 0 - V 1) / G.d ^ 2
  let c : ℝ := 1 / (5 * 2.506629)
  let J (x : ℝ) := c * (A * x + (B - A / 50) * x ^ 3 / 3 - B / 50 * x ^ 5 / 5)
  have he (z : ℝ) : HasDerivAt J (G.profile V z) z := by
    rw [profile, unitShift, even_blend _ _ _ _ H.d_pos]
    exact primitive A B c z
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ he z)
    ((profile_continuous G V).intervalIntegrable _ _)]
  have hd := H.d_pos
  dsimp only [J, A, B, c, combine]
  field_simp
  ring

/-- Specialization to the elementary lattice comparison. -/
theorem Spec.envelope_integral (H : G.Spec) :
    (∫ z in -(G.d / 2)..(G.d / 2), G.envelope z) = G.bound :=
  H.profile_integral G.rowLower

end

end Frontier.Benchmark.Generic.Grid
