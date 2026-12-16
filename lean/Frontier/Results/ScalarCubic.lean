/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.ScalarRows
public import Frontier.Results.BenchmarkCubic

/-!
# A cubic Gaussian prior for general scalar rows

Two finite coefficient comparisons suffice on a symmetric row. Reflecting the
row supplies the other two coefficients in the cubic Bernstein basis. The
resulting polynomial in the source shift integrates exactly, for arbitrary
positive control prices and source standard deviations.
-/

public section

open MeasureTheory ProbabilityTheory Witsenhausen Finset Real
open Frontier.Benchmark.Generic Frontier.Benchmark.Dyadic

namespace Paper5

noncomputable section

namespace CubicPrior

variable {k σ d z : ℝ} {a i : ℕ}

private theorem reverse_point (hi : i < 2 * a + 1) :
    (((2 * a + 1 - 1 - i : ℕ) : ℝ) - a) * d = -(((i : ℝ) - a) * d) := by
  have hn : i ≤ 2 * a := by omega
  rw [Nat.add_sub_cancel, Nat.cast_sub hn, Nat.cast_mul, Nat.cast_ofNat]
  ring

private def reflect (g : ℝ → ℝ) (y : ℝ) := -g (-y)

private theorem reflect_risk (g : ℝ → ℝ) (u : ℝ) :
    gaussianCondRisk (reflect g) (-u) = gaussianCondRisk g u := by
  rw [gaussianCondRisk, gaussianCondRisk, integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_neg_eq_self]
  apply integral_congr_ae
  filter_upwards with z
  simp only [smul_eq_mul, gaussianPDFReal_zero_one_eq, neg_sq, reflect, neg_add, neg_neg]
  ring

private theorem reverse_row {w : ℕ → ℝ} {v : ℝ}
    (h : RowBound (2 * a + 1) (fun i ↦ ((i : ℝ) - a) * d) (fun i ↦ k ^ 2 * w i) w v) :
    RowBound (2 * a + 1) (fun i ↦ ((i : ℝ) - a) * d)
      (fun i ↦ k ^ 2 * w (2 * a + 1 - 1 - i)) (fun i ↦ w (2 * a + 1 - 1 - i)) v := by
  intro s hs g hg
  obtain ⟨hg, A, B, hA, hl⟩ := hg
  have hm : Monotone (reflect g) := fun _ _ he ↦ neg_le_neg (hg (neg_le_neg he))
  have hr (y : ℝ) : |reflect g y| ≤ A * |y| + B := by simpa [reflect] using hl (-y)
  have ht : MonotoneOn (fun i ↦ -s (2 * a + 1 - 1 - i)) (Set.Iio (2 * a + 1)) := by
    intro i hi j hj hij
    change j < 2 * a + 1 at hj
    exact neg_le_neg (hs (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega))
      (Nat.sub_le_sub_left hij _))
  refine (h _ ht _ ⟨hm, A, B, hA, hr⟩).trans_eq ?_
  rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [mem_range] at hi
  dsimp only
  rw [reverse_point hi, show 2 * a + 1 - 1 - (2 * a + 1 - 1 - i) = i by omega, reflect_risk]
  ring

private def common (σ z : ℝ) := 1 / (σ * 2.506629) * (1 - z ^ 2 / (2 * σ ^ 2))

private theorem common_nonneg (hσ : 0 < σ) (hr : d ^ 2 / 4 ≤ 2 * σ ^ 2)
    (hz : z ∈ Set.Icc (-(d / 2)) (d / 2)) : 0 ≤ common σ z := by
  have hz' : z ^ 2 ≤ (d / 2) ^ 2 := sq_le_sq.mpr
    ((abs_le.mpr hz).trans (le_abs_self _))
  unfold common
  exact mul_nonneg (by positivity)
    (sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith only [hz', hr])))

private theorem unit_mem (hd : 0 < d) (hz : z ∈ Set.Icc (-(d / 2)) (d / 2)) :
    (z + d / 2) / d ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (by linarith only [hz.1]) hd.le,
    (div_le_one hd).mpr (by linarith only [hz.2])⟩

private theorem source_le (hσ : 0 < σ) (y : ℝ) :
    1 / (σ * 2.506629) * exp (-y ^ 2 / (2 * σ ^ 2)) ≤ density σ y := by
  have hn : 1 / 2.506629 ≤ (√(2 * π))⁻¹ :=
    le_trans (by norm_num) Frontier.Benchmark.Dyadic.normalizer.1
  have hs : √(2 * π * σ ^ 2) = √(2 * π) * σ :=
    by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
  have h₁ := mul_le_mul_of_nonneg_right hn (exp_pos (-y ^ 2 / (2 * σ ^ 2))).le
  calc
    _ = (1 / 2.506629 * exp (-y ^ 2 / (2 * σ ^ 2))) / σ := by ring
    _ ≤ ((√(2 * π))⁻¹ * exp (-y ^ 2 / (2 * σ ^ 2))) / σ :=
      div_le_div_of_nonneg_right h₁ hσ.le
    _ = density σ y := by
      change _ = (√(2 * π * σ ^ 2))⁻¹ * exp (-(y - 0) ^ 2 / (2 * σ ^ 2))
      rw [hs, sub_zero]
      ring

private theorem mixed_point {x u z σ d a b c e : ℝ} (hσ : 0 < σ)
    (hd : 0 < d) (hr : d ^ 2 / 4 ≤ 2 * σ ^ 2)
    (hz : z ∈ Set.Icc (-(d / 2)) (d / 2)) (hu : u = (z + d / 2) / d)
    (ha : a ≤ exp (-x ^ 2 / (2 * σ ^ 2)) * Grid.tilt 0 (x * d / (2 * σ ^ 2)))
    (hb : b ≤ exp (-x ^ 2 / (2 * σ ^ 2)) * Grid.tilt 1 (x * d / (2 * σ ^ 2)))
    (hc : c ≤ exp (-x ^ 2 / (2 * σ ^ 2)) * Grid.tilt 1 (-(x * d / (2 * σ ^ 2))))
    (he : e ≤ exp (-x ^ 2 / (2 * σ ^ 2)) * Grid.tilt 0 (-(x * d / (2 * σ ^ 2)))) :
    common σ z * Grid.blend u a b c e ≤ density σ (x + z) := by
  subst u
  have hm : Grid.blend ((z + d / 2) / d) a b c e ≤
      exp (-x ^ 2 / (2 * σ ^ 2)) * exp (-(x * z) / σ ^ 2) := by
    refine (Grid.blend_mono (unit_mem hd hz) ha hb hc he).trans ?_
    have heq : x * d / (2 * σ ^ 2) * (1 - 2 * ((z + d / 2) / d)) = -(x * z) / σ ^ 2 := by
      field_simp
      ring
    have H := mul_le_mul_of_nonneg_left (Grid.blend_exp ((z + d / 2) / d)
      (x * d / (2 * σ ^ 2))) (exp_pos (-x ^ 2 / (2 * σ ^ 2))).le
    rw [heq] at H
    refine le_trans (le_of_eq ?_) H
    unfold Grid.blend
    ring_nf
  refine (mul_le_mul_of_nonneg_left hm (common_nonneg hσ hr hz)).trans ?_
  refine le_trans ?_ (source_le hσ _)
  have he' : 1 - z ^ 2 / (2 * σ ^ 2) ≤ exp (-z ^ 2 / (2 * σ ^ 2)) := by
    refine le_trans (le_of_eq ?_) (add_one_le_exp (-z ^ 2 / (2 * σ ^ 2)))
    ring
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ 1 / (σ * 2.506629)))
    (by positivity : 0 ≤ exp (-x ^ 2 / (2 * σ ^ 2)) * exp (-(x * z) / σ ^ 2))) ?_
  rw [mul_assoc, ← exp_add, ← exp_add]
  exact le_of_eq (by ring_nf)

private def coeff (u : ℝ) : ℕ → ℝ
  | 0 => (1 - u) ^ 3
  | 1 => 3 * u * (1 - u) ^ 2
  | 2 => 3 * u ^ 2 * (1 - u)
  | _ => u ^ 3

private lemma four (u : ℝ) (f : ℕ → ℝ) :
    ∑ j ∈ range 4, coeff u j * f j = Grid.blend u (f 0) (f 1) (f 2) (f 3) := by
  simp [sum_range_succ, coeff, Grid.blend]

private def profile (σ d : ℝ) (V : ℕ → ℝ) (z : ℝ) :=
  common σ z * Grid.blend ((z + d / 2) / d) (V 0) (V 1) (V 1) (V 0)

private theorem profile_continuous (σ d : ℝ) (V : ℕ → ℝ) :
    Continuous (profile σ d V) := by
  unfold profile common Grid.blend
  fun_prop

private theorem primitive (A B c q z : ℝ) :
    HasDerivAt (fun x : ℝ ↦ c * (A * x + (B - A / q) * x ^ 3 / 3 - B / q * x ^ 5 / 5))
      (c * (1 - z ^ 2 / q) * (A + B * z ^ 2)) z := by
  convert ((((hasDerivAt_id' z).const_mul A).add
    (((hasDerivAt_pow 3 z).const_mul (B - A / q)).div_const 3)).sub
    (((hasDerivAt_pow 5 z).const_mul (B / q)).div_const 5)).const_mul c using 1
  norm_num
  ring

private theorem even_blend (a b z d : ℝ) (hd : 0 < d) :
    Grid.blend ((z + d / 2) / d) a b b a =
      (a + 3 * b) / 4 + 3 * (a - b) / d ^ 2 * z ^ 2 := by
  unfold Grid.blend
  field_simp
  ring

private theorem profile_integral (hσ : 0 < σ) (hd : 0 < d) (V : ℕ → ℝ) :
    (∫ z in -(d / 2)..(d / 2), profile σ d V z) =
      d / (2 * σ * 2.506629) *
        ((1 - 7 * (d / 2) ^ 2 / (30 * σ ^ 2)) * V 0 +
          (1 - (d / 2) ^ 2 / (10 * σ ^ 2)) * V 1) := by
  let A := (V 0 + 3 * V 1) / 4
  let B := 3 * (V 0 - V 1) / d ^ 2
  let c : ℝ := 1 / (σ * 2.506629)
  let q := 2 * σ ^ 2
  let J (x : ℝ) := c * (A * x + (B - A / q) * x ^ 3 / 3 - B / q * x ^ 5 / 5)
  have he (z : ℝ) : HasDerivAt J (profile σ d V z) z := by
    rw [profile, even_blend _ _ _ _ hd]
    exact primitive A B c q z
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ he z)
    ((profile_continuous σ d V).intervalIntegrable _ _)]
  dsimp only [J, A, B, c, q]
  field_simp
  ring

end CubicPrior

open CubicPrior

/-- Two finite Gaussian prior comparisons on a symmetric row imply a lower bound
for the original scalar cost. Only the two rows and their finitely many
coefficients are required. The shift and its integral are handled here. -/
theorem cubic_lower {k σ d : ℝ} {a : ℕ} {w : ℕ → ℕ → ℝ} {V : ℕ → ℝ}
    (hk : 0 < k) (hσ : 0 < σ) (hd : 0 < d) (hr : d ^ 2 / 4 ≤ 2 * σ ^ 2)
    (hw : ∀ j < 2, ∀ i < 2 * a + 1, 0 ≤ w j i ∧
      w j i ≤ exp (-(((i : ℝ) - a) * d) ^ 2 / (2 * σ ^ 2)) *
        Grid.tilt j ((((i : ℝ) - a) * d) * d / (2 * σ ^ 2)))
    (h : ∀ j < 2, RowBound (2 * a + 1) (fun i ↦ ((i : ℝ) - a) * d)
      (fun i ↦ k ^ 2 * w j i) (w j) (V j)) :
    d / (2 * σ * 2.506629) *
        ((1 - 7 * (d / 2) ^ 2 / (30 * σ ^ 2)) * V 0 +
          (1 - (d / 2) ^ 2 / (10 * σ ^ 2)) * V 1) ≤ optimalCost k σ := by
  let W (j i : ℕ) := if j < 2 then w j i else w (3 - j) (2 * a + 1 - 1 - i)
  let v (j : ℕ) := if j < 2 then V j else V (3 - j)
  let θ (z : ℝ) (j : ℕ) := common σ z * coeff ((z + d / 2) / d) j
  have ht (j : ℕ) (hj : j ∈ range 4) :
      RowBound (2 * a + 1) (fun i ↦ ((i : ℝ) - a) * d)
        (fun i ↦ k ^ 2 * W j i) (W j) (v j) := by
    rw [mem_range] at hj
    by_cases h' : j < 2
    · simpa only [W, v, ite_eq_left h'] using h j h'
    · simpa only [W, v, ite_eq_right h'] using reverse_row (h (3 - j) (by omega))
  have eq (z : ℝ) (f : ℕ → ℝ) :
      ∑ j ∈ range 4, θ z j * f j =
        common σ z * Grid.blend ((z + d / 2) / d) (f 0) (f 1) (f 2) (f 3) := by
    simp only [θ, mul_assoc, ← mul_sum, four]
  have hv : (fun z ↦ ∑ j ∈ range 4, θ z j * v j) = profile σ d V := by
    funext z
    rw [eq]
    rfl
  have hp (z : ℝ) (hz : z ∈ Set.Icc (-(d / 2)) (d / 2))
      (j : ℕ) (_ : j ∈ range 4) : 0 ≤ θ z j := by
    apply mul_nonneg (common_nonneg hσ hr hz)
    have h₀ := (unit_mem hd hz).1
    have h₁ := sub_nonneg.mpr (unit_mem hd hz).2
    unfold coeff
    split <;> positivity
  have hb (z : ℝ) (hz : z ∈ Set.Icc (-(d / 2)) (d / 2)) (i : ℕ) (hi : i < 2 * a + 1) :
      ∑ j ∈ range 4, θ z j * W j i ≤ density σ (((i : ℝ) - a) * d + z) := by
    rw [eq z (fun j ↦ W j i)]
    have hi' : 2 * a + 1 - 1 - i < 2 * a + 1 := by omega
    have h₀ := (hw 0 (by decide) _ hi').2
    have h₁ := (hw 1 (by decide) _ hi').2
    rw [reverse_point hi, neg_sq, neg_mul,
      neg_div (2 * σ ^ 2) (((i : ℝ) - a) * d * d)] at h₀ h₁
    exact mixed_point hσ hd hr hz rfl (hw 0 (by decide) i hi).2
      (hw 1 (by decide) i hi).2 h₁ h₀
  have hc : Continuous (fun z ↦ ∑ j ∈ range 4, θ z j * v j) := by
    rw [hv]
    exact profile_continuous σ d V
  have ha (z : ℝ) (hz : z ∈ Set.Icc (-(d / 2)) (d / 2)) (i : ℕ) (hi : i < 2 * a + 1) :
      ∑ j ∈ range 4, θ z j * (k ^ 2 * W j i) ≤
        k ^ 2 * density σ (((i : ℝ) - a) * d + z) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hb z hz i hi) (sq_nonneg k))
    rw [mul_sum]
    exact sum_congr rfl fun j _ ↦ mul_left_comm _ _ _
  have hx := lower_of_rows (a := a) (n := 2 * a + 1) (C := fun j i ↦ k ^ 2 * W j i)
    (E := W) (V := v) (θ := θ) hk hσ hd ht hc hp ha hb
  rw [hv, profile_integral hσ hd] at hx
  exact hx

end

end Paper5
