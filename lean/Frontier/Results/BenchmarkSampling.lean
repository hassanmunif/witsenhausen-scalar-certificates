/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.BenchmarkDecoder
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Real quadrature bounds for finite Gaussian decoder risk

Pair observations at equal distances from a cell center. The harmonic mean
of the shifted densities has a quadratic minorant at every retained atom.
This permits the use of the loss of nearby levels on cells with no derivative bound
on the decoder. No control of the unobserved tails is required.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Real

namespace Frontier.Benchmark

noncomputable section

/-- Two positive weights yield a harmonic mean at the average residual. -/
theorem paired_squares {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y : ℝ) :
    2 * a * b / (a + b) * ((x + y) / 2) ^ 2 ≤ (a * x ^ 2 + b * y ^ 2) / 2 := by
  field_simp
  nlinarith only [sq_nonneg (a * x - b * y)]

private theorem density_cos (w x u : ℝ) :
    let a := w * gaussianPDFReal 0 1 (x + u)
    let b := w * gaussianPDFReal 0 1 (x - u)
    let t := w * gaussianPDFReal 0 1 x * exp (-(u ^ 2) / 2)
    a + b = 2 * t * cosh (x * u) ∧ a * b = t ^ 2 := by
  let t := w * gaussianPDFReal 0 1 x * exp (-(u ^ 2) / 2)
  have he (v : ℝ) : w * gaussianPDFReal 0 1 (x + v) =
      w * gaussianPDFReal 0 1 x * exp (-(v ^ 2) / 2) * exp (-(x * v)) := by
    simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_assoc, ← exp_add]
    congr 3
    ring
  have hp : w * gaussianPDFReal 0 1 (x + u) = t * exp (-(x * u)) := he _
  have hm : w * gaussianPDFReal 0 1 (x - u) = t * exp (x * u) := by
    simpa [t, sub_eq_add_neg] using he (-u)
  dsimp only
  rw [hp, hm, Real.cosh_eq]
  change _ = 2 * t * _ ∧ _ = t ^ 2
  constructor
  · ring
  · rw [mul_mul_mul_comm, ← exp_add, neg_add_cancel, exp_zero]
    ring

private theorem density_harmonic {w x D : ℝ} (hw : 0 < w) (hx : |x| ≤ D) (u : ℝ) :
    let a := w * gaussianPDFReal 0 1 (x + u)
    let b := w * gaussianPDFReal 0 1 (x - u)
    (1 - (1 + D ^ 2) * u ^ 2 / 2) * (w * gaussianPDFReal 0 1 x) ≤ 2 * a * b / (a + b) := by
  let P := w * gaussianPDFReal 0 1 x
  let t := P * exp (-(u ^ 2) / 2)
  have hp : 0 < P := mul_pos hw (gaussianPDFReal_pos _ _ _ one_ne_zero)
  have ht : 0 < t := mul_pos hp (exp_pos _)
  have hc := Real.cosh_pos (x * u)
  have hx' : x ^ 2 ≤ D ^ 2 := by simpa using pow_le_pow_left₀ (abs_nonneg x) hx 2
  have hb : cosh (x * u) ≤ exp (D ^ 2 * u ^ 2 / 2) :=
    (Real.cosh_le_exp_half_sq _).trans (exp_le_exp.mpr (by rw [mul_pow]; gcongr))
  obtain ⟨hs, hm⟩ := density_cos w x u
  dsimp only
  rw [mul_assoc 2, hs, hm]
  change _ * P ≤ 2 * t ^ 2 / (2 * t * cosh (x * u))
  calc
    _ ≤ exp (-(u ^ 2) / 2 - D ^ 2 * u ^ 2 / 2) * P := by
      apply mul_le_mul_of_nonneg_right _ hp.le
      linarith only [add_one_le_exp (-(u ^ 2) / 2 - D ^ 2 * u ^ 2 / 2)]
    _ = t / exp (D ^ 2 * u ^ 2 / 2) := by rw [exp_sub]; dsimp [t]; ring
    _ ≤ t / cosh (x * u) := div_le_div_of_nonneg_left ht.le hc hb
    _ = _ := by field_simp

variable {n : ℕ} {w s : ℕ → ℝ} {g : ℝ → ℝ} {A B D V y u e : ℝ}

/-- The paired loss of one decoder dominates the attenuated loss of the levels within
distance `D` of the midpoint. The decoder need not be continuous or monotone. -/
theorem paired_loss (hw : ∀ i < n, 0 < w i)
    (hV : ∀ a, V ≤ ∑ i ∈ range n with |y - s i| ≤ D, observation w s y i * (s i - a) ^ 2)
    (hu : 0 ≤ 1 - (1 + D ^ 2) * u ^ 2 / 2) (g : ℝ → ℝ) :
    2 * (1 - (1 + D ^ 2) * u ^ 2 / 2) * V ≤
      lossDensity n w s g (y + u) + lossDensity n w s g (y - u) := by
  let z := (g (y + u) + g (y - u)) / 2
  refine (mul_le_mul_of_nonneg_left (hV z) (mul_nonneg (by norm_num) hu)).trans ?_
  rw [mul_sum, sum_filter, lossDensity, lossDensity, ← sum_add_distrib]
  refine sum_le_sum fun i hi ↦ ?_
  have hi' := hw i (mem_range.mp hi)
  have hp (t : ℝ) : 0 < observation w s t i :=
    mul_pos hi' (gaussianPDFReal_pos _ _ _ one_ne_zero)
  split_ifs with hd
  · have hd := density_harmonic hi' hd u
    rw [show y - s i + u = y + u - s i by ring, show y - s i - u = y - u - s i by ring] at hd
    have h := paired_squares (hp (y + u)) (hp (y - u)) (s i - g (y + u)) (s i - g (y - u))
    rw [show (s i - g (y + u) + (s i - g (y - u))) / 2 = s i - z by dsimp [z]; ring] at h
    have h' := (mul_le_mul_of_nonneg_right hd (sq_nonneg (s i - z))).trans h
    unfold observation at h' ⊢
    linarith only [h']
  · exact add_nonneg (mul_nonneg (hp _).le (sq_nonneg _)) (mul_nonneg (hp _).le (sq_nonneg _))

private theorem symmetric_cell {L : ℝ → ℝ} (hi : Integrable L volume)
    (he : 0 < e) (hcell : ∀ u ∈ Set.Icc (0 : ℝ) (e / 2),
      2 * (1 - (1 + D ^ 2) * u ^ 2 / 2) * V ≤ L (y + u) + L (y - u)) :
    (1 - (1 + D ^ 2) * e ^ 2 / 24) * e * V ≤
      ∫ x in Set.Ioc (y - e / 2) (y + e / 2), L x := by
  let F (u : ℝ) := (2 * u - (1 + D ^ 2) * u ^ 3 / 3) * V
  have hd (x : ℝ) : HasDerivAt F (2 * (1 - (1 + D ^ 2) * x ^ 2 / 2) * V) x := by
    unfold F
    convert ((((hasDerivAt_id' x).const_mul 2).sub
      ((((hasDerivAt_id' x).pow 3).const_mul (1 + D ^ 2)).div_const 3)).mul_const V) using 1
    ring
  have hl : IntervalIntegrable (fun x ↦ 2 * (1 - (1 + D ^ 2) * x ^ 2 / 2) * V)
      volume 0 (e / 2) := (by fun_prop : Continuous
        (fun x : ℝ ↦ 2 * (1 - (1 + D ^ 2) * x ^ 2 / 2) * V)).intervalIntegrable _ _
  have hp : IntervalIntegrable (fun x ↦ L (y + x)) volume 0 (e / 2) := by
    simpa using (show IntervalIntegrable L volume y (y + e / 2) from
      hi.intervalIntegrable).comp_add_left y
  have hm : IntervalIntegrable (fun x ↦ L (y - x)) volume 0 (e / 2) := by
    simpa using (show IntervalIntegrable L volume y (y - e / 2) from
      hi.intervalIntegrable).comp_sub_left y
  have h := intervalIntegral.integral_mono_on (by positivity : 0 ≤ e / 2) hl (hp.add hm) hcell
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x) hl,
    intervalIntegral.integral_add hp hm, intervalIntegral.integral_comp_add_left,
    intervalIntegral.integral_comp_sub_left, add_zero, sub_zero, add_comm,
    intervalIntegral.integral_add_adjacent_intervals hi.intervalIntegrable
      hi.intervalIntegrable, intervalIntegral.integral_of_le (by linarith)] at h
  convert h using 1
  dsimp [F]
  ring

/-- The loss of the levels near one center is funded entirely by the decoder
loss on the half-open observation cell of width e around that center. -/
theorem sample_cell (hw : ∀ i < n, 0 < w i)
    (hV : ∀ a, V ≤ ∑ i ∈ range n with |y - s i| ≤ D, observation w s y i * (s i - a) ^ 2)
    (he : 0 < e) (hD : (1 + D ^ 2) * e ^ 2 ≤ 8) (hi : Integrable (lossDensity n w s g) volume) :
    (1 - (1 + D ^ 2) * e ^ 2 / 24) * e * V ≤
      ∫ x in Set.Ioc (y - e / 2) (y + e / 2), lossDensity n w s g x := by
  refine symmetric_cell hi he fun u hu ↦ paired_loss hw hV ?_ _
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.1 hu.2 2)
    (by positivity : 0 ≤ 1 + D ^ 2)
  linarith only [hh, hD]

private theorem cell_separation {r e : ℝ} (he : 0 < e) {z z' : ℤ} (hz : z < z') :
    r + z * e + e / 2 ≤ r + z' * e - e / 2 := by
  have hh : (z : ℝ) + 1 ≤ (z' : ℝ) := by exact_mod_cast (show z + 1 ≤ z' from hz)
  linarith only [mul_le_mul_of_nonneg_right hh he.le]

/-- Every sample on an arbitrarily translated lattice spends a disjoint cell.
The finite set of observations can be chosen after the signals are specified. At each
of them any lower bound on the loss of the levels within distance `D` is permitted. -/
theorem sampling_bound (hw : ∀ i < n, 0 < w i)
    (hg : Measurable g) (hA : 0 ≤ A) (hb : ∀ y, |g y| ≤ A * |y| + B)
    (he : 0 < e) (hD : (1 + D ^ 2) * e ^ 2 ≤ 8) (r : ℝ) (Z : Finset ℤ) (C : ℤ → ℝ)
    (hC : ∀ z ∈ Z, ∀ a, C z ≤ ∑ i ∈ range n with |r + z * e - s i| ≤ D,
      observation w s (r + z * e) i * (s i - a) ^ 2) :
    (1 - (1 + D ^ 2) * e ^ 2 / 24) * e * (∑ z ∈ Z, C z) ≤
      ∑ i ∈ range n, w i * gaussianCondRisk g (s i) := by
  obtain ⟨hi, hI⟩ := lossDensity_integral hg hA hb n w s
  let U := fun z : ℤ ↦ Set.Ioc (r + z * e - e / 2) (r + z * e + e / 2)
  have hd : Set.PairwiseDisjoint (↑Z) U := by
    intro z _ z' _ hne
    refine Set.disjoint_left.mpr fun x hx hx' ↦ ?_
    rcases lt_or_gt_of_ne hne with h | h
    · exact hx'.1.not_ge (hx.2.trans (cell_separation he h))
    · exact hx.1.not_ge (hx'.2.trans (cell_separation he h))
  have hp (x : ℝ) : 0 ≤ lossDensity n w s g x := by
    apply sum_nonneg
    intro i hi'
    exact mul_nonneg (mul_nonneg (hw i (mem_range.mp hi')).le
      (gaussianPDFReal_nonneg _ _ _)) (sq_nonneg _)
  rw [← hI, mul_sum]
  calc
    _ ≤ ∑ z ∈ Z, ∫ x in U z, lossDensity n w s g x :=
      sum_le_sum fun z hz ↦ sample_cell hw (hC z hz) he hD hi
    _ = ∫ x in ⋃ z ∈ Z, U z, lossDensity n w s g x :=
      (integral_biUnion_finset Z (fun _ _ ↦ measurableSet_Ioc) hd
        (fun _ _ ↦ hi.integrableOn)).symm
    _ ≤ _ := setIntegral_le_integral hi (ae_of_all _ hp)

end

end Frontier.Benchmark
