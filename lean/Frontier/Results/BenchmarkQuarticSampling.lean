/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.BenchmarkQuarticDensity
public import Frontier.Results.BenchmarkQuarticAlgebra
public import Frontier.Results.BenchmarkSampling
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fourth-order sampling of Gaussian decoder losses

Quadratic interpolation of the centered residuals of the discrete optimal
decoder gives a lower bound for every original decoder. All integrals
over observation cells use a common shifted lattice.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Real

namespace Frontier.Benchmark.Quartic

noncomputable section

variable {J : Finset ℤ} {v : ℤ → ℝ} {e t : ℝ}

private def atPoint (r e t : ℝ) (k : ℤ) := r + k * e + t * e

private def mixture (J : Finset ℤ) (v : ℤ → ℝ) (r e t z : ℝ) : ℝ :=
  ∑ k ∈ pad J, kernel (atPoint r e t k) z * interp v k t ^ 2

private def correct (J : Finset ℤ) (v : ℤ → ℝ) (r e t z : ℝ) : ℝ :=
  ∑ k ∈ J, (kernel (r + k * e) z + (t ^ 2 / 4) * kernelFourth e (r + k * e) z) * v k ^ 2

private lemma kernel_shift (r e t z : ℝ) (k : ℤ) :
    kernel (atPoint r e t k) z =
      kernel r z * exp (2 * ((k : ℝ) + t) * (e * z / 2)) := by
  rw [kernel, kernel, mul_assoc, ← exp_add]
  unfold atPoint
  congr 2
  ring

private lemma mixture_eq (J : Finset ℤ) (v : ℤ → ℝ) (r e t z : ℝ) :
    mixture J v r e t z = kernel r z *
      ∑ k ∈ pad J, exp (2 * ((k : ℝ) + t) * (e * z / 2)) * interp v k t ^ 2 := by
  rw [mixture, mul_sum]
  exact sum_congr rfl fun k _ ↦ by rw [kernel_shift, mul_assoc]

private lemma correct_eq (J : Finset ℤ) (v : ℤ → ℝ) (r e t z : ℝ) :
    correct J v r e t z = kernel r z * ((1 + 4 * t ^ 2 * sinh (e * z / 2) ^ 4) *
      ∑ k ∈ J, exp (2 * (k : ℝ) * (e * z / 2)) * v k ^ 2) := by
  rw [correct, mul_sum, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  have hk := kernel_shift r e 0 z k
  simp only [atPoint, zero_mul, add_zero] at hk
  rw [kernelFourth_eq, hk]
  ring

private lemma mixture_bound (hv : ∀ k ∉ J, v k = 0)
    (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) (r e z : ℝ) :
    (mixture J v r e t z + mixture J v r e (-t) z) / 2 ≤ correct J v r e t z := by
  rw [mixture_eq, mixture_eq, ← mul_add, mul_div_assoc, correct_eq]
  exact mul_le_mul_of_nonneg_left (weighted_square hv ht ht' _) (kernel_pos _ _).le

private lemma mixture_integrable (J : Finset ℤ) (v : ℤ → ℝ) (r e t : ℝ) :
    Integrable (mixture J v r e t) (gaussianReal 0 1) :=
  integrable_finsetSum _ fun _ _ ↦ (kernel_integrable _).mul_const _

private lemma mixture_integral (J : Finset ℤ) (v : ℤ → ℝ) (r e t : ℝ) :
    ∫ z, mixture J v r e t z ∂gaussianReal 0 1 =
      ∑ k ∈ pad J, inversePhi (atPoint r e t k) * interp v k t ^ 2 := by
  have hi (k : ℤ) (_ : k ∈ pad J) :
      Integrable (fun z ↦ kernel (atPoint r e t k) z * interp v k t ^ 2)
        (gaussianReal 0 1) := (kernel_integrable _).mul_const _
  unfold mixture
  rw [integral_finsetSum _ hi]
  simp only [integral_mul_const, kernel_integral]

private lemma correct_integrable (J : Finset ℤ) (v : ℤ → ℝ) (r e t : ℝ) :
    Integrable (correct J v r e t) (gaussianReal 0 1) :=
  integrable_finsetSum _ fun _ _ ↦
    ((kernel_integrable _).add ((kernelFourth_integrable _ _).const_mul _)).mul_const _

private lemma correct_integral (J : Finset ℤ) (v : ℤ → ℝ) (r e t : ℝ) :
    ∫ z, correct J v r e t z ∂gaussianReal 0 1 =
      ∑ k ∈ J, (inversePhi (r + k * e) + (t ^ 2 / 4) * fourth e (r + k * e)) *
        v k ^ 2 := by
  have hi (k : ℤ) (_ : k ∈ J) :
      Integrable (fun z ↦ (kernel (r + k * e) z +
        (t ^ 2 / 4) * kernelFourth e (r + k * e) z) * v k ^ 2) (gaussianReal 0 1) :=
    ((kernel_integrable _).add ((kernelFourth_integrable _ _).const_mul _)).mul_const _
  unfold correct
  rw [integral_finsetSum _ hi]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [integral_mul_const, integral_add (kernel_integrable _)
    ((kernelFourth_integrable _ _).const_mul _), integral_const_mul, kernel_integral,
    kernelFourth_integral]

/-- At each distance from the cell midpoint, the paired dual quadratic
cost admits an explicit bound which is affine in the squared distance. -/
theorem inverse_weight (hv : ∀ k ∉ J, v k = 0)
    (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) (r e : ℝ) :
    ((∑ k ∈ pad J, inversePhi (r + k * e + t * e) * interp v k t ^ 2) +
      (∑ k ∈ pad J, inversePhi (r + k * e + -t * e) * interp v k (-t) ^ 2)) / 2 ≤
      ∑ k ∈ J, (inversePhi (r + k * e) + (t ^ 2 / 4) * fourth e (r + k * e)) *
        v k ^ 2 := by
  have hp := mixture_integrable J v r e t
  have hm := mixture_integrable J v r e (-t)
  have hi : Integrable (fun z ↦ mixture J v r e t z + mixture J v r e (-t) z)
      (gaussianReal 0 1) := hp.add hm
  have he := integral_mono (hi.div_const 2) (correct_integrable J v r e t)
    (mixture_bound hv ht ht' r e)
  rw [integral_div, integral_add hp hm, mixture_integral, mixture_integral, correct_integral] at he
  exact he

variable {n : ℕ} {w s : ℕ → ℝ} {g : ℝ → ℝ} {r : ℝ}

private def weight (w s : ℕ → ℝ) (r e : ℝ) (k : ℤ) (i : ℕ) :=
  w i * rho e (r + k * e - s i)

private def center (n : ℕ) (w s : ℕ → ℝ) (r e : ℝ) (k : ℤ) :=
  (∑ i ∈ range n, weight w s r e k i * s i) / ∑ i ∈ range n, weight w s r e k i

private def dual (J : Finset ℤ) (n : ℕ) (w s : ℕ → ℝ) (r e : ℝ) (i : ℕ) (k : ℤ) :=
  if k ∈ J then weight w s r e k i * (s i - center n w s r e k) else 0

private lemma weight_pos (hw : ∀ i < n, 0 < w i) (r e : ℝ) (k : ℤ) (i : ℕ) (hi : i < n) :
    0 < weight w s r e k i := mul_pos (hw _ hi) (rho_pos _ _)

private lemma dual_sum (hw : ∀ i < n, 0 < w i) (J : Finset ℤ) (s : ℕ → ℝ)
    (r e : ℝ) (k : ℤ) : ∑ i ∈ range n, dual J n w s r e i k = 0 := by
  by_cases hk : k ∈ J
  · by_cases hn : n = 0
    · simp [hn]
    have hp : 0 < ∑ i ∈ range n, weight w s r e k i :=
      sum_pos (fun i hi ↦ weight_pos hw r e k i (mem_range.mp hi))
        ⟨0, mem_range.mpr (Nat.pos_of_ne_zero hn)⟩
    simp only [dual, ite_eq_left hk, mul_sub, sum_sub_distrib, ← sum_mul, center]
    rw [mul_div_cancel₀ _ hp.ne', sub_self]
  · simp [dual, hk]

private lemma interp_sum (hw : ∀ i < n, 0 < w i) (J : Finset ℤ) (s : ℕ → ℝ)
    (r e t : ℝ) (k : ℤ) :
    ∑ i ∈ range n, interp (dual J n w s r e i) k t = 0 := by
  simp only [interp, sum_add_distrib, ← mul_sum, dual_sum hw, mul_zero, add_zero]

private lemma dual_loss (hw : ∀ i < n, 0 < w i)
    (q : ℕ → ℝ) (hq : ∑ i ∈ range n, q i = 0) (s : ℕ → ℝ) (g : ℝ → ℝ) (y : ℝ) :
    ∑ i ∈ range n, (2 * s i * q i - inversePhi (y - s i) * q i ^ 2 / w i) ≤
      lossDensity n w s g y := by
  have he : ∑ i ∈ range n, 2 * g y * q i = 0 := by rw [← mul_sum, hq, mul_zero]
  rw [← sub_zero (∑ i ∈ range n, (2 * s i * q i - inversePhi (y - s i) * q i ^ 2 / w i)),
    ← he, ← sum_sub_distrib]
  refine sum_le_sum fun i hi ↦ ?_
  have hw' := hw i (mem_range.mp hi)
  have hp := gaussianPDFReal_pos 0 1 (y - s i) one_ne_zero
  unfold inversePhi observation
  field_simp
  nlinarith only [sq_nonneg (w i * gaussianPDFReal 0 1 (y - s i) * (s i - g y) - q i)]

private def budget (v : ℤ → ℝ) (k : ℤ) (s w r e t : ℝ) :=
  2 * s * v k - (inversePhi (r + k * e - s) + (t ^ 2 / 4) * fourth e (r + k * e - s)) *
    v k ^ 2 / w

private def expense (v : ℤ → ℝ) (k : ℤ) (s w r e t : ℝ) :=
  2 * s * interp v k t -
    inversePhi (r + k * e + t * e - s) * interp v k t ^ 2 / w

private lemma expense_sum (hv : ∀ k ∉ J, v k = 0) (s w r e t : ℝ) :
    ∑ k ∈ pad J, expense v k s w r e t =
      2 * s * (∑ k ∈ J, v k) -
        (∑ k ∈ pad J, inversePhi (r - s + k * e + t * e) * interp v k t ^ 2) / w := by
  simp only [expense, sum_sub_distrib, ← mul_sum, sum_interp hv, ← sum_div,
    show ∀ k : ℤ, r + k * e + t * e - s = r - s + k * e + t * e by intro k; ring]

private lemma budget_le (hv : ∀ k ∉ J, v k = 0) (ht : 0 ≤ t) (ht' : t ≤ 1 / 2)
    (s r e : ℝ) {a : ℝ} (ha : 0 < a) :
    2 * ∑ k ∈ J, budget v k s a r e t ≤
      (∑ k ∈ pad J, expense v k s a r e t) +
      (∑ k ∈ pad J, expense v k s a r e (-t)) := by
  rw [expense_sum hv, expense_sum hv]
  simp only [budget, sum_sub_distrib, ← mul_sum, ← sum_div,
    show ∀ k : ℤ, r + k * e - s = r - s + k * e by intro k; ring]
  have h := div_le_div_of_nonneg_right (inverse_weight hv ht ht' (r - s) e) ha.le
  rw [div_right_comm, add_div] at h
  linarith only [h]

private lemma expense_le (hw : ∀ i < n, 0 < w i) (J : Finset ℤ) (s : ℕ → ℝ)
    (r e t : ℝ) (g : ℝ → ℝ) :
    (∑ i ∈ range n, ∑ k ∈ pad J,
      expense (dual J n w s r e i) k (s i) (w i) r e t) ≤
      ∑ k ∈ pad J, lossDensity n w s g (r + k * e + t * e) := by
  rw [sum_comm]
  exact sum_le_sum fun k _ ↦ dual_loss hw _ (interp_sum hw J s r e t k) s g _

private def amount (n : ℕ) (w s : ℕ → ℝ) (r e : ℝ) (k : ℤ) : ℝ :=
  ∑ i ∈ range n, weight w s r e k i * (s i - center n w s r e k) ^ 2

private def slopeTerm (J : Finset ℤ) (n : ℕ) (w s : ℕ → ℝ) (r e : ℝ) (k : ℤ) : ℝ :=
  ∑ i ∈ range n, fourth e (r + k * e - s i) / 4 * dual J n w s r e i k ^ 2 / w i

private lemma budget_point (hw : ∀ i < n, 0 < w i) {k : ℤ} (hk : k ∈ J)
    (s : ℕ → ℝ) (r e t : ℝ) (i : ℕ) (hi : i < n) :
    budget (dual J n w s r e i) k (s i) (w i) r e t =
      weight w s r e k i * (s i - center n w s r e k) ^ 2 +
      (1 / 12 - t ^ 2) *
        (fourth e (r + k * e - s i) / 4 * dual J n w s r e i k ^ 2 / w i) +
      2 * center n w s r e k * dual J n w s r e i k := by
  have hp := hw i hi
  have hρ := rho_pos e (r + k * e - s i)
  have he : inversePhi (r + k * e - s i) =
      (rho e (r + k * e - s i))⁻¹ - fourth e (r + k * e - s i) / 48 := by
    rw [rho, inv_inv, add_sub_cancel_right]
  simp only [budget, dual, ite_eq_left hk, weight, he]
  field_simp
  ring

private lemma budget_sum (hw : ∀ i < n, 0 < w i) (J : Finset ℤ) (s : ℕ → ℝ) (r e t : ℝ) :
    (∑ i ∈ range n, ∑ k ∈ J, budget (dual J n w s r e i) k (s i) (w i) r e t) =
      (∑ k ∈ J, amount n w s r e k) +
        (1 / 12 - t ^ 2) * ∑ k ∈ J, slopeTerm J n w s r e k := by
  rw [sum_comm, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [sum_congr (rfl : range n = range n)
    (fun i hi ↦ budget_point hw hk s r e t i (mem_range.mp hi))]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, dual_sum hw, mul_zero, add_zero]
  rfl

private lemma pair_loss (hw : ∀ i < n, 0 < w i) (J : Finset ℤ) (s : ℕ → ℝ)
    (r e : ℝ) (g : ℝ → ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) :
    2 * ((∑ k ∈ J, amount n w s r e k) +
      (1 / 12 - t ^ 2) * ∑ k ∈ J, slopeTerm J n w s r e k) ≤
      (∑ k ∈ pad J, lossDensity n w s g (r + k * e + t * e)) +
      (∑ k ∈ pad J, lossDensity n w s g (r + k * e + -t * e)) := by
  refine le_trans ?_ (add_le_add (expense_le hw J s r e t g) (expense_le hw J s r e (-t) g))
  rw [← budget_sum hw, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i hi ↦ budget_le ?_ ht ht' _ _ _ (hw i (mem_range.mp hi))
  exact fun k hk ↦ by simp [dual, hk]

private lemma pair_integral {L : ℝ → ℝ} {V Q : ℝ} (hi : Integrable L volume)
    (he : 0 < e) (hcell : ∀ u ∈ Set.Icc (0 : ℝ) (e / 2),
      2 * (V + (1 / 12 - (u / e) ^ 2) * Q) ≤ L u + L (-u)) :
    e * V ≤ ∫ x in -(e / 2)..(e / 2), L x := by
  let F (u : ℝ) := 2 * (u * V + (u / 12 - u ^ 3 / (3 * e ^ 2)) * Q)
  have hd (x : ℝ) : HasDerivAt F (2 * (V + (1 / 12 - (x / e) ^ 2) * Q)) x := by
    unfold F
    convert (((hasDerivAt_id' x).mul_const V).add
      ((((hasDerivAt_id' x).div_const 12).sub
        (((hasDerivAt_id' x).pow 3).div_const (3 * e ^ 2))).mul_const Q)).const_mul 2 using 1
    ring
  have hl : IntervalIntegrable (fun x ↦ 2 * (V + (1 / 12 - (x / e) ^ 2) * Q))
      volume 0 (e / 2) := (by fun_prop : Continuous
        (fun x : ℝ ↦ 2 * (V + (1 / 12 - (x / e) ^ 2) * Q))).intervalIntegrable _ _
  have hp : IntervalIntegrable L volume 0 (e / 2) := hi.intervalIntegrable
  have hm : IntervalIntegrable (fun x ↦ L (-x)) volume 0 (e / 2) := by
    simpa using (show IntervalIntegrable L volume 0 (0 - e / 2) from
      hi.intervalIntegrable).comp_sub_left 0
  have h := intervalIntegral.integral_mono_on (by positivity : 0 ≤ e / 2) hl (hp.add hm) hcell
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x) hl,
    intervalIntegral.integral_add hp hm, intervalIntegral.integral_comp_neg,
    neg_zero, add_comm, intervalIntegral.integral_add_adjacent_intervals hi.intervalIntegrable
      hi.intervalIntegrable] at h
  convert h using 1
  unfold F
  field_simp
  ring

private theorem cell_separation {r e : ℝ} (he : 0 < e) {z z' : ℤ} (hz : z < z') :
    r + z * e + e / 2 ≤ r + z' * e - e / 2 := by
  have hh : (z : ℝ) + 1 ≤ (z' : ℝ) := by exact_mod_cast (show z + 1 ≤ z' from hz)
  linarith only [mul_le_mul_of_nonneg_right hh he.le]

private lemma integrate_cells (he : 0 < e) (r : ℝ) (J : Finset ℤ)
    {L : ℝ → ℝ} (hi : Integrable L volume) (hp : ∀ x, 0 ≤ L x) :
    (∫ x in -(e / 2)..(e / 2), ∑ k ∈ J, L (r + k * e + x)) ≤ ∫ x, L x := by
  let U := fun z : ℤ ↦ Set.Ioc (r + z * e - e / 2) (r + z * e + e / 2)
  have hd : Set.PairwiseDisjoint (↑J) U := by
    intro z _ z' _ hne
    refine Set.disjoint_left.mpr fun x hx hx' ↦ ?_
    rcases lt_or_gt_of_ne hne with h | h
    · exact hx'.1.not_ge (hx.2.trans (cell_separation he h))
    · exact hx.1.not_ge (hx'.2.trans (cell_separation he h))
  have hs (k : ℤ) (_ : k ∈ J) : Integrable (fun x ↦ L (r + k * e + x)) volume :=
    hi.comp_add_left _
  calc
    _ = ∑ z ∈ J, ∫ x in U z, L x := by
      rw [intervalIntegral.integral_finsetSum (fun k hk ↦ (hs k hk).intervalIntegrable)]
      refine sum_congr rfl fun z _ ↦ ?_
      rw [intervalIntegral.integral_comp_add_left, ← sub_eq_add_neg,
        intervalIntegral.integral_of_le (by linarith)]
    _ = ∫ x in ⋃ z ∈ J, U z, L x :=
      (integral_biUnion_finset J (fun _ _ ↦ measurableSet_Ioc) hd
        (fun _ _ ↦ hi.integrableOn)).symm
    _ ≤ _ := setIntegral_le_integral hi (ae_of_all _ hp)

/-- Discrete weighted scatter at any finite set of centers is bounded by the
full Gaussian loss. The cells of the immediate neighbors are included on the
continuous side of the estimate. -/
private lemma sampling_bound {A B : ℝ} (hw : ∀ i < n, 0 < w i)
    (hg : Measurable g) (hA : 0 ≤ A) (hb : ∀ y, |g y| ≤ A * |y| + B)
    (he : 0 < e) (r : ℝ) (J : Finset ℤ) (s : ℕ → ℝ) :
    e * (∑ k ∈ J, amount n w s r e k) ≤
      ∑ i ∈ range n, w i * gaussianCondRisk g (s i) := by
  obtain ⟨hi, hI⟩ := lossDensity_integral hg hA hb n w s
  have hp (x : ℝ) : 0 ≤ lossDensity n w s g x := by
    apply sum_nonneg
    intro i hi'
    exact mul_nonneg (mul_nonneg (hw i (mem_range.mp hi')).le
      (gaussianPDFReal_nonneg _ _ _)) (sq_nonneg _)
  have hs (k : ℤ) (_ : k ∈ pad J) :
      Integrable (fun x ↦ lossDensity n w s g (r + k * e + x)) volume :=
    hi.comp_add_left _
  rw [← hI]
  refine le_trans ?_ (integrate_cells he r (pad J) hi hp)
  refine pair_integral (Q := ∑ k ∈ J, slopeTerm J n w s r e k)
    (integrable_finsetSum (pad J) hs) he ?_
  intro u hu
  have h := pair_loss hw J s r e g (div_nonneg hu.1 he.le)
    ((div_le_iff₀ he).mpr (by linarith only [hu.2]))
  rw [neg_mul, div_mul_cancel₀ _ he.ne'] at h
  exact h

/-- Each interval may sample its own finite window without paying for the same
observation twice within one interval. Different intervals can freely overlap. -/
theorem sampling_windows {A B D : ℝ} (hw : ∀ i < n, 0 < w i) (hs : MonotoneOn s (Set.Iio n))
    (hg : Measurable g) (hA : 0 ≤ A) (hb : ∀ y, |g y| ≤ A * |y| + B)
    (he : 0 < e) (r : ℝ)
    (U : ℕ → ℕ → Finset ℕ) (idx : ℕ → ℕ → ℕ → ℤ) (f : ℕ → ℕ → ℕ → ℝ)
    (hinj : ∀ i j, Function.Injective (idx i j))
    (hf : ∀ j < n, ∀ i < j, ∀ t ∈ U i j,
      (∀ k, i ≤ k → k ≤ j → |r + idx i j t * e - s k| ≤ D) ∧
        f i j t ≤ increment (fun k ↦ w k * rho e (r + idx i j t * e - s k)) s i j) :
    e *
        (∑ j ∈ range n, ∑ i ∈ range j, ∑ t ∈ U i j, f i j t) ≤
      ∑ i ∈ range n, w i * gaussianCondRisk g (s i) := by
  let Z := (range n).biUnion fun j ↦ (range j).biUnion fun i ↦ (U i j).image (idx i j)
  let C := fun (z : ℤ) i j ↦ ∑ t ∈ U i j, if idx i j t = z then f i j t else 0
  have hc (z : ℤ) (_ : z ∈ Z) :
      ∑ j ∈ range n, ∑ i ∈ range j, C z i j ≤ amount n w s r e z := by
    refine sum_le_loss (weight_pos (s := s) hw r e z) hs (center n w s r e z) (C z) ?_
    intro j hj i hij
    by_cases h : ∃ t ∈ U i j, idx i j t = z
    · obtain ⟨t, ht, rfl⟩ := h
      right
      have hh := hf j hj i hij t ht
      refine le_trans (le_of_eq ?_) hh.2
      dsimp only [C]
      rw [sum_eq_single_of_mem t ht, ite_eq_left rfl]
      intro t' _ hne
      exact ite_eq_right (fun h' ↦ hne (hinj i j h'))
    · left
      exact sum_eq_zero fun t ht ↦ ite_eq_right (fun h' ↦ h ⟨t, ht, h'⟩)
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left (sum_le_sum hc) he.le).trans
    (sampling_bound hw hg hA hb he r Z s))
  congr 1
  rw [sum_comm (s := Z)]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [sum_comm (s := Z)]
  refine sum_congr rfl fun i hi ↦ ?_
  dsimp only [C]
  rw [sum_comm (s := Z)]
  refine sum_congr rfl fun t ht ↦ ?_
  have h : idx i j t ∈ Z :=
    mem_biUnion.mpr ⟨j, hj, mem_biUnion.mpr ⟨i, hi, mem_image_of_mem _ ht⟩⟩
  simp [h]

end

end Frontier.Benchmark.Quartic
