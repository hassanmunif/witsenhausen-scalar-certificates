/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.BenchmarkGaussianExact
public import Frontier.Results.BenchmarkTruncationAlphabet
import Frontier.Results.BenchmarkExp

/-!
# Sharp rate after optimizing over a fixed small signal alphabet

For the lattice from −q to q the only interval with more than 2q members
is the whole list. Its contribution can be exponentially small but cannot
be eliminated by reoptimizing over any alphabet between −.01 and .01
containing both endpoints. No optimizer or closedness assumption is used.
-/

@[expose] public section

open Finset Real MeasureTheory ProbabilityTheory

namespace Frontier.Benchmark.Truncation.Exact

noncomputable section

variable {q p : ℕ} {m s : ℕ → ℝ} {D : ℝ} {E : Set ℝ}

private theorem likelihood_small {y u : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hu : u ∈ Set.Icc (-(1 / 100 : ℝ)) (1 / 100)) :
    1 / 6 ≤ gaussianPDFReal 0 1 (y - u) ∧ gaussianPDFReal 0 1 (y - u) ≤ 1 := by
  have h : (y - u) ^ 2 ≤ 1 := by
    have hh : |y - u| ≤ 1 := abs_le.mpr
      ⟨by linarith only [hy.1, hu.2], by linarith only [hy.2, hu.1]⟩
    simpa using pow_le_pow_left₀ (abs_nonneg _) hh 2
  have hl : 1 / 2 ≤ exp (-(y - u) ^ 2 / 2) := by
    linarith only [h, add_one_le_exp (-(y - u) ^ 2 / 2)]
  have he : exp (-(y - u) ^ 2 / 2) ≤ 1 :=
    exp_le_one_iff.mpr (by linarith only [sq_nonneg (y - u)])
  rw [gaussianPDFReal_zero_one_eq]
  constructor
  · have hb : (1 / 3 : ℝ) ≤ (√(2 * π))⁻¹ := (by norm_num : (1 / 3 : ℝ) ≤
        398942280401432677 / 1000000000000000000).trans Dyadic.normalizer.1
    exact (by norm_num : (1 / 6 : ℝ) ≤ 1 / 3 * (1 / 2)).trans
      (mul_le_mul hb hl (by norm_num) (by positivity))
  · exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (√(2 * π))⁻¹)).trans
      (by linarith only [Dyadic.normalizer.2])

/-- Two interior entries of substantial mass force positive gaps on both sides
of the centroid. Only the upper bound on the interior mass enters the constant. -/
private theorem away {a b : ℕ} (hm : ∀ i < p + 1, 0 < m i)
    (hs : MonotoneOn s (Set.Iio (p + 1))) (ha : a ∈ Ico 1 p) (hb : b ∈ Ico 1 p)
    (hm₁ : 1 / 12 ≤ m a) (hm₂ : 1 / 12 ≤ m b)
    (hs₁ : 1 / 100 ≤ s a - s 0) (hs₂ : 1 / 100 ≤ s p - s b)
    (ht : ∑ i ∈ Ico 1 p, m i ≤ 32) :
    1 / 40000 ≤ interiorMean m s 0 p - s 0 ∧
    1 / 40000 ≤ s p - interiorMean m s 0 p := by
  have hp := mem_Ico.mp ha
  have h₀ (i : ℕ) (hi : i ∈ Ico 1 p) : i < p + 1 :=
    (mem_Ico.mp hi).2.trans (Nat.lt_succ_self _)
  have ht' : 0 < ∑ i ∈ Ico 1 p, m i :=
    sum_pos (fun i hi ↦ hm i (h₀ i hi)) ⟨a, ha⟩
  have hl : 1 / 12 * (1 / 100) ≤ ∑ i ∈ Ico 1 p, m i * (s i - s 0) := by
    refine (mul_le_mul hm₁ hs₁ (by norm_num) (hm a (h₀ a ha)).le).trans ?_
    exact single_le_sum (f := fun i ↦ m i * (s i - s 0)) (fun i hi ↦
      mul_nonneg (hm i (h₀ i hi)).le (sub_nonneg.mpr (hs (by simp)
        (h₀ i hi) (Nat.zero_le _)))) ha
  have hr : 1 / 12 * (1 / 100) ≤ ∑ i ∈ Ico 1 p, m i * (s p - s i) := by
    refine (mul_le_mul hm₂ hs₂ (by norm_num) (hm b (h₀ b hb)).le).trans ?_
    exact single_le_sum (f := fun i ↦ m i * (s p - s i)) (fun i hi ↦
      mul_nonneg (hm i (h₀ i hi)).le (sub_nonneg.mpr (hs (h₀ i hi)
        (Nat.lt_succ_self _) (mem_Ico.mp hi).2.le))) hb
  simp only [mul_sub, sum_sub_distrib, ← sum_mul] at hl hr
  simp only [interiorMean, show 0 + 1 ≠ p by omega, ↓reduceIte]
  rw [le_sub_iff_add_le, le_div_iff₀ ht', le_sub_comm, div_le_iff₀ ht']
  constructor <;> linarith only [ht, hl, hr]

private theorem mixed_lower {A B C g t e : ℝ}
    (hb : 0 ≤ B) (he : 0 < e) (he' : e ≤ 1)
    (hu : B ≤ 32) (hl : e / 6 ≤ A) (hr : e / 6 ≤ C)
    (hg : 1 / 40000 ≤ g) (ht : 1 / 40000 ≤ t) :
    e ^ 2 / 1000000000000 ≤ charge A B C g t := by
  have hh := charge_mono (div_pos he (by norm_num : (0 : ℝ) < 6))
    (div_pos he (by norm_num : (0 : ℝ) < 6)) hb hl hu hr
    (by norm_num : (0 : ℝ) ≤ 1 / 40000) (by norm_num : (0 : ℝ) ≤ 1 / 40000) hg ht
  refine le_trans ?_ hh
  have hx : (e / 6) * (e / 6) / 34 ≤
      (e / 6) * (e / 6) / (e / 6 + 32 + e / 6) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [he'])
  unfold charge
  refine le_trans ?_ (mul_le_mul hx
    (le_add_of_nonneg_left (by positivity)) (by norm_num) (by positivity))
  linarith only [sq_nonneg e]

theorem separated_lower (hq : 3 ≤ q) (hs : MonotoneOn s (Set.Iio (2 * q + 1)))
    (hs' : ∀ i < 2 * q + 1, s i ∈ Set.Icc (-(1 / 100 : ℝ)) (1 / 100))
    (hl : ∀ i, i + 2 ≤ q → s i ≤ -(1 / 200))
    (hr : ∀ i, q + 2 ≤ i → i < 2 * q + 1 → 1 / 200 ≤ s i) (D : ℝ) :
    exp (-(2 * (q : ℝ)) ^ 2 / 100) / 2000000000000 ≤
      fullRisk (2 * q + 1) (prior (-(q : ℝ)) 1) s -
        retainedRisk (2 * q + 1) (2 * q) D (prior (-(q : ℝ)) 1) s := by
  let w := prior (-(q : ℝ)) 1
  let e := exp (-(q : ℝ) ^ 2 / 50)
  have he : 0 < e := exp_pos _
  have hx : e ≤ 1 := exp_le_one_iff.mpr (by linarith only [sq_nonneg (q : ℝ)])
  have heq : exp (-(2 * (q : ℝ)) ^ 2 / 100) = e ^ 2 := by
    unfold e
    rw [sq (exp _), ← exp_add]
    congr 1
    ring
  rw [heq]
  have hw (i : ℕ) (_ : i < 2 * q + 1) : 0 < w i := prior_pos _ _ _
  refine le_trans (by linarith only [sq_nonneg e] :
      e ^ 2 / 2000000000000 ≤ (1 / 2 - 0) * (e ^ 2 / 1000000000000))
    (omitted_single hw hs (i := 0) (j := 2 * q) (by omega) (by omega)
      (by omega) (by norm_num) ?_)
  intro y hy
  let m := observation w s y
  have hm (i : ℕ) (hi : i < 2 * q + 1) : 0 < m i :=
    mul_pos (hw i hi) (gaussianPDFReal_pos _ _ _ one_ne_zero)
  have hd (i : ℕ) (hi : i < 2 * q + 1) : w i / 6 ≤ m i ∧ m i ≤ w i := by
    obtain ⟨ha, hb⟩ := likelihood_small hy (hs' i hi)
    constructor
    · simpa only [m, observation, div_eq_mul_inv, one_mul] using
        mul_le_mul_of_nonneg_left ha (hw i hi).le
    · exact mul_le_of_le_one_right (hw i hi).le hb
  have hu : ∑ i ∈ Ico 1 (2 * q), m i ≤ 32 := by
    refine (sum_le_sum (fun i hi ↦ (hd i (show i < 2 * q + 1 by
      have := (mem_Ico.mp hi).2
      omega)).2)).trans ?_
    refine (sum_le_sum_of_subset_of_nonneg ?_ (fun i hi _ ↦
      (hw i (mem_range.mp hi)).le)).trans ?_
    · intro i hi
      exact mem_range.mpr ((mem_Ico.mp hi).2.trans (Nat.lt_succ_self _))
    · simpa only [one_mul] using prior_le (-(q : ℝ)) zero_lt_one (by norm_num) (2 * q + 1)
  have near (i : ℕ) (hi : i < 2 * q + 1) (h : site (-(q : ℝ)) 1 i ^ 2 = 4) :
      1 / 12 ≤ m i := by
    have hh : 1 / 2 ≤ w i := by
      unfold w prior
      rw [h]
      linarith only [add_one_le_exp (-(4 : ℝ) / 50)]
    linarith only [hh, (hd i hi).1]
  obtain ⟨hu₁, hu₂⟩ := away hm hs (a := q + 2) (b := q - 2)
    (mem_Ico.mpr (by omega)) (mem_Ico.mpr (by omega))
    (near _ (by omega) (by unfold site; push_cast; ring))
    (near _ (by omega) (by unfold site; rw [Nat.cast_sub (by omega)]; push_cast; ring))
    (by linarith only [hr (q+2) le_rfl (by omega), hl 0 (by omega)])
    (by linarith only [hr (2*q) (by omega) (by omega), hl (q-2) (by omega)]) hu
  rw [increment_eq_charge hm (by omega) (by omega)]
  have ha : w 0 = e := by simp [w, prior, e, site]
  have hc : w (2 * q) = e := by
    unfold w prior site e
    push_cast
    congr 1
    ring
  exact mixed_lower (sum_nonneg fun i hi ↦
    (hm i ((mem_Ico.mp hi).2.trans (Nat.lt_succ_self _))).le) he hx hu
    (by rw [← ha]; exact (hd 0 (by omega)).1)
    (by rw [← hc]; exact (hd (2 * q) (by omega)).1) hu₁ hu₂

/-- The exponentially small loss persists at the level of both infima. The
alphabet is fixed as q varies. It can be a two-point set or an entire interval. -/
theorem value_lower (hq : 3 ≤ q)
    (hE : E ⊆ Set.Icc (-(1 / 100 : ℝ)) (1 / 100)) (hl : -(1 / 100 : ℝ) ∈ E)
    (hr : (1 / 100 : ℝ) ∈ E) (D : ℝ) :
    let n := 2 * q + 1
    let w := prior (-(q : ℝ)) 1
    let x := fun i : ℕ ↦ (i : ℝ) - q
    exp (-(2 * (q : ℝ)) ^ 2 / 100) / 2000000000000 ≤
      fullValue n (1 / 25) w x (alphabet n E) -
        retainedValue n (2 * q) D (1 / 25) w x (alphabet n E) := by
  intro n w x
  let S := alphabet n E
  let R (t : ℕ → ℝ) := 1 / 25 * energy n w x t + retainedRisk n (2 * q) D w t
  have hw (i : ℕ) (_ : i < n) : 0 < w i := prior_pos _ _ _
  have hs : S.Nonempty := ⟨fun _ ↦ 1 / 100, fun _ _ _ _ _ ↦ le_rfl, fun _ _ ↦ hr⟩
  have hR : BddBelow (R '' S) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact add_nonneg (mul_nonneg (by norm_num) (energy_nonneg hw x t))
      (retainedRisk_nonneg hw ht.1)
  apply le_sub_iff_add_le.mpr
  refine le_csInf (hs.image _) ?_
  rintro _ ⟨s, h, rfl⟩
  obtain ⟨t, ht, ht₁, ht₂, hu⟩ := project_small_alphabet (q := q) hw hE hl hr h
  have ha := separated_lower hq ht.1 (fun i hi ↦ hE (ht.2 i hi)) ht₁ ht₂ D
  have hb : retainedValue n (2 * q) D (1 / 25) w x S ≤ R t :=
    csInf_le hR (Set.mem_image_of_mem _ ht)
  change 1 / 25 * energy n w x t + fullRisk n w t ≤
      1 / 25 * energy n w x s + fullRisk n w s at hu
  refine le_trans ?_ hu
  change _ + retainedValue n (2 * q) D (1 / 25) w x S ≤ _
  apply le_trans (add_le_add le_rfl hb)
  unfold R
  linarith only [ha]

/-- The gap between the two optimal values has matching upper and lower
bounds up to absolute constants, on every one of these fixed alphabets. -/
theorem value_sharp (hq : 3 ≤ q)
    (hE : E ⊆ Set.Icc (-(1 / 100 : ℝ)) (1 / 100)) (hl : -(1 / 100 : ℝ) ∈ E)
    (hr : (1 / 100 : ℝ) ∈ E) (hD : 2 * (q : ℝ) ≤ D) :
    let n := 2 * q + 1
    let w := prior (-(q : ℝ)) 1
    let x := fun i : ℕ ↦ (i : ℝ) - q
    let δ := fullValue n (1 / 25) w x (alphabet n E) -
      retainedValue n (2 * q) D (1 / 25) w x (alphabet n E)
    exp (-(2 * (q : ℝ)) ^ 2 / 100) / 2000000000000 ≤ δ ∧
      δ ≤ 4096 * exp (-(2 * (q : ℝ)) ^ 2 / 100) := by
  intro n w x δ
  refine ⟨value_lower hq hE hl hr D, ?_⟩
  let S := alphabet n E
  let K := 4096 * exp (-(2 * (q : ℝ)) ^ 2 / 100)
  have hw (i : ℕ) (_ : i < n) : 0 < w i := prior_pos _ _ _
  have hs : S.Nonempty := ⟨fun _ ↦ 1 / 100, fun _ _ _ _ _ ↦ le_rfl, fun _ _ ↦ hr⟩
  have hh (s : ℕ → ℝ) (h : s ∈ S) :
      fullRisk n w s - retainedRisk n (2 * q) D w s ≤ K + 0 * energy n w x s := by
    have hc : ((2 * q : ℕ) : ℝ) * 1 = 2 * (q : ℝ) := by push_cast; ring
    have ht : 6 ≤ ((2 * q : ℕ) : ℝ) * 1 := by
      rw [hc]
      exact_mod_cast (show 6 ≤ 2 * q by omega)
    have hsize (i j : ℕ) (hij : i < j) (hj : j < n) : s j - s i ≤ 1 / 50 := by
      linarith only [(hE (h.2 i (hij.trans hj))).1, (hE (h.2 j hj)).2]
    have hu := loss_bounded (-(q : ℝ)) zero_lt_one (by norm_num) ht h.1 (hc.le.trans hD)
      (by norm_num : (0 : ℝ) ≤ 1 / 50) hsize
    rw [one_mul, hc] at hu
    rw [zero_mul, add_zero]
    exact hu.trans (mul_le_mul_of_nonneg_right (by norm_num) (exp_pos _).le)
  have hu := (compare_infima hw hs (fun _ h ↦ h.1) (by norm_num : (0 : ℝ) < 1 / 25)
    le_rfl hh).2
  simpa only [zero_div, zero_mul, add_zero] using hu

end

end Frontier.Benchmark.Truncation.Exact
