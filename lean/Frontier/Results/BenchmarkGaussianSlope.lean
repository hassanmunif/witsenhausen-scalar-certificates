/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.BenchmarkSlopeFactor
public import Frontier.Results.BenchmarkDecoder
import Frontier.Results.BenchmarkExp
import Frontier.Results.BenchmarkSlope

/-!
# Integrable majorants for ordered intervals

Add an atom of weight equal to the interior prior mass at the left endpoint
and omit the original left endpoint. Its posterior probability decreases
from left to right. The reflected comparison gives an increasing probability.
The difference is between −1 and 1, so its derivative has integral at most 2.
-/

@[expose] public section

open Finset Real MeasureTheory ProbabilityTheory

namespace Frontier.Benchmark.Truncation

noncomputable section

variable {i j n : ℕ} {w s : ℕ → ℝ} {a c u v y m B : ℝ}

private theorem gaussian_shift (a u y : ℝ) :
    HasDerivAt (fun z ↦ a * gaussianPDFReal 0 1 (z - u))
      (a * gaussianPDFReal 0 1 (y - u) * (u - y)) y := by
  have hh : HasDerivAt (fun z : ℝ ↦ z - u) 1 y := (hasDerivAt_id' _).sub_const _
  have hx := ((hasDerivAt_gaussianPDFReal_zero_one (y - u)).comp y hh).const_mul a
  convert hx using 1 <;> first | rfl | ring

private theorem share_derivative {b : ℝ → ℝ}
    (hu : 0 < a) (hv : 0 < c) (hb : 0 < b y)
    (hd : HasDerivAt b (b y * (m - y)) y) (u v : ℝ) :
    HasDerivAt (fun z ↦ share (a * gaussianPDFReal 0 1 (z - u)) (b z)
        (c * gaussianPDFReal 0 1 (z - v)))
      (-shareRate (a * gaussianPDFReal 0 1 (y - u)) (b y)
        (c * gaussianPDFReal 0 1 (y - v)) (m - u) (v - m)) y := by
  have ha := gaussian_shift a u y
  have hc := gaussian_shift c v y
  have hu' := mul_pos hu (gaussianPDFReal_pos 0 1 (y - u) one_ne_zero)
  have hv' := mul_pos hv (gaussianPDFReal_pos 0 1 (y - v) one_ne_zero)
  have hh := ha.div (ha.add (hd.add hc)) (add_pos hu' (add_pos hb hv')).ne'
  unfold share shareRate
  convert hh using 1
  simp only [Pi.add_apply]
  ring

private theorem mass_derivative (hw : ∀ k < n, 0 < w k) (s : ℕ → ℝ)
    (hi : i + 1 < j) (hj : j < n) (y : ℝ) :
    let b := fun z ↦ ∑ k ∈ Ico (i + 1) j, observation w s z k
    HasDerivAt b (b y * (interiorMean (observation w s y) s i j - y)) y := by
  have hb : 0 < ∑ k ∈ Ico (i + 1) j, observation w s y k :=
    sum_pos (fun k hk ↦ mul_pos (hw k ((mem_Ico.mp hk).2.trans hj))
      (gaussianPDFReal_pos _ _ _ one_ne_zero)) ⟨i + 1, mem_Ico.mpr ⟨le_rfl, hi⟩⟩
  have hh (k : ℕ) (_ : k ∈ Ico (i + 1) j) : HasDerivAt (fun z ↦ observation w s z k)
      (observation w s y k * (s k - y)) y := gaussian_shift _ _ _
  dsimp only
  convert! HasDerivAt.fun_sum hh using 1
  simp only [interiorMean, hi.ne, ↓reduceIte, mul_sub, sum_sub_distrib,
    ← sum_mul, mul_div_cancel₀ _ hb.ne']

private theorem comparison (hw : ∀ k < n, 0 < w k) (hs : MonotoneOn s (Set.Iio n))
    (hi : i + 1 < j) (hj : j < n) (y : ℝ) :
    let W := ∑ k ∈ Ico (i + 1) j, w k
    let B := ∑ k ∈ Ico (i + 1) j, observation w s y k
    let m := interiorMean (observation w s y) s i j
    s i ≤ m ∧ m ≤ s j ∧
      (W * gaussianPDFReal 0 1 (y - s i) ≤ B ∨ W * gaussianPDFReal 0 1 (y - s j) ≤ B) := by
  intro W B m
  have hh (k : ℕ) (hk : k ∈ Ico (i + 1) j) : s i ≤ s k ∧ s k ≤ s j := by
    obtain ⟨h, h'⟩ := mem_Ico.mp hk
    exact ⟨hs (show i < n by omega) (h'.trans hj) (by omega),
      hs (h'.trans hj) hj h'.le⟩
  have hp (k : ℕ) (hk : k ∈ Ico (i + 1) j) : 0 < observation w s y k :=
    mul_pos (hw k ((mem_Ico.mp hk).2.trans hj)) (gaussianPDFReal_pos _ _ _ one_ne_zero)
  have hb : 0 < B := sum_pos hp ⟨i + 1, mem_Ico.mpr ⟨le_rfl, hi⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [m, interiorMean, hi.ne, ↓reduceIte]
    rw [le_div_iff₀ hb, mul_sum]
    exact sum_le_sum fun k hk ↦ by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hh k hk).1 (hp k hk).le
  · simp only [m, interiorMean, hi.ne, ↓reduceIte]
    rw [div_le_iff₀ hb, mul_comm, sum_mul]
    exact sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hh k hk).2 (hp k hk).le
  · have hm (r : ℝ) (hr : ∀ k ∈ Ico (i + 1) j, (y - s k) ^ 2 ≤ (y - r) ^ 2) :
        W * gaussianPDFReal 0 1 (y - r) ≤ B := by
      unfold W B
      rw [sum_mul]
      refine sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_
        (hw k ((mem_Ico.mp hk).2.trans hj)).le
      rw [gaussianPDFReal_zero_one_eq, gaussianPDFReal_zero_one_eq]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [hr k hk]))
        (by positivity)
    rcases le_total (s i + s j) (2 * y) with h | h
    · left
      apply hm
      intro k hk
      obtain ⟨h₁, h₂⟩ := hh k hk
      linarith only [mul_nonneg (sub_nonneg.mpr h₁) (show 0 ≤ 2*y - s i - s k by
        linarith only [h, h₂])]
    · right
      apply hm
      intro k hk
      obtain ⟨h₁, h₂⟩ := hh k hk
      linarith only [mul_nonneg (sub_nonneg.mpr h₂) (show 0 ≤ s k + s j - 2*y by
        linarith only [h, h₁])]

/-- Every increment with nonempty interior is bounded by an integrable function
with total mass at most twice the displayed prefactor. -/
theorem increment_majorant (hw : ∀ k < n, 0 < w k) (hs : MonotoneOn s (Set.Iio n))
    (hi : i + 1 < j) (hj : j < n) :
    ∃ f : ℝ → ℝ, Integrable f volume ∧ (∫ y, f y) ≤ 2 ∧ (∀ y, 0 ≤ f y) ∧
      ∀ y, increment (observation w s y) s i j ≤
        w i * w j / (∑ k ∈ Ico (i + 1) j, w k) * (8 * (s j - s i)) * f y := by
  let W := ∑ k ∈ Ico (i + 1) j, w k
  let b := fun y ↦ ∑ k ∈ Ico (i + 1) j, observation w s y k
  let m := fun y ↦ interiorMean (observation w s y) s i j
  let h := fun k y ↦ W * gaussianPDFReal 0 1 (y - s k)
  let a := fun k y ↦ observation w s y k
  let g := fun y ↦ m y - s i
  let t := fun y ↦ s j - m y
  let F := fun y ↦ share (h j y) (b y) (a i y) - share (h i y) (b y) (a j y)
  let f := fun y ↦ shareRate (h i y) (b y) (a j y) (g y) (t y) +
    shareRate (h j y) (b y) (a i y) (t y) (g y)
  have hi' : i < n := by omega
  have hw' : 0 < W := sum_pos (fun k hk ↦ hw k ((mem_Ico.mp hk).2.trans hj))
    ⟨i + 1, mem_Ico.mpr ⟨le_rfl, hi⟩⟩
  have hh (k : ℕ) (y : ℝ) : 0 < h k y :=
    mul_pos hw' (gaussianPDFReal_pos _ _ _ one_ne_zero)
  have ha (k : ℕ) (hk : k < n) (y : ℝ) : 0 < a k y :=
    mul_pos (hw k hk) (gaussianPDFReal_pos _ _ _ one_ne_zero)
  have hb (y : ℝ) : 0 < b y := sum_pos (fun k hk ↦ ha k ((mem_Ico.mp hk).2.trans hj) y)
    ⟨i + 1, mem_Ico.mpr ⟨le_rfl, hi⟩⟩
  have hF (y : ℝ) : F y ∈ Set.Icc (-(1 : ℝ)) 1 := by
    obtain ⟨h₁,h₂⟩ := share_mem (hh j y) (hb y).le (ha i hi' y)
    obtain ⟨h₃,h₄⟩ := share_mem (hh i y) (hb y).le (ha j hj y)
    unfold F
    constructor <;> linarith only [h₁,h₂,h₃,h₄]
  have hf (y : ℝ) : 0 ≤ f y := by
    obtain ⟨hu, hv, -⟩ := comparison hw hs hi hj y
    have hg : 0 ≤ g y := sub_nonneg.mpr hu
    have ht : 0 ≤ t y := sub_nonneg.mpr hv
    exact add_nonneg
      (shareRate_nonneg (hh i y).le (hb y).le (ha j hj y).le hg ht)
      (shareRate_nonneg (hh j y).le (hb y).le (ha i hi' y).le ht hg)
  have hd (y : ℝ) : HasDerivAt F (f y) y := by
    have hd' : HasDerivAt b (b y * (m y - y)) y := mass_derivative hw s hi hj y
    have hl := share_derivative hw' (hw i hi') (hb y) hd' (s j) (s i)
    have hr := share_derivative hw' (hw j hj) (hb y) hd' (s i) (s j)
    convert! (hl.sub hr) using 1
    unfold f h a g t observation shareRate
    ring
  obtain ⟨hint, hsum⟩ := integral_of_bounded_primitive hd hF hf
  refine ⟨f, hint, hsum, hf, fun y ↦ ?_⟩
  have ho (k : ℕ) (hk : k < n) : 0 < observation w s y k := ha k hk y
  obtain ⟨hu,hv,hm⟩ := comparison hw hs hi hj y
  have hl (x : ℝ) : gaussianPDFReal 0 1 x ≤ 1 :=
    (gaussianPDFReal_zero_one_le x).trans (Dyadic.normalizer.2.trans (by norm_num))
  have hk := charge_le_changes (hw i hi') (hw j hj)
    (gaussianPDFReal_pos _ _ _ one_ne_zero) (hl (y - s i))
    (gaussianPDFReal_pos _ _ _ one_ne_zero) (hl (y - s j))
    hw' hm (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)
  rw [increment_eq_charge ho (by omega) hj]
  rw [show s j - s i = g y + t y by unfold g t; ring]
  exact hk

end

end Frontier.Benchmark.Truncation
