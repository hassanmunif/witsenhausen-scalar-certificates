/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.BenchmarkSource

/-!
# Uniform interpolation for finite source rules

Clip the two outside hats at the boundary of the source interval. Interior
knot masses still use both sides of the triangle. Each interpolation error
is at most one quarter of the squared spacing, without a tail assumption.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Witsenhausen Finset

namespace Frontier.Benchmark

/-- Node with index i on a uniform grid starting at a. -/
def knot (a q : ℝ) (i : ℕ) : ℝ := a + i * q

/-- Unit-height triangular interpolation weight of radius q at the origin. -/
noncomputable def tent (q t : ℝ) : ℝ := max (1 - |t| / q) 0

/-- Source weights are used only between the outermost knots. -/
noncomputable def meshHat (a q : ℝ) (n i : ℕ) (x : ℝ) : ℝ :=
  (Set.Icc a (knot a q n)).indicator (fun y ↦ tent q (y - knot a q i)) x

variable {a q x t : ℝ} {i j n : ℕ}

private theorem next_knot (a q : ℝ) (i : ℕ) :
    knot a q (i + 1) = knot a q i + q := by
  simp [knot, add_mul, add_assoc]

private theorem knot_mono (a : ℝ) (hq : 0 < q) : Monotone (knot a q) := by
  intro i j hij
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hq.le) a

private theorem cell (hn : 0 < n) (hx : x ∈ Set.Icc a (knot a q n)) :
    ∃ j < n, x ∈ Set.Icc (knot a q j) (knot a q (j + 1)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : knot a q n ≤ x
    · exact ⟨n, by omega, h, hx.2⟩
    · have hpos : 0 < n := by
        by_contra! hle
        have hn0 : n = 0 := by omega
        exact h (by simpa [knot, hn0] using hx.1)
      obtain ⟨j, hj, hjx⟩ := ih hpos ⟨hx.1, le_of_not_ge h⟩
      exact ⟨j, by omega, hjx⟩

private theorem tent_zero (hq : 0 < q) (ht : q ≤ |t|) : tent q t = 0 := by
  exact max_eq_right (sub_nonpos.mpr ((le_div_iff₀ hq).mpr (by simpa using ht)))

private theorem tent_missed (hq : 0 < q) (hx : x ∈ Set.Icc (knot a q j) (knot a q (j + 1)))
    (hi : i ∉ ({j, j + 1} : Finset ℕ)) : tent q (x - knot a q i) = 0 := by
  simp only [mem_insert, mem_singleton, not_or] at hi
  apply tent_zero hq
  rcases Nat.lt_or_ge i j with hij | hij
  · have h := (knot_mono a hq (show i + 1 ≤ j by omega)).trans hx.1
    rw [next_knot] at h
    exact le_trans (by linarith : q ≤ x - knot a q i) (le_abs_self _)
  · have h := hx.2.trans (knot_mono a hq (show j + 1 ≤ i - 1 by omega))
    have he : knot a q (i - 1) + q = knot a q i := by
      rw [← next_knot, Nat.sub_add_cancel (by omega)]
    exact le_trans (by linarith : q ≤ -(x - knot a q i)) (neg_le_abs _)

private theorem interpolation (hq : 0 < q) (hj : j < n)
    (hx : x ∈ Set.Icc (knot a q j) (knot a q (j + 1)))
    (hx' : x ∈ Set.Icc a (knot a q n)) (f : ℕ → ℝ) :
    ∑ i ∈ range (n + 1), meshHat a q n i x * f i =
      (1 - (x - knot a q j)/q) * f j + (x - knot a q j)/q * f (j + 1) := by
  have hsub : ({j, j + 1} : Finset ℕ) ⊆ range (n + 1) := by
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rw [mem_range]
    omega
  have hzero (i : ℕ) (_ : i ∈ range (n + 1)) (hi : i ∉ ({j, j + 1} : Finset ℕ)) :
      meshHat a q n i x * f i = 0 := by
    rw [meshHat, Set.indicator_of_mem hx', tent_missed hq hx hi, zero_mul]
  have hx₀ := hx.1
  have hx₁ := hx.2
  have hc : x ≤ knot a q j + q := by rwa [next_knot] at hx₁
  rw [← sum_subset hsub hzero, sum_pair (by omega : j ≠ j + 1)]
  simp only [meshHat, Set.indicator_of_mem hx', tent, abs_of_nonneg (sub_nonneg.mpr hx₀),
    abs_of_nonpos (sub_nonpos.mpr hx₁)]
  have hl : 0 ≤ 1 - (x - knot a q j)/q :=
    sub_nonneg.mpr ((div_le_iff₀ hq).mpr (by linarith))
  have hr : 1 - -(x - knot a q (j + 1))/q = (x - knot a q j)/q := by
    rw [next_knot]
    field_simp
    ring
  rw [max_eq_left hl, hr, max_eq_left (div_nonneg (sub_nonneg.mpr hx₀) hq.le)]

/-- The allocated first moment has no bias, and the second moment is bounded
even when the source lies outside the retained interval. -/
theorem mesh_moments (a : ℝ) (hq : 0 < q) (hn : 0 < n) (x : ℝ) :
    (∑ i ∈ range (n + 1), meshHat a q n i x) ≤ 1 ∧
    (∑ i ∈ range (n + 1), meshHat a q n i x * (knot a q i - x)) = 0 ∧
    (∑ i ∈ range (n + 1), meshHat a q n i x * (knot a q i - x)^2) ≤ q^2/4 := by
  by_cases hx : x ∈ Set.Icc a (knot a q n)
  · obtain ⟨j, hj, hjx⟩ := cell hn hx
    have e := interpolation hq hj hjx hx
    refine ⟨?_, ?_, ?_⟩
    · have he := e (fun _ ↦ 1)
      simp only [mul_one] at he
      linarith
    · rw [e (fun i ↦ knot a q i - x), next_knot]
      field_simp
      ring
    · rw [e (fun i ↦ (knot a q i - x)^2), next_knot]
      have he : (1 - (x - knot a q j)/q) * (knot a q j - x)^2 +
          (x - knot a q j)/q * (knot a q j + q - x)^2 =
          q^2/4 - (x - knot a q j - q/2)^2 := by
        field_simp
        ring
      rw [he]
      exact sub_le_self _ (sq_nonneg _)
  · simpa [meshHat, Set.indicator_of_notMem hx] using (show 0 ≤ q ^ 2 / 4 by positivity)

/-- Clipped triangular weights are nonnegative. -/
theorem meshHat_nonneg (a q : ℝ) (n i : ℕ) (x : ℝ) :
    0 ≤ meshHat a q n i x := by
  by_cases hx : x ∈ Set.Icc a (knot a q n)
  · simpa only [meshHat, Set.indicator_of_mem hx, tent] using
      (le_max_right (1 - |x - knot a q i| / q) 0)
  · simp [meshHat, Set.indicator_of_notMem hx]

private theorem meshHat_measurable (a q : ℝ) (n i : ℕ) :
    Measurable (meshHat a q n i) := by
  unfold meshHat tent
  apply Measurable.indicator _ measurableSet_Icc
  fun_prop

/-- A clipped triangular weight is integrable under every source Gaussian. -/
theorem meshHat_integrable (a : ℝ) (hq : 0 < q) (n i : ℕ) (σ : ℝ) :
    Integrable (meshHat a q n i) (stateMeasure σ) := by
  refine (integrable_const (1 : ℝ)).mono'
    (meshHat_measurable a q n i).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (meshHat_nonneg _ _ _ _ _)]
  by_cases hx : x ∈ Set.Icc a (knot a q n)
  · rw [meshHat, Set.indicator_of_mem hx, tent]
    exact max_le (sub_le_self _ (by positivity)) zero_le_one
  · simp [meshHat, Set.indicator_of_notMem hx]

/-- Every interior weight is the full tent, including the two adjacent cells. -/
theorem meshHat_interior (a : ℝ) (hq : 0 < q) (hi : 0 < i) (hin : i < n) :
    meshHat a q n i = fun x ↦ tent q (x - knot a q i) := by
  funext x
  by_cases hx : x ∈ Set.Icc a (knot a q n)
  · exact Set.indicator_of_mem hx _
  rw [meshHat, Set.indicator_of_notMem hx]
  symm
  apply tent_zero hq
  by_cases h : a ≤ x
  · have hh : knot a q n < x := lt_of_not_ge (fun hx' ↦ hx ⟨h, hx'⟩)
    have h' := (knot_mono a hq (show i + 1 ≤ n from hin)).trans hh.le
    rw [next_knot] at h'
    exact le_trans (by linarith : q ≤ x - knot a q i) (le_abs_self _)
  · have h' := knot_mono a hq (show 0 + 1 ≤ i from hi)
    rw [next_knot] at h'
    have hz : knot a q 0 = a := by simp [knot]
    exact le_trans (by linarith : q ≤ -(x - knot a q i)) (neg_le_abs _)

/-- The interpolation error of a finite uniform mesh is integrable. -/
theorem mesh_integrable (a : ℝ) (hq : 0 < q) (hn : 0 < n) (σ : ℝ) :
    Integrable (fun x ↦ ∑ i ∈ range (n + 1),
      meshHat a q n i x * (knot a q i - x) ^ 2) (stateMeasure σ) := by
  refine (integrable_const (q ^ 2 / 4)).mono' ?_ (ae_of_all _ fun x ↦ ?_)
  · apply Measurable.aestronglyMeasurable
    refine Finset.measurable_sum _ fun i _ ↦ ?_
    exact (meshHat_measurable a q n i).mul (measurable_const.sub measurable_id |>.pow_const 2)
  · rw [Real.norm_eq_abs, abs_of_nonneg (sum_nonneg fun i _ ↦
      mul_nonneg (meshHat_nonneg a q n i x) (sq_nonneg _))]
    exact (mesh_moments a hq hn x).2.2

/-- A concrete finite rule with two unused endpoints. Its hypotheses on weights
use only integrals of untruncated triangles, even for the first and last
retained nodes. -/
noncomputable def uniformRule (σ a : ℝ) (hq : 0 < q) (hn : 0 < n) (w : ℕ → ℝ)
    (hl : w 0 = 0) (hr : w n = 0)
    (hw : ∀ i, 0 < i → i < n → w i ≤
      ∫ x, tent q (x - knot a q i) ∂stateMeasure σ) :
    SourceRule σ (range (n + 1)) (knot a q) w (q ^ 2 / 4) where
  hat := meshHat a q n
  nonneg i _ := meshHat_nonneg a q n i
  budget x := (mesh_moments a hq hn x).1
  center x := (mesh_moments a hq hn x).2.1
  integrable i _ := meshHat_integrable a hq n i σ
  mass i hi := by
    have hpos : 0 ≤ ∫ x, meshHat a q n i x ∂stateMeasure σ :=
      integral_nonneg fun x ↦ meshHat_nonneg a q n i x
    rw [mem_range] at hi
    by_cases h₁ : i = 0
    · exact (show w i = 0 by rw [h₁, hl]).le.trans hpos
    by_cases h₂ : i = n
    · exact (show w i = 0 by rw [h₂, hr]).le.trans hpos
    rw [meshHat_interior a hq (by omega : 0 < i) (by omega : i < n)]
    exact hw i (by omega) (by omega)
  moment := mesh_integrable a hq hn σ
  error := by
    refine le_trans (integral_mono (mesh_integrable a hq hn σ)
      (integrable_const (q ^ 2 / 4)) (fun x ↦ (mesh_moments a hq hn x).2.2)) ?_
    simp

end Frontier.Benchmark
