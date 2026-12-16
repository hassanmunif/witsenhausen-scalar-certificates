/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import control_lean.Witsenhausen.Model
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Ordered weighted observations

At a fixed observation the weights may include the likelihood. The variance of every
contiguous interval is unnormalized. Its mixed difference at two endpoints depends on
the interior only through its mass and centroid. This gives nonnegative charges indexed
by pairs of endpoints and permits any subset of these charges to be retained.
-/

@[expose] public section

open Finset

namespace Frontier.Benchmark

noncomputable section

/-- Least weighted squared loss for the levels in the half-open interval `[i,j)`. -/
def scatter (w s : ℕ → ℝ) (i j : ℕ) : ℝ :=
  (∑ k ∈ Ico i j, w k * s k ^ 2) - (∑ k ∈ Ico i j, w k * s k) ^ 2 /
    (∑ k ∈ Ico i j, w k)

/-- Contribution with endpoints `i` and `j`, both included. -/
def increment (w s : ℕ → ℝ) (i j : ℕ) : ℝ :=
  scatter w s i (j + 1) - scatter w s i j -
    (scatter w s (i + 1) (j + 1) - scatter w s (i + 1) j)

/-- Centroid strictly between the two indices, using the left level for an empty interior. -/
def interiorMean (w s : ℕ → ℝ) (i j : ℕ) : ℝ :=
  if i + 1 = j then s i else (∑ k ∈ Ico (i + 1) j, w k * s k) /
    (∑ k ∈ Ico (i + 1) j, w k)

/-- Two endpoint masses `A,C`, interior mass `B` and distances `g,t` to its centroid. -/
def charge (A B C g t : ℝ) : ℝ :=
  A * C / (A + B + C) * (A / (A + B) * g ^ 2 + C / (B + C) * t ^ 2 + 2 * g * t)

private lemma sum_split (f : ℕ → ℝ) {i j : ℕ} (h : i < j) :
    ∑ k ∈ Ico i j, f k = f i + ∑ k ∈ Ico (i + 1) j, f k := by
  rw [sum_Ico_eq_sub _ h.le, sum_Ico_eq_sub _ h, sum_range_succ]
  ring

private lemma mass_pos {w : ℕ → ℝ} {n i j : ℕ} (hw : ∀ k < n, 0 < w k)
    (h : i < j) (hj : j ≤ n) : 0 < ∑ k ∈ Ico i j, w k :=
  sum_pos (fun k hk ↦ hw k ((mem_Ico.mp hk).2.trans_le hj))
    ⟨i, mem_Ico.mpr ⟨le_rfl, h⟩⟩

private lemma mean_spec {w s : ℕ → ℝ} {n i j : ℕ} (hw : ∀ k < n, 0 < w k)
    (h : i < j) (hj : j < n) :
    (∑ k ∈ Ico (i + 1) j, w k * s k) =
        (∑ k ∈ Ico (i + 1) j, w k) * interiorMean w s i j ∧
    (∑ k ∈ Ico (i + 1) j, w k * s k) ^ 2 / (∑ k ∈ Ico (i + 1) j, w k) =
        (∑ k ∈ Ico (i + 1) j, w k) * interiorMean w s i j ^ 2 := by
  rcases Nat.eq_or_lt_of_le h with he | hl
  · simp [← he]
  · have hm := mass_pos hw hl hj.le
    unfold interiorMean
    simp only [hl.ne, ↓reduceIte]
    constructor <;> field_simp

private lemma mean_bounds {w s : ℕ → ℝ} {n i j : ℕ} (hw : ∀ k < n, 0 < w k)
    (hs : MonotoneOn s (Set.Iio n)) (h : i < j) (hj : j < n) :
    s i ≤ interiorMean w s i j ∧ interiorMean w s i j ≤ s j := by
  rcases Nat.eq_or_lt_of_le h with he | hl
  · have hi : i + 1 = j := he
    simp only [interiorMean, hi, ↓reduceIte, le_refl, true_and]
    exact hs (h.trans hj) hj h.le
  · have hm := mass_pos hw hl hj.le
    simp only [interiorMean, hl.ne, ↓reduceIte]
    rw [le_div_iff₀ hm, div_le_iff₀ hm, mul_sum, mul_comm (s j), sum_mul]
    constructor
    · refine sum_le_sum fun k hk ↦ ?_
      obtain ⟨hik, hkj⟩ := mem_Ico.mp hk
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hs (h.trans hj) (hkj.trans hj) (by omega))
        (hw k (hkj.trans hj)).le
    · refine sum_le_sum fun k hk ↦ ?_
      have hkj := (mem_Ico.mp hk).2
      exact mul_le_mul_of_nonneg_left (hs (hkj.trans hj) hj hkj.le) (hw k (hkj.trans hj)).le

private lemma charge_algebra {A B C : ℝ} (ha : 0 < A) (hb : 0 ≤ B) (hc : 0 < C)
    (x m z : ℝ) :
    (A * x + B * m) ^ 2 / (A + B) + (B * m + C * z) ^ 2 / (B + C) -
      (A * x + B * m + C * z) ^ 2 / (A + B + C) - B * m ^ 2 =
        charge A B C (m - x) (z - m) := by
  unfold charge
  field_simp
  ring

/-- For every pair of endpoints the interior collapses to its centroid. This includes
adjacent endpoints and repeated levels. No ordering assumption is needed for the identity. -/
theorem increment_eq_charge {w s : ℕ → ℝ} {n i j : ℕ} (hw : ∀ k < n, 0 < w k)
    (h : i < j) (hj : j < n) :
    increment w s i j = charge (w i) (∑ k ∈ Ico (i + 1) j, w k) (w j)
      (interiorMean w s i j - s i) (s j - interiorMean w s i j) := by
  obtain ⟨hm, hm₂⟩ := mean_spec (s := s) hw h hj
  have hb : 0 ≤ ∑ k ∈ Ico (i + 1) j, w k :=
    sum_nonneg fun k hk ↦ (hw k ((mem_Ico.mp hk).2.trans hj)).le
  rw [← charge_algebra (hw i (h.trans hj)) hb (hw j hj)]
  unfold increment scatter
  rw [hm₂]
  have hij : i + 1 ≤ j := h
  simp only [sum_Ico_succ_top h.le, sum_Ico_succ_top hij, sum_split _ h, hm]
  ring

/-- Every mixed interval increment is nonnegative for ordered levels. -/
theorem increment_nonneg {w s : ℕ → ℝ} {n i j : ℕ} (hw : ∀ k < n, 0 < w k)
    (hs : MonotoneOn s (Set.Iio n)) (h : i < j) (hj : j < n) :
    0 ≤ increment w s i j := by
  rw [increment_eq_charge hw h hj]
  have ha := hw i (h.trans hj)
  have hc := hw j hj
  have hb : 0 ≤ ∑ k ∈ Ico (i + 1) j, w k :=
    sum_nonneg fun k hk ↦ (hw k ((mem_Ico.mp hk).2.trans hj)).le
  obtain ⟨hx, hz⟩ := mean_bounds hw hs h hj
  have hg := sub_nonneg.mpr hx
  have ht := sub_nonneg.mpr hz
  unfold charge
  positivity

/-- Directed rounding of a positive increment. Endpoint masses and both distances
are rounded down, while the interior mass is rounded up. -/
theorem charge_mono {a b c A B C g t G T : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hB : 0 ≤ B) (haA : a ≤ A) (hBb : B ≤ b) (hcC : c ≤ C)
    (hg : 0 ≤ g) (ht : 0 ≤ t) (hgG : g ≤ G) (htT : t ≤ T) :
    charge a b c g t ≤ charge A B C G T := by
  have hA := ha.trans_le haA
  have hC := hc.trans_le hcC
  have hb := hB.trans hBb
  have h₁ : a / (a + b) ≤ A / (A + B) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_le_mul haA hBb hB hA.le]
  have h₂ : c / (b + c) ≤ C / (B + C) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_le_mul hcC hBb hB hC.le]
  have h₃ : a * c / (a + b + c) ≤ A * C / (A + B + C) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have h₄ := mul_le_mul (mul_le_mul haA hcC hc.le hA.le) hBb hB (mul_pos hA hC).le
    nlinarith only [h₄, mul_le_mul_of_nonneg_left hcC (mul_pos ha hA).le,
      mul_le_mul_of_nonneg_left haA (mul_pos hc hC).le]
  unfold charge
  refine mul_le_mul h₃ (add_le_add (add_le_add ?_ ?_) ?_) (by positivity) (by positivity)
  · exact mul_le_mul h₁ (by gcongr) (sq_nonneg _) (by positivity)
  · exact mul_le_mul h₂ (by gcongr) (sq_nonneg _) (by positivity)
  · have hG := hg.trans hgG
    gcongr

private lemma scatter_single (w s : ℕ → ℝ) (j : ℕ) (hw : 0 < w j) :
    scatter w s j (j + 1) = 0 := by
  simp only [scatter, sum_Ico_succ_top le_rfl, Ico_self, sum_empty, zero_add]
  rw [sub_eq_zero, eq_div_iff hw.ne']
  ring

/-- Each interval is included exactly once. -/
theorem sum_increment {w s : ℕ → ℝ} {n : ℕ} (hw : ∀ k < n, 0 < w k) :
    ∑ j ∈ range n, ∑ i ∈ range j, increment w s i j = scatter w s 0 n := by
  calc
    _ = ∑ j ∈ range n, (scatter w s 0 (j + 1) - scatter w s 0 j) := by
      refine sum_congr rfl fun j hj ↦ ?_
      unfold increment
      rw [sum_range_sub' (fun i ↦ scatter w s i (j + 1) - scatter w s i j),
        scatter_single w s j (hw j (mem_range.mp hj))]
      simp [scatter]
    _ = _ := by
      rw [sum_range_sub (scatter w s 0)]
      simp [scatter]

/-- Arbitrary local lower estimates, including zero on any discarded intervals, can
be added and compared to the squared loss of a single decoder action. -/
theorem sum_le_loss {w s : ℕ → ℝ} {n : ℕ} (hw : ∀ k < n, 0 < w k)
    (hs : MonotoneOn s (Set.Iio n)) (z : ℝ) (c : ℕ → ℕ → ℝ)
    (hc : ∀ j < n, ∀ i < j, c i j = 0 ∨ c i j ≤ increment w s i j) :
    ∑ j ∈ range n, ∑ i ∈ range j, c i j ≤ ∑ i ∈ range n, w i * (s i - z) ^ 2 := by
  calc
    _ ≤ ∑ j ∈ range n, ∑ i ∈ range j, increment w s i j := by
      refine sum_le_sum fun j hj ↦ sum_le_sum fun i hi ↦ ?_
      rcases hc j (mem_range.mp hj) i (mem_range.mp hi) with he | hl
      · rw [he]
        exact increment_nonneg hw hs (mem_range.mp hi) (mem_range.mp hj)
      · exact hl
    _ = scatter w s 0 n := sum_increment hw
    _ ≤ _ := by
      by_cases hn : n = 0
      · simp [hn, scatter]
      have hm := mass_pos hw (Nat.pos_of_ne_zero hn) le_rfl
      rw [Nat.Ico_zero_eq_range] at hm
      unfold scatter
      rw [Nat.Ico_zero_eq_range]
      have hid : ∑ i ∈ range n, w i * (s i - z) ^ 2 =
          (∑ i ∈ range n, w i * s i ^ 2) - 2 * (∑ i ∈ range n, w i * s i) * z +
            (∑ i ∈ range n, w i) * z ^ 2 := by
        simp only [sum_mul, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun i _ ↦ by ring
      rw [hid]
      have he := sq_nonneg ((∑ i ∈ range n, w i * s i) - (∑ i ∈ range n, w i) * z)
      field_simp
      nlinarith only [he]

end

end Frontier.Benchmark
