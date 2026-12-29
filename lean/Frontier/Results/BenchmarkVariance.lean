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
The variance may also be built up by adding one level at a time. This version permits
zero weights and compares each new level to a block of the most recent ones.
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

/-- The scatter never exceeds the squared loss of a single decoder action. Weights
may vanish. -/
theorem scatter_le {w : ℕ → ℝ} {n : ℕ} (hw : ∀ k < n, 0 ≤ w k) (s : ℕ → ℝ) (z : ℝ) :
    scatter w s 0 n ≤ ∑ i ∈ range n, w i * (s i - z) ^ 2 := by
  have hw' : ∀ i ∈ range n, 0 ≤ w i := fun i hi ↦ hw i (mem_range.mp hi)
  unfold scatter
  rw [Nat.Ico_zero_eq_range]
  rcases (sum_nonneg hw').eq_or_lt with h | hm
  · have h₀ := (sum_eq_zero_iff_of_nonneg hw').mp h.symm
    have hz (f : ℕ → ℝ) : ∑ i ∈ range n, w i * f i = 0 :=
      sum_eq_zero fun i hi ↦ by rw [h₀ i hi, zero_mul]
    simp [hz, ← h]
  have hid : ∑ i ∈ range n, w i * (s i - z) ^ 2 =
      (∑ i ∈ range n, w i * s i ^ 2) - 2 * (∑ i ∈ range n, w i * s i) * z +
        (∑ i ∈ range n, w i) * z ^ 2 := by
    simp only [sum_mul, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  rw [hid]
  have he := sq_nonneg ((∑ i ∈ range n, w i * s i) - (∑ i ∈ range n, w i) * z)
  field_simp
  nlinarith only [he]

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
    _ ≤ _ := scatter_le (fun k hk ↦ (hw k hk).le) s z

/-- Variance added by the level `j` to the levels in `[b,j)`. It is zero if either
part has no mass. -/
def recent (w s : ℕ → ℝ) (b j : ℕ) : ℝ :=
  w j * (∑ k ∈ Ico b j, w k * (s j - s k)) ^ 2 /
    ((∑ k ∈ Ico b j, w k) * ((∑ k ∈ Ico b j, w k) + w j))

theorem recent_nonneg {w : ℕ → ℝ} {b j : ℕ} (hw : ∀ k ≤ j, 0 ≤ w k) (s : ℕ → ℝ) :
    0 ≤ recent w s b j := by
  have hm : 0 ≤ ∑ k ∈ Ico b j, w k := sum_nonneg fun k hk ↦ hw k (mem_Ico.mp hk).2.le
  have hj := hw j le_rfl
  unfold recent
  positivity

/-- The variance of the first levels grows by exactly this amount. -/
theorem scatter_succ {w : ℕ → ℝ} {j : ℕ} (hw : ∀ k ≤ j, 0 ≤ w k) (s : ℕ → ℝ) :
    scatter w s 0 (j + 1) = scatter w s 0 j + recent w s 0 j := by
  have hw' : ∀ k ∈ Ico 0 j, 0 ≤ w k := fun k hk ↦ hw k (mem_Ico.mp hk).2.le
  have hj := hw j le_rfl
  unfold scatter recent
  simp only [sum_Ico_succ_top (Nat.zero_le j), mul_sub, sum_sub_distrib, ← sum_mul]
  rcases (sum_nonneg hw').eq_or_lt with h | hm
  · have h₀ := (sum_eq_zero_iff_of_nonneg hw').mp h.symm
    have hz (f : ℕ → ℝ) : ∑ i ∈ Ico 0 j, w i * f i = 0 :=
      sum_eq_zero fun i hi ↦ by rw [h₀ i hi, zero_mul]
    simp only [hz, ← h]
    rcases hj.eq_or_lt with h' | h'
    · simp [← h']
    · field_simp
      ring
  · field_simp
    ring

/-- Mass at distance at least `g` cannot reduce the additional variance if the
centroid of the present mass is within `g`. -/
theorem excess_mono {c P Z a Q g : ℝ} (hc : 0 ≤ c) (hP : 0 ≤ P) (hZ : 0 ≤ Z) (ha : 0 ≤ a)
    (hZg : Z ≤ g * P) (hQ : g * a ≤ Q) :
    c * Z ^ 2 / (P * (P + c)) ≤ c * (Z + Q) ^ 2 / ((P + a) * (P + a + c)) := by
  rcases hP.eq_or_lt with rfl | hP
  · simp only [zero_mul, div_zero]
    positivity
  have h₁ : Z * a ≤ Q * P := by
    nlinarith only [mul_le_mul_of_nonneg_right hZg ha, mul_le_mul_of_nonneg_right hQ hP.le]
  have hQ₀ : 0 ≤ Q := by
    by_contra! h
    nlinarith only [mul_neg_of_neg_of_pos h hP, h₁, mul_nonneg hZ ha]
  have h₂ : Z * (P + a) ≤ (Z + Q) * P := by linarith only [h₁]
  have h₃ : Z * (P + a + c) ≤ (Z + Q) * (P + c) := by
    linarith only [h₁, mul_nonneg hQ₀ hc]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h := mul_le_mul_of_nonneg_left (mul_le_mul h₂ h₃ (by positivity) (by positivity)) hc
  linarith only [h]

/-- The oldest levels only increase the variance added by the last one. -/
theorem recent_le {w s : ℕ → ℝ} {b j : ℕ} (hw : ∀ k ≤ j, 0 ≤ w k)
    (hs : MonotoneOn s (Set.Iic j)) (hb : b ≤ j) : recent w s b j ≤ recent w s 0 j := by
  have hd {k l : ℕ} (hkl : k ≤ l) (hl : l ≤ j) : s j - s l ≤ s j - s k :=
    sub_le_sub_left (hs (hkl.trans hl) hl hkl) _
  have hd₀ {k : ℕ} (hk : k ≤ j) : 0 ≤ s j - s k := sub_nonneg.mpr (hs hk Set.self_mem_Iic hk)
  have hu (f : ℕ → ℝ) : ∑ k ∈ Ico 0 j, f k = ∑ k ∈ Ico b j, f k + ∑ k ∈ Ico 0 b, f k := by
    rw [add_comm, sum_Ico_consecutive _ (Nat.zero_le b) hb]
  unfold recent
  rw [hu, hu]
  refine excess_mono (g := s j - s b) (hw j le_rfl)
    (sum_nonneg fun k hk ↦ hw k (mem_Ico.mp hk).2.le)
    (sum_nonneg fun k hk ↦ mul_nonneg (hw k (mem_Ico.mp hk).2.le) (hd₀ (mem_Ico.mp hk).2.le))
    (sum_nonneg fun k hk ↦ hw k ((mem_Ico.mp hk).2.le.trans hb)) ?_ ?_
  · rw [mul_sum]
    refine sum_le_sum fun k hk ↦ ?_
    obtain ⟨h₁, h₂⟩ := mem_Ico.mp hk
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hd h₁ h₂.le) (hw k h₂.le)
  · rw [mul_sum]
    refine sum_le_sum fun k hk ↦ ?_
    have h := (mem_Ico.mp hk).2.le
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hd h hb) (hw k (h.trans hb))

/-- Each level may be compared to any block of levels right before it. The sum of
the additional variances is at most the loss of a single decoder action. -/
theorem sum_recent_le {w s : ℕ → ℝ} {n : ℕ} (hw : ∀ k < n, 0 ≤ w k)
    (hs : MonotoneOn s (Set.Iio n)) {b : ℕ → ℕ} (hb : ∀ j, b j ≤ j) (z : ℝ) :
    ∑ j ∈ range n, recent w s (b j) j ≤ ∑ i ∈ range n, w i * (s i - z) ^ 2 := by
  refine le_trans ?_ (scatter_le hw s z)
  calc
    _ ≤ ∑ j ∈ range n, (scatter w s 0 (j + 1) - scatter w s 0 j) := by
      refine sum_le_sum fun j hj ↦ ?_
      have hw' : ∀ k ≤ j, 0 ≤ w k := fun k hk ↦ hw k (hk.trans_lt (mem_range.mp hj))
      rw [scatter_succ hw', add_sub_cancel_left]
      exact recent_le hw' (hs.mono fun k hk ↦ lt_of_le_of_lt hk (mem_range.mp hj)) (hb j)
    _ = _ := by
      rw [sum_range_sub (scatter w s 0)]
      simp [scatter]

end

end Frontier.Benchmark
