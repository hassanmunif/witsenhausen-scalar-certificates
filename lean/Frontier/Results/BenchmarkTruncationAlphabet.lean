/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.BenchmarkTruncation
import Mathlib.Data.Finset.Max

/-!
# Truncation for optimized signal alphabets

Replace any large first-stage moves by nearby admissible reference signals.
The saved control cost pays for a bounded decoder loss at the replaced indices.
The trial list may lose its order. Optimize against its fixed posterior decoder
on the finite set of trial signals to recover order without any extra cost.
This gives exponentially small truncation error for sufficiently rich alphabets,
including the entire real line.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace Frontier.Benchmark.Truncation

noncomputable section

/-- All ordered lists taking values in a common alphabet E. -/
def alphabet (n : ℕ) (E : Set ℝ) : Set (ℕ → ℝ) :=
  {s | MonotoneOn s (Set.Iio n) ∧ ∀ i < n, s i ∈ E}

variable {n p : ℕ} {w x s t q : ℕ → ℝ} {D U A c d : ℝ} {E : Set ℝ}

theorem alphabet_nonempty (hq : ∀ i < n, q i ∈ E) : (alphabet n E).Nonempty :=
  ⟨fun _ ↦ q 0, (fun _ _ _ _ _ ↦ le_rfl), fun i hi ↦ hq 0 (by omega)⟩

private theorem selector (hc : 0 < c) (r : ℝ → ℝ) (T : Finset ℝ) (hT : T.Nonempty) :
    ∃ f : ℝ → ℝ, Monotone f ∧ (∀ a, f a ∈ T) ∧
      ∀ a u, u ∈ T → c * (f a - a) ^ 2 + r (f a) ≤ c * (u - a) ^ 2 + r u := by
  let F (a u : ℝ) := c * (u - a) ^ 2 + r u
  choose f hf hmin using fun a ↦ T.exists_min_image (F a) hT
  refine ⟨f, ?_, hf, hmin⟩
  intro a b hab
  rcases hab.eq_or_lt with he | h
  · rw [he]
  by_contra! hrev
  have ha := hmin a (f b) (hf b)
  have hb := hmin b (f a) (hf a)
  unfold F at ha hb
  linarith only [ha, hb, mul_pos hc (mul_pos (sub_pos.mpr h) (sub_pos.mpr hrev))]

private theorem decoder_bound (hw : ∀ i < n, 0 < w i) (hs : MonotoneOn s (Set.Iio n))
    (t : ℕ → ℝ) :
    fullRisk n w s ≤ ∑ i ∈ range n, w i * gaussianCondRisk (posterior n w t) (s i) := by
  by_cases hn : n = 0
  · simp [hn, fullRisk]
  have hn' := Nat.pos_of_ne_zero hn
  obtain ⟨hg, hb⟩ := posterior_spec hw hn' t
  exact posterior_minimal hw hn' hs hg (le_refl (0 : ℝ))
    (B := ∑ i ∈ range n, |t i|) (fun y ↦ by simpa using hb y)

private theorem cost_improves (hw : ∀ i < n, 0 < w i) (hs : MonotoneOn s (Set.Iio n))
    (h : ∀ i < n, c * (s i - x i) ^ 2 + gaussianCondRisk (posterior n w t) (s i) ≤
      c * (t i - x i) ^ 2 + gaussianCondRisk (posterior n w t) (t i)) :
    c * energy n w x s + fullRisk n w s ≤ c * energy n w x t + fullRisk n w t := by
  refine (add_le_add le_rfl (decoder_bound hw hs t)).trans ?_
  unfold energy fullRisk
  rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i hi ↦ ?_
  rw [mul_left_comm, mul_left_comm c, ← mul_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (h i (mem_range.mp hi)) (hw i (mem_range.mp hi)).le

/-- One finite optimization step for the decoder of an arbitrary trial list
produces an ordered alphabet-valued list of no greater full cost. -/
theorem order_trial (hw : ∀ i < n, 0 < w i) (hx : MonotoneOn x (Set.Iio n))
    (hc : 0 < c) (ht : ∀ i < n, t i ∈ E) :
    ∃ s ∈ alphabet n E, c * energy n w x s + fullRisk n w s ≤
      c * energy n w x t + fullRisk n w t := by
  let T := insert (t 0) ((range n).image t)
  let r := gaussianCondRisk (posterior n w t)
  obtain ⟨f, hmono, hf, hmin⟩ := selector hc r T ⟨t 0, mem_insert_self _ _⟩
  let s (i : ℕ) := f (x i)
  have hs : MonotoneOn s (Set.Iio n) := fun _ hi _ hj h ↦ hmono (hx hi hj h)
  refine ⟨s, ⟨hs, ?_⟩, ?_⟩
  · intro i hi
    change f (x i) ∈ E
    rcases mem_insert.mp (hf (x i)) with he | h
    · rw [he]
      exact ht 0 (by omega)
    · obtain ⟨j, hj, he⟩ := mem_image.mp h
      rw [← he]
      exact ht j (mem_range.mp hj)
  · refine cost_improves hw hs fun i hi ↦ ?_
    exact hmin (x i) (t i) (mem_insert_of_mem (mem_image_of_mem t (mem_range.mpr hi)))

/-- The order restriction does not change the full optimum, even for an
unbounded or nonclosed alphabet. -/
theorem ordered_value (hw : ∀ i < n, 0 < w i) (hx : MonotoneOn x (Set.Iio n))
    (hc : 0 < c) (hq : ∀ i < n, q i ∈ E) :
    fullValue n c w x (alphabet n E) = fullValue n c w x {t | ∀ i < n, t i ∈ E} := by
  let S := {t : ℕ → ℝ | ∀ i < n, t i ∈ E}
  let F (s : ℕ → ℝ) := c * energy n w x s + fullRisk n w s
  have hS : S.Nonempty := ⟨q, hq⟩
  have hb (R : Set (ℕ → ℝ)) : BddBelow (F '' R) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨s, _, rfl⟩
    refine add_nonneg (mul_nonneg hc.le (energy_nonneg hw x s)) (sum_nonneg fun i hi ↦ ?_)
    exact mul_nonneg (hw i (mem_range.mp hi)).le (gaussianCondRisk_nonneg _ _)
  apply le_antisymm
  · refine le_csInf (hS.image F) ?_
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨s, hs, hh⟩ := order_trial hw hx hc (t := t) (E := E) ht
    exact (csInf_le (hb _) (Set.mem_image_of_mem F hs)).trans hh
  · refine le_csInf ((alphabet_nonempty hq).image F) ?_
    rintro _ ⟨s, hs, rfl⟩
    exact csInf_le (hb S) (Set.mem_image_of_mem F (show s ∈ S from hs.2))

/-- Extra debit if the reference signal is too far from the source. -/
def surcharge (c U A x q : ℝ) : ℝ :=
  max 0 ((1 + U) ^ 2 + c * (q - x) ^ 2 - c * A ^ 2)

private def repair (A : ℝ) (x s q : ℕ → ℝ) (i : ℕ) : ℝ :=
  if A ≤ |s i - x i| then q i else s i

private theorem repair_control (hw : ∀ i < n, 0 < w i) (hc : 0 < c) (hA : 0 ≤ A)
    (x s q : ℕ → ℝ) (U : ℝ) :
    c * energy n w x (repair A x s q) +
        (1 + U) ^ 2 * ∑ i ∈ (range n).filter (fun i ↦ A ≤ |s i - x i|), w i ≤
      c * energy n w x s + ∑ i ∈ range n, w i * surcharge c U A (x i) (q i) := by
  rw [energy, energy, sum_filter, mul_sum, mul_sum, mul_sum, ← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_le_sum fun i hi ↦ ?_
  have hw' := (hw i (mem_range.mp hi)).le
  unfold repair
  split_ifs with h
  · have hh : A ^ 2 ≤ (s i - x i) ^ 2 := by simpa using pow_le_pow_left₀ hA h 2
    have hu : (1 + U) ^ 2 + c * (q i - x i) ^ 2 - c * A ^ 2 ≤
        surcharge c U A (x i) (q i) := le_max_right _ _
    have hv : c * (q i - x i) ^ 2 + (1 + U) ^ 2 ≤
        c * (s i - x i) ^ 2 + surcharge c U A (x i) (q i) := by
      linarith only [hu, mul_le_mul_of_nonneg_left hh hc.le]
    linarith only [mul_le_mul_of_nonneg_left hv hw']
  · rw [mul_zero, add_zero]
    exact le_add_of_nonneg_right (mul_nonneg hw' (le_max_left _ _))

private theorem repair_risk (hw : ∀ i < n, 0 < w i) (hs : MonotoneOn s (Set.Iio n))
    (hU : 0 ≤ U) (hD : U ≤ D) (q : ℕ → ℝ)
    (hsep : ∀ i j, i + p ≤ j → j < n → 2 * (U + A) ≤ x j - x i) :
    fullRisk n w (repair A x s q) - retainedRisk n p D w s ≤
      32 * Real.exp (-(3 * U ^ 2 / 8)) * (∑ i ∈ range n, w i) +
        (1 + U) ^ 2 * ∑ i ∈ (range n).filter (fun i ↦ A ≤ |s i - x i|), w i := by
  refine replacement_integral hw hs hU hD (fun i ↦ A ≤ |s i - x i|)
    (fun _ _ h ↦ ite_eq_right h) ?_
  intro y i j hij hj hi hj'
  by_contra! h
  have ha := (abs_sub_le y (s i) (x i)).trans_lt (add_lt_add_of_le_of_lt hi h.1)
  have hb := (abs_sub_le y (s j) (x j)).trans_lt (add_lt_add_of_le_of_lt hj' h.2)
  linarith only [hsep i j hij hj, (abs_lt.mp ha).2, (abs_lt.mp hb).1]

/-- Optimizing over a common alphabet allows control savings at every distant
atom. An arbitrary reference list, with no order assumption, controls the debit. -/
theorem value_surcharge (hw : ∀ i < n, 0 < w i) (hx : MonotoneOn x (Set.Iio n))
    (hc : 0 < c) (hA : 0 ≤ A) (hU : 0 ≤ U) (hD : U ≤ D)
    (hsep : ∀ i j, i + p ≤ j → j < n → 2 * (U + A) ≤ x j - x i)
    (hq : ∀ i < n, q i ∈ E) :
    0 ≤ fullValue n c w x (alphabet n E) - retainedValue n p D c w x (alphabet n E) ∧
      fullValue n c w x (alphabet n E) - retainedValue n p D c w x (alphabet n E) ≤
        32 * Real.exp (-(3 * U ^ 2 / 8)) * (∑ i ∈ range n, w i) +
          ∑ i ∈ range n, w i * surcharge c U A (x i) (q i) := by
  let L := 32 * Real.exp (-(3 * U ^ 2 / 8)) * (∑ i ∈ range n, w i) +
    ∑ i ∈ range n, w i * surcharge c U A (x i) (q i)
  have h (s : ℕ → ℝ) (hs : s ∈ alphabet n E) :
      ∃ t ∈ alphabet n E, c * energy n w x t + fullRisk n w t ≤
        c * energy n w x s + retainedRisk n p D w s + (L + 0 * energy n w x s) := by
    have hmem (i : ℕ) (hi : i < n) : repair A x s q i ∈ E := by
      unfold repair
      split_ifs
      · exact hq i hi
      · exact hs.2 i hi
    obtain ⟨t, ht, hh⟩ := order_trial hw hx hc hmem
    refine ⟨t, ht, hh.trans ?_⟩
    unfold L
    linarith only [repair_control hw hc hA x s q U, repair_risk hw hs.1 hU hD q hsep]
  simpa only [zero_div, zero_mul, add_zero] using
    compare_witnesses hw (alphabet_nonempty hq) (fun _ hs ↦ hs.1) hc le_rfl h

/-- If the control saved at the threshold pays for the reference and the
clipped decoder, the only error is a Gaussian tail. -/
theorem value_alphabet (hw : ∀ i < n, 0 < w i) (hx : MonotoneOn x (Set.Iio n))
    (hc : 0 < c) (hA : 0 ≤ A) (hU : 0 ≤ U) (hD : U ≤ D)
    (hsep : ∀ i j, i + p ≤ j → j < n → 2 * (U + A) ≤ x j - x i)
    (hq : ∀ i < n, q i ∈ E)
    (hclose : ∀ i < n, (1 + U) ^ 2 + c * (q i - x i) ^ 2 ≤ c * A ^ 2) :
    0 ≤ fullValue n c w x (alphabet n E) - retainedValue n p D c w x (alphabet n E) ∧
      fullValue n c w x (alphabet n E) - retainedValue n p D c w x (alphabet n E) ≤
        32 * Real.exp (-(3 * U ^ 2 / 8)) * (∑ i ∈ range n, w i) := by
  have he : ∑ i ∈ range n, w i * surcharge c U A (x i) (q i) = 0 := by
    refine sum_eq_zero fun i hi ↦ ?_
    rw [surcharge, max_eq_left (sub_nonpos.mpr (hclose i (mem_range.mp hi))), mul_zero]
  simpa only [he, add_zero] using value_surcharge hw hx hc hA hU hD hsep hq

/-- Real signals with no order constraint in the full problem. The retained
problem is optimized over ordered lists. -/
theorem value_real (hw : ∀ i < n, 0 < w i) (hx : MonotoneOn x (Set.Iio n))
    (hc : 0 < c) (hA : 0 ≤ A) (hU : 0 ≤ U) (hD : U ≤ D)
    (hsep : ∀ i j, i + p ≤ j → j < n → 2 * (U + A) ≤ x j - x i)
    (hclose : (1 + U) ^ 2 ≤ c * A ^ 2) :
    0 ≤ fullValue n c w x Set.univ -
      retainedValue n p D c w x {s | MonotoneOn s (Set.Iio n)} ∧
    fullValue n c w x Set.univ - retainedValue n p D c w x {s | MonotoneOn s (Set.Iio n)} ≤
      32 * Real.exp (-(3 * U ^ 2 / 8)) * (∑ i ∈ range n, w i) := by
  have hq (i : ℕ) (_ : i < n) : x i ∈ (Set.univ : Set ℝ) := Set.mem_univ _
  have hh := value_alphabet hw hx hc hA hU hD hsep hq (fun _ _ ↦ by simpa using hclose)
  rw [ordered_value hw hx hc hq] at hh
  simpa [alphabet] using hh

/-- At the benchmark control price, a source window of physical width at least
10 + 12U suffices for the unrestricted optimized finite problem. -/
theorem value_benchmark (hw : ∀ i < n, 0 < w i) (hd : 0 < d)
    (hx : ∀ i j, i ≤ j → j < n → (j - i : ℕ) * d ≤ x j - x i)
    (hU : 0 ≤ U) (hD : U ≤ D) (hp : 10 + 12 * U ≤ p * d) :
    0 ≤ fullValue n (1 / 25) w x Set.univ -
      retainedValue n p D (1 / 25) w x {s | MonotoneOn s (Set.Iio n)} ∧
    fullValue n (1 / 25) w x Set.univ -
      retainedValue n p D (1 / 25) w x {s | MonotoneOn s (Set.Iio n)} ≤
      32 * Real.exp (-(3 * U ^ 2 / 8)) * (∑ i ∈ range n, w i) := by
  have hm : MonotoneOn x (Set.Iio n) := by
    intro i _ j hj hij
    exact sub_nonneg.mp (le_trans (by positivity) (hx i j hij hj))
  refine value_real hw hm (by norm_num) (by positivity : 0 ≤ 5 * (1 + U)) hU hD ?_ ?_
  · intro i j hij hj
    have he : (p : ℝ) ≤ ((j - i : ℕ) : ℝ) := by exact_mod_cast (show p ≤ j - i by omega)
    exact le_trans (by linarith only [hp]) ((mul_le_mul_of_nonneg_right he hd.le).trans
      (hx i j (by omega) hj))
  · exact le_of_eq (by ring)

private theorem posterior_range (hw : ∀ i < n, 0 < w i) (hn : 0 < n)
    (hs : ∀ i < n, |s i| ≤ A) (y : ℝ) : |posterior n w s y| ≤ A := by
  have hp (i : ℕ) (hi : i ∈ range n) : 0 < observation w s y i :=
    mul_pos (hw i (mem_range.mp hi)) (gaussianPDFReal_pos _ _ _ one_ne_zero)
  have hm : 0 < ∑ i ∈ range n, observation w s y i :=
    sum_pos hp ⟨0, mem_range.mpr hn⟩
  rw [posterior, abs_div, abs_of_pos hm, div_le_iff₀ hm, mul_comm, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi ↦ ?_)
  rw [abs_mul, abs_of_pos (hp i hi)]
  exact mul_le_mul_of_nonneg_left (hs i (mem_range.mp hi)) (hp i hi).le

private theorem bounded_risk (hw : ∀ i < n, 0 < w i) (hn : 0 < n)
    (hs : ∀ i < n, |s i| ≤ A) {u : ℝ} (hu : |u| ≤ A) :
    gaussianCondRisk (posterior n w s) u ≤ (2 * A) ^ 2 := by
  have hg := (posterior_spec hw hn s).1
  have hh (y : ℝ) : |posterior n w s y| ≤ 0 * |y| + A := by
    simpa using posterior_range hw hn hs y
  have hi := integrable_sq_sub_comp_add_of_linear_bound hg le_rfl hh u
  calc
    _ ≤ ∫ _z : ℝ, (2 * A) ^ 2 ∂gaussianReal 0 1 := by
      refine integral_mono hi (integrable_const _) fun z ↦ ?_
      have he : |u - posterior n w s (u + z)| ≤ 2 * A := by
        refine (abs_sub _ _).trans ?_
        rw [two_mul]
        exact add_le_add hu (posterior_range hw hn hs _)
      simpa using pow_le_pow_left₀ (abs_nonneg _) he 2
    _ = _ := by simp

private theorem force_right {a u r v : ℝ} (ha : 2 ≤ a) (hr : 0 ≤ r) (hv : v ≤ 1 / 2500)
    (h : (1 / 25) * (u - a) ^ 2 + r ≤ (1 / 25) * (1 / 100 - a) ^ 2 + v) :
    1 / 200 ≤ u := by
  by_contra! h'
  have h₁ : 1 / 200 ≤ 1 / 100 - u := by linarith
  have h₂ : 199 / 50 ≤ 2 * a - u - 1 / 100 := by linarith
  have hh := mul_le_mul h₁ h₂ (by norm_num) (by linarith)
  linarith only [h, hr, hv, hh]

/-- On a small bounded alphabet with both endpoints available, a single
optimization step separates the two outer parts of a unit source grid. The
positive source weights may be completely arbitrary. -/
theorem project_small_alphabet {q : ℕ} (hw : ∀ i < 2 * q + 1, 0 < w i)
    (hE : E ⊆ Set.Icc (-(1 / 100 : ℝ)) (1 / 100)) (hl : -(1 / 100 : ℝ) ∈ E)
    (hr : (1 / 100 : ℝ) ∈ E) (hs : s ∈ alphabet (2 * q + 1) E) :
    ∃ t ∈ alphabet (2 * q + 1) E,
      (∀ i, i + 2 ≤ q → t i ≤ -(1 / 200)) ∧
      (∀ i, q + 2 ≤ i → i < 2 * q + 1 → 1 / 200 ≤ t i) ∧
      (1 / 25) * energy (2 * q + 1) w (fun i : ℕ ↦ (i : ℝ) - q) t +
          fullRisk (2 * q + 1) w t ≤
        (1 / 25) * energy (2 * q + 1) w (fun i : ℕ ↦ (i : ℝ) - q) s +
          fullRisk (2 * q + 1) w s := by
  let n := 2 * q + 1
  let x (i : ℕ) := (i : ℝ) - q
  let T := insert (-(1 / 100 : ℝ)) (insert (1 / 100) ((range n).image s))
  let r := gaussianCondRisk (posterior n w s)
  have hL : -(1 / 100 : ℝ) ∈ T := mem_insert_self _ _
  have hR : (1 / 100 : ℝ) ∈ T := mem_insert_of_mem (mem_insert_self _ _)
  have hT (u : ℝ) (hu : u ∈ T) : u ∈ E := by
    rcases mem_insert.mp hu with he | h
    · rwa [he]
    rcases mem_insert.mp h with he | h'
    · rwa [he]
    obtain ⟨j, hj, rfl⟩ := mem_image.mp h'
    exact hs.2 j (mem_range.mp hj)
  have hsmall (u : ℝ) (hu : u ∈ E) : r u ≤ 1 / 2500 := by
    have hh (i : ℕ) (hi : i < n) : |s i| ≤ 1 / 100 := abs_le.mpr (hE (hs.2 i hi))
    exact (bounded_risk hw (Nat.succ_pos _) hh (abs_le.mpr (hE hu))).trans (by norm_num)
  obtain ⟨f, hmono, hf, hmin⟩ := selector (by norm_num : (0 : ℝ) < 1 / 25) r T ⟨_, hL⟩
  let t (i : ℕ) := f (x i)
  have ht : MonotoneOn t (Set.Iio n) := by
    intro i _ j _ hij
    have hh : (i : ℝ) ≤ j := by exact_mod_cast hij
    exact hmono (show x i ≤ x j by unfold x; linarith only [hh])
  refine ⟨t, ⟨ht, fun i _ ↦ hT _ (hf (x i))⟩, ?_, ?_, ?_⟩
  · intro i hi
    have hx : 2 ≤ -x i := by
      have hh : (i : ℝ) + 2 ≤ q := by exact_mod_cast hi
      unfold x
      linarith
    have he := hmin (x i) _ hL
    have hh : 1 / 200 ≤ -t i := by
      apply force_right hx (gaussianCondRisk_nonneg (posterior n w s) (t i)) (hsmall _ hl)
      change (1 / 25) * (-f (x i) - -x i) ^ 2 + r (f (x i)) ≤
        (1 / 25) * (1 / 100 - -x i) ^ 2 + r (-(1 / 100))
      linarith only [he]
    linarith
  · intro i hi _
    have hx : 2 ≤ x i := by
      have hh : (q : ℝ) + 2 ≤ i := by exact_mod_cast hi
      unfold x
      linarith
    exact force_right hx (gaussianCondRisk_nonneg _ _) (hsmall _ hr) (hmin (x i) _ hR)
  · refine cost_improves hw ht fun i hi ↦ ?_
    exact hmin (x i) (s i)
      (mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem s (mem_range.mpr hi))))

end

end Frontier.Benchmark.Truncation
