/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.BenchmarkQuadrature
public import Frontier.Results.BenchmarkVariance

/-!
# Relating the integer observation rule to a variance increment

Only directed mass inequalities on the relevant observation window are used.
An arbitrary number of coincident levels is allowed. The one-gap and two-gap
formulas use exact centroids instead of rounded weighted distances.
-/

@[expose] public section

open Finset

namespace Frontier.Benchmark.Quadrature

noncomputable section

private theorem unit_cast {a B c u v D : ℕ} (ha : 0 < a) (hc : 0 < c) (hD : 0 < D) :
    (↑(unit a B c u v D) : ℝ) ≤ charge a B c ((u : ℝ) / D) ((v : ℝ) / D) := by
  let d := (a + B + c) * (a + B) * (B + c) * D * D
  let t := a * c * (a * u * u * (B + c) + c * v * v * (a + B) +
    2 * u * v * (a + B) * (B + c))
  have hd : 0 < d := by unfold d; positivity
  calc
    _ ≤ (t : ℝ) / d := by
      rw [le_div_iff₀ (by positivity : 0 < (d : ℝ))]
      exact_mod_cast Nat.div_mul_le_self t d
    _ = _ := by
      unfold d t charge
      push_cast
      field_simp

private theorem charge_scale {P : ℝ} (hP : 0 < P) (h a b c u v : ℝ) :
    h ^ 2 / P * charge a b c u v =
      charge (a / P) (b / P) (c / P) (h * u) (h * v) := by
  unfold charge
  rw [← add_div, ← add_div, ← add_div, div_div_div_cancel_right₀ hP.ne',
    div_div_div_cancel_right₀ hP.ne']
  have hu : (a / P) * (c / P) / ((a + b + c) / P) = (a * c / (a + b + c)) / P := by
    rw [show (a / P) * (c / P) = (a * c / P) / P by ring,
      div_div_div_cancel_right₀ hP.ne']
    ring
  rw [hu]
  ring

/-- Sufficient inequalities for a single integer charge to lower-bound its real
counterpart at arbitrary positive mass and level scales. -/
theorem unit_le_charge {a b c u v D : ℕ} {A B C U V P h : ℝ}
    (hP : 0 < P) (hh : 0 < h) (ha : 0 < a) (hc : 0 < c) (hD : 0 < D)
    (hA : (a : ℝ) / P ≤ A) (hB₀ : 0 ≤ B) (hB : B ≤ (b : ℝ) / P) (hC : (c : ℝ) / P ≤ C)
    (hu : h * ((u : ℝ) / D) ≤ U) (hv : h * ((v : ℝ) / D) ≤ V) :
    h ^ 2 / P * unit a b c u v D ≤ charge A B C U V := by
  apply le_trans (mul_le_mul_of_nonneg_left (unit_cast ha hc hD) (by positivity))
  rw [charge_scale hP]
  exact charge_mono (by positivity) (by positivity) hB₀ hA hB hC
    (by positivity) (by positivity) hu hv

variable {q : Quadrature} {w s : ℕ → ℝ} {i j y n : ℕ} {o : List ℕ} {P h : ℝ}

/-- The data needed to validate a charge with no knowledge of the rest of the
path. The lower likelihood masses are positive on the sampled support. -/
structure Window (q : Quadrature) (w s : ℕ → ℝ) (P h : ℝ) (i j y : ℕ) (o : List ℕ) : Prop where
  /-- Index span. -/
  length : o.length = j - i
  /-- Strict index order permits repeated signal levels. -/
  lt : i < j
  /-- Level span. -/
  width : s j - s i = span o * h
  /-- Distances from the last level. -/
  offsets : ∀ r < o.length, s j - s (j - (r + 1)) = back o r * h
  /-- Directed masses at this observation. -/
  weights : ∀ k, i ≤ k → k ≤ j → ∀ z : ℕ, s k - s i = z * h →
    0 < q.lo k (q.index y z) ∧ (q.lo k (q.index y z) : ℝ) / P ≤ w k ∧
      w k ≤ (q.hi k (q.index y z) : ℝ) / P

namespace Window

variable (H : Window q w s P h i j y o)

include H

theorem front_eq (hs : MonotoneOn s (Set.Iio n)) (hj : j < n) (hh : 0 < h)
    {r : ℕ} (hr : r < o.length) :
    s (j - (r + 1)) - s i = front o r * h := by
  have h₁ := H.offsets r hr
  have h₂ := H.width
  have h₃ := H.length
  have h₄ := H.lt
  have hem := hs (show i < n by omega) (show j - (r + 1) < n by omega) (by omega)
  have he : back o r ≤ span o := by
    have hc : (back o r : ℝ) * h ≤ (span o : ℝ) * h := by linarith
    exact_mod_cast (le_of_mul_le_mul_right hc hh)
  rw [front, Nat.cast_sub he]
  linarith

private theorem reverse_sum (f : ℕ → ℝ) :
    ∑ k ∈ Ico (i + 1) j, f k =
      ∑ r ∈ range (o.length - 1), f (j - (r + 1)) := by
  have h₁ := H.length
  have h₂ := H.lt
  symm
  refine sum_bij' (fun r _ ↦ j - (r + 1)) (fun k _ ↦ j - (k + 1)) ?_ ?_ ?_ ?_ ?_
  · intro r hr
    rw [mem_range] at hr
    apply mem_Ico.mpr
    omega
  · intro k hk
    obtain ⟨hl, hu⟩ := mem_Ico.mp hk
    apply mem_range.mpr
    omega
  · intro r hr
    rw [mem_range] at hr
    omega
  · intro k hk
    obtain ⟨hl, hu⟩ := mem_Ico.mp hk
    omega
  · exact fun _ _ ↦ rfl

private theorem middle_ge (hs : MonotoneOn s (Set.Iio n)) (hj : j < n) (hh : 0 < h) :
    ∑ k ∈ Ico (i + 1) j, w k ≤ (q.middle j o y : ℝ) / P := by
  rw [H.reverse_sum, middle, interior, total_eq, Nat.cast_sum, sum_div]
  refine sum_le_sum fun r hr ↦ ?_
  have h₁ := H.length
  have h₂ := H.lt
  rw [mem_range] at hr
  have hf := H.front_eq hs hj hh (show r < o.length by omega)
  rw [mul_one]
  exact (H.weights _ (by omega) (by omega) _ hf).2.2

private theorem interior_le (hs : MonotoneOn s (Set.Iio n)) (hj : j < n)
    (hh : 0 < h) (dist : ℕ → ℕ) (d : ℕ → ℝ)
    (he : ∀ r < o.length - 1, d (j - (r + 1)) = dist r * h) :
    h * (q.interior q.lo j o y dist : ℝ) / P ≤ ∑ k ∈ Ico (i + 1) j, w k * d k := by
  rw [H.reverse_sum, interior, total_eq, Nat.cast_sum, mul_sum, sum_div]
  refine sum_le_sum fun r hr ↦ ?_
  have h₁ := H.length
  have h₂ := H.lt
  rw [mem_range] at hr
  have hf := H.front_eq hs hj hh (show r < o.length by omega)
  have hl := (H.weights _ (by omega) (by omega) _ hf).2.1
  rw [he _ hr, Nat.cast_mul]
  convert mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (dist r : ℝ) * h) using 1
  ring

private theorem small (hw : ∀ k < n, 0 < w k) (hj : j < n) (hk : o.length ≤ 2) :
    interiorMean w s i j = s (j - 1) := by
  have hj' := H.lt
  have hl := H.length
  rcases Nat.eq_or_lt_of_le hj' with he | h
  · have he' : i + 1 = j := he
    rw [interiorMean, ite_eq_left he', show j - 1 = i by omega]
  · have hi : j = i + 1 + 1 := by omega
    rw [interiorMean, ite_eq_right (by omega : i + 1 ≠ j), hi, Nat.add_sub_cancel]
    simp only [sum_Ico_succ_top le_rfl, Ico_self, sum_empty, zero_add]
    have hpos := hw (i + 1) (by omega)
    field_simp

private theorem large (hw : ∀ k < n, 0 < w k) (hs : MonotoneOn s (Set.Iio n))
    (hj : j < n) (hh : 0 < h) (hP : 0 < P) (hk : 2 < o.length) :
    0 < q.middle j o y ∧
    h * ((q.interior q.lo j o y (front o) : ℝ) / q.middle j o y) ≤
      interiorMean w s i j - s i ∧
    h * ((q.interior q.lo j o y (back o) : ℝ) / q.middle j o y) ≤
      s j - interiorMean w s i j := by
  have hl := H.length
  have hij : i + 1 < j := by omega
  let B := ∑ k ∈ Ico (i + 1) j, w k
  let m := interiorMean w s i j
  have hB : 0 < B := sum_pos (fun k hk' ↦ hw k ((mem_Ico.mp hk').2.trans hj))
    ⟨i + 1, mem_Ico.mpr ⟨le_rfl, hij⟩⟩
  have hle : B ≤ (q.middle j o y : ℝ) / P := H.middle_ge hs hj hh
  have hmid : 0 < q.middle j o y := by
    have := (div_pos_iff_of_pos_right hP).mp (hB.trans_le hle)
    exact_mod_cast this
  have hm : (∑ k ∈ Ico (i + 1) j, w k * s k) = B * m := by
    dsimp only [m, interiorMean]
    rw [ite_eq_right hij.ne]
    change _ = B * (_ / B)
    field_simp
  have cvt {t : ℕ} {u : ℝ} (hu : h * t / P ≤ B * u) :
      h * ((t : ℝ) / q.middle j o y) ≤ u := by
    have hu' : 0 ≤ u := nonneg_of_mul_nonneg_right (le_trans (by positivity) hu) hB
    have hh' := hu.trans (mul_le_mul_of_nonneg_right hle hu')
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hP] at hh'
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : (0 : ℝ) < q.middle j o y), mul_comm u]
    exact hh'
  refine ⟨hmid, cvt ?_, cvt ?_⟩
  · apply le_trans (H.interior_le hs hj hh (front o) (fun k ↦ s k - s i)
      (fun r hr ↦ H.front_eq hs hj hh (by omega)))
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hm]
    exact le_rfl
  · apply le_trans (H.interior_le hs hj hh (back o) (fun k ↦ s j - s k)
      (fun r hr ↦ H.offsets r (by omega)))
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hm]
    exact le_rfl

/-- At one sample the integer charge, rescaled to physical units, never exceeds
the increment at the exact likelihood masses. -/
theorem sample_le (hw : ∀ k < n, 0 < w k) (hs : MonotoneOn s (Set.Iio n))
    (hj : j < n) (hh : 0 < h) (hP : 0 < P) :
    h ^ 2 / P * q.sample j o y ≤ increment w s i j := by
  have hl := H.length
  have hij := H.lt
  obtain ⟨ha, ha', _⟩ := H.weights i le_rfl hij.le 0 (by simp)
  obtain ⟨hc, hc', _⟩ := H.weights j hij.le le_rfl _ H.width
  have hb : 0 ≤ ∑ k ∈ Ico (i + 1) j, w k :=
    sum_nonneg fun k hk ↦ (hw k ((mem_Ico.mp hk).2.trans hj)).le
  have hb' := H.middle_ge hs hj hh
  rw [sample, show j - o.length = i by omega, increment_eq_charge hw hij hj,
    divisor, leftNum, rightNum]
  by_cases hk : o.length ≤ 2
  · rw [ite_eq_left hk, ite_eq_left hk, ite_eq_left hk, H.small hw hj hk]
    refine unit_le_charge hP hh ha hc (by decide) ha' hb hb' hc' ?_ ?_
    · rw [Nat.cast_one, div_one, mul_comm, H.front_eq hs hj hh (by omega : 0 < o.length)]
    · rw [Nat.cast_one, div_one, mul_comm, H.offsets 0 (by omega)]
  · rw [ite_eq_right hk, ite_eq_right hk, ite_eq_right hk]
    obtain ⟨hd, hd₁, hd₂⟩ := H.large hw hs hj hh hP (by omega)
    exact unit_le_charge hP hh ha hc hd ha' hb hb' hc' hd₁ hd₂

end Window

end

end Frontier.Benchmark.Quadrature
