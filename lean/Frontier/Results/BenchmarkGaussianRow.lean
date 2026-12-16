/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.BenchmarkCubic

/-!
# Uniform Gaussian tails for translated source rows

On a mesh of width d at most two, a comparison with a pair of geometric
series gives a bound independent of the number and location of the cells.
Both cubic priors inherit this estimate. In particular the factor from
the length cutoff is exponentially small in the squared physical radius.
-/

@[expose] public section

open Finset Real

namespace Frontier.Benchmark.Truncation

noncomputable section

private def gate (R x : ℝ) : ℝ := exp (-(max (x - R) 0) / 10)

private lemma gate_pos (R x : ℝ) : 0 < gate R x := exp_pos _

private lemma gate_le (R x : ℝ) : gate R x ≤ 1 := by
  have h := le_max_right (x - R) (0 : ℝ)
  exact exp_le_one_iff.mpr (by linarith)

private lemma gate_antitone (R : ℝ) : Antitone (gate R) := by
  intro x y h
  have ht := max_le_max (sub_le_sub h (le_refl R)) (le_refl (0 : ℝ))
  exact exp_le_exp.mpr (by linarith)

private lemma pay {R d x : ℝ} (hd : 0 < d) (hx : R ≤ x) :
    d * exp (-(x - R) / 10) ≤ (d + 10) * (gate R x - gate R (x + d)) := by
  have hm := mul_le_mul_of_nonneg_right (add_one_le_exp (d / 10))
    (exp_pos (-(d / 10))).le
  rw [← exp_add, add_neg_cancel, exp_zero] at hm
  rw [gate, gate, max_eq_left (sub_nonneg.mpr hx),
    max_eq_left (show 0 ≤ x + d - R by linarith),
    show -(x + d - R) / 10 = -(x - R) / 10 + -(d / 10) by ring, exp_add]
  linarith only [mul_le_mul_of_nonneg_left hm (exp_pos (-(x - R) / 10)).le]

private def diff (R d x : ℝ) : ℝ := gate R x - gate R (d - x)

private lemma diff_pay {R d : ℝ} (hd : 0 < d) (x : ℝ) :
    (if R ≤ |x| then d * exp (-(|x| - R) / 10) else 0) ≤
      (d + 10) * (diff R d x - diff R d (x + d)) := by
  have h₀ := gate_antitone R (show x ≤ x + d by linarith)
  have h₁ := gate_antitone R (show -x ≤ -x + d by linarith)
  have a := mul_le_mul_of_nonneg_left h₀ (show 0 ≤ d + 10 by linarith)
  have b := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ d + 10 by linarith)
  rw [diff, diff, show d - x = -x + d by ring, show d - (x + d) = -x by ring]
  split_ifs with h
  · rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx] at h ⊢
      linarith only [pay hd h, b]
    · rw [abs_of_nonpos hx] at h ⊢
      linarith only [pay hd h, a]
  · linarith only [a, b]

private lemma shift_bound {R d x : ℝ} (hd : 0 < d) (h₂ : d ≤ 2)
    (hR : 0 ≤ R) (hx : R ≤ |x|) :
    exp ((-x ^ 2 + |x| * d) / 50) ≤
      4 / 3 * exp ((-R ^ 2 + R * d) / 50) * exp (-(|x| - R) / 10) := by
  have he : exp (1 / 4) ≤ 4 / 3 := by
    have hm := mul_le_mul_of_nonneg_left (add_one_le_exp (-(1 / 4)))
      (exp_pos (1 / 4)).le
    rw [← exp_add, add_neg_cancel, exp_zero] at hm
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he
    (exp_pos _).le) (exp_pos _).le)
  rw [← exp_add, ← exp_add]
  apply exp_le_exp.mpr
  have hs := sq_nonneg (2 * (|x| - R) - (d + 5))
  have hu : (d + 5) ^ 2 ≤ 7 ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) _
  nlinarith only [hs, hu, mul_nonneg hR (sub_nonneg.mpr hx), sq_abs x]

/-- A Gaussian comparison for finite rows. The tail bound also applies to rows
that start or end inside the excluded central interval. -/
theorem gaussian_tail {n : ℕ} {R d : ℝ} {w x : ℕ → ℝ} (hd : 0 < d) (h₂ : d ≤ 2)
    (hR : 0 ≤ R) (hx : ∀ i, x (i + 1) = x i + d)
    (hw : ∀ i < n, w i ≤ exp ((-(x i) ^ 2 + |x i| * d) / 50)) :
    d * ∑ i ∈ (range n).filter (fun i ↦ R ≤ |x i|), w i ≤
      32 * exp ((-R ^ 2 + R * d) / 50) := by
  let c := 4 / 3 * exp ((-R ^ 2 + R * d) / 50)
  let F (i : ℕ) := c * (d + 10) * diff R d (x i)
  have hc : 0 ≤ c := by unfold c; positivity
  have hp (i : ℕ) (hi : i < n) :
      d * (if R ≤ |x i| then w i else 0) ≤ F i - F (i + 1) := by
    have he := mul_le_mul_of_nonneg_left (diff_pay (R := R) hd (x i)) hc
    refine le_trans ?_ (he.trans_eq ?_)
    · split_ifs with h
      · have hb := mul_le_mul_of_nonneg_left
          ((hw i hi).trans (shift_bound hd h₂ hR h)) hd.le
        exact hb.trans_eq (by unfold c; ring)
      · simp
    · unfold F
      rw [hx]
      ring
  have hu (i : ℕ) : diff R d (x i) ∈ Set.Icc (-1 : ℝ) 1 := by
    unfold diff
    constructor
    · linarith only [gate_pos R (x i), gate_le R (d - x i)]
    · linarith only [gate_le R (x i), gate_pos R (d - x i)]
  rw [sum_filter, mul_sum]
  refine (sum_le_sum (fun i hi ↦ hp i (mem_range.mp hi))).trans ?_
  rw [sum_range_sub']
  unfold F
  rw [← mul_sub]
  have hb : (d + 10) * (diff R d (x 0) - diff R d (x n)) ≤ 24 := by
    nlinarith only [hd, h₂, (hu 0).2, (hu n).1]
  convert mul_le_mul_of_nonneg_left hb hc using 1
  · ring
  · unfold c
    ring

private lemma tilt_upper (a : ℕ) (v : ℝ) : Generic.Grid.tilt a v ≤ exp |v| := by
  refine le_trans ?_ (Generic.Grid.cubic_le_exp _)
  have hc : -(v ^ 3) ≤ |v| ^ 3 := by rw [← abs_pow]; exact neg_le_abs _
  have hu : v ^ 3 ≤ |v| ^ 3 := by rw [← abs_pow]; exact le_abs_self _
  rw [Generic.Grid.tilt, sq_abs]
  split_ifs
  · linarith only [hu, le_abs_self v]
  · linarith only [hc, sq_nonneg v, abs_nonneg v, le_abs_self v]

/-- The two exact rational priors obey the same Gaussian comparison and have
a common tail estimate, uniformly in the source horizon and the grid scale. -/
theorem cubic_tail {G : Generic.Grid} (H : G.Spec) (C : G.Cubic) (hd : G.d ≤ 2)
    {a : ℕ} (ha : a < 2) {R : ℝ} (hR : 0 ≤ R) :
    G.d * ∑ i ∈ (range G.n).filter (fun i ↦ R ≤ |G.x i|), G.prior a i ≤
      32 * exp ((-R ^ 2 + R * G.d) / 50) := by
  refine gaussian_tail H.d_pos hd hR ?_ ?_
  · intro i
    unfold Generic.Grid.x
    push_cast
    ring
  · intro i hi
    refine (C a ha i hi).trans ?_
    refine (mul_le_mul_of_nonneg_left (tilt_upper _ _) (exp_pos _).le).trans ?_
    rw [← exp_add, abs_div, abs_mul, abs_of_pos H.d_pos, abs_of_pos (by norm_num : (0 : ℝ) < 50)]
    exact le_of_eq (by congr 1; ring)

end

end Frontier.Benchmark.Truncation
