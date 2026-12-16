/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.BenchmarkVariance

/-!
# Bounding an interval increment by two changes of likelihood ratios

Each endpoint is compared with the list obtained by omitting it. In the
half of the line closer to the right endpoint, the interior mass dominates
the left density times the interior prior. That half admits a particularly
simple bound by the derivative of one probability. The reverse bound
applies on the other half. Both bounds are linear in the span of signals.
-/

@[expose] public section

namespace Frontier.Benchmark.Truncation

noncomputable section

/-- Weight of an additional endpoint in a mixture with two other masses. -/
def share (H B C : ℝ) : ℝ := H / (H + (B + C))

/-- Magnitude of the derivative of the endpoint weight. Distances are
measured from the additional endpoint to the interior centroid and from
that centroid to the opposite endpoint. -/
def shareRate (H B C g t : ℝ) : ℝ :=
  H * ((B + C) * g + C * t) / (H + (B + C)) ^ 2

variable {a b x z W H A B C g t : ℝ}

theorem share_mem (hh : 0 < H) (hb : 0 ≤ B) (hc : 0 < C) :
    share H B C ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by unfold share; positivity, (div_le_one (by positivity)).mpr (by linarith)⟩

theorem shareRate_nonneg (hh : 0 ≤ H) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hg : 0 ≤ g) (ht : 0 ≤ t) : 0 ≤ shareRate H B C g t := by
  unfold shareRate
  positivity

private theorem factor (ha : 0 < A) (hb : 0 ≤ B) (hc : 0 < C)
    (hg : 0 ≤ g) (ht : 0 ≤ t) :
    A / (A + B) * g ^ 2 + C / (B + C) * t ^ 2 + 2 * g * t ≤
      2 * (g + t) * (g + C / (B + C) * t) := by
  have he : A / (A + B) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hc' : 0 ≤ C / (B + C) := by positivity
  linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg g), sq_nonneg g,
    mul_nonneg hc' (sq_nonneg t), mul_nonneg hc' (mul_nonneg hg ht)]

private theorem one_end (ha : 0 < a) (hb : 0 < b) (hx : 0 < x)
    (hz : 0 < z) (hz' : z ≤ 1) (hw : 0 < W) (h : W * x ≤ B)
    (hg : 0 ≤ g) (ht : 0 ≤ t) :
    charge (a * x) B (b * z) g t ≤
      a * b / W * (8 * (g + t)) * shareRate (W * x) B (b * z) g t := by
  have hp := mul_pos ha hx
  have hq := mul_pos hb hz
  have hB := (mul_pos hw hx).le.trans h
  have hd : 0 < B + b * z := by positivity
  have h₁ : a * x * (b * z) / (a * x + B + b * z) ≤ a * x * b / (B + b * z) := by
    refine div_le_div₀ (by positivity) ?_ hd ?_
    · exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hb.le hz') hp.le
    · linarith only [hp]
  have h₂ : (W * x + (B + b * z)) ^ 2 ≤ 4 * (B + b * z) ^ 2 := by
    have hl := pow_le_pow_left₀ (by positivity : 0 ≤ W * x + (B + b * z))
      (show W * x + (B + b * z) ≤ 2 * (B + b * z) by linarith only [h, hq]) 2
    linarith only [hl]
  let d := (B + b * z) * g + b * z * t
  have hd' : 0 ≤ d := by unfold d; positivity
  have h₃ : W * x * d / (4 * (B + b * z) ^ 2) ≤ shareRate (W * x) B (b * z) g t :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) h₂
  unfold charge
  refine (mul_le_mul h₁ (factor hp hB hq hg ht) (by positivity) (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₃ (by positivity))
  unfold d
  apply le_of_eq
  field_simp
  ring

/-- At each observation one of the two lower bounds on the interior mass
suffices. The sum of both rates is convenient when integrating. -/
theorem charge_le_changes (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hx' : x ≤ 1)
    (hz : 0 < z) (hz' : z ≤ 1) (hw : 0 < W) (h : W * x ≤ B ∨ W * z ≤ B)
    (hg : 0 ≤ g) (ht : 0 ≤ t) :
    charge (a * x) B (b * z) g t ≤ a * b / W * (8 * (g + t)) *
      (shareRate (W * x) B (b * z) g t + shareRate (W * z) B (a * x) t g) := by
  rcases h with h | h
  · have h₀ := shareRate_nonneg (mul_pos hw hz).le ((mul_pos hw hx).le.trans h)
      (mul_pos ha hx).le ht hg
    exact (one_end ha hb hx hz hz' hw h hg ht).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right h₀) (by positivity))
  · have h₀ := shareRate_nonneg (mul_pos hw hx).le ((mul_pos hw hz).le.trans h)
      (mul_pos hb hz).le hg ht
    have hh := one_end hb ha hz hx hx' hw h ht hg
    rw [mul_comm b a, add_comm t g] at hh
    have he : charge (a * x) B (b * z) g t = charge (b * z) B (a * x) t g := by
      unfold charge
      ring
    exact he.le.trans (hh.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left h₀) (by positivity)))

end

end Frontier.Benchmark.Truncation
