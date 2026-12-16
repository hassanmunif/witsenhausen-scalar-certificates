/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.ScalarTables

/-!
# The same integer source weights at two source variances

The 78 entries are unchanged. Only the rational arguments of the two cubic
coefficients and the directed exponential depend on the source scale.
-/

@[expose] public section

open Frontier.Benchmark Frontier.Benchmark.Generic

namespace Paper5.Example

noncomputable section

open QuarticTrial

/-- Numerator of the common spacing. -/
def dNum : ℕ := 18809186749
/-- Denominator of the common spacing. -/
def dDen : ℕ := 18742124875

private theorem d_eq : grid.d = (dNum : ℝ) / dDen := by
  norm_num [Grid.d, Grid.b, Grid.t, Grid.h, grid, dNum, dDen]

/-- Absolute index times the numerator of the common spacing. -/
def xNum (i : ℕ) : ℕ := dNum * Inputs.gap i grid.half

private theorem x_abs (i : ℕ) : |grid.x i| = (xNum i : ℝ) / dDen := by
  rw [Grid.x, d_eq, abs_mul, abs_of_pos (by norm_num [dNum, dDen] : (0 : ℝ) < (dNum : ℝ) / dDen),
    xNum, Nat.cast_mul, Inputs.gap_cast]
  ring

/-- Only the distance denominator changes when the source scale changes. -/
def source (m : ℕ) : Source where
  half := grid.half
  d := grid.d
  scale := grid.P
  num := fun i ↦ 5 * xNum i
  den := dDen * m
  weight := grid.prior

private def u (i : ℕ) : ℤ := ((i : ℤ) - grid.half) * (dNum : ℤ) ^ 2
private def v (m : ℕ) : ℤ := 2 * (m : ℤ) ^ 2 * (dDen : ℤ) ^ 2
private def tiltDen (m : ℕ) : ℤ := 6 * (v m) ^ 3

private def tiltNum (m j i : ℕ) : ℤ :=
  if j = 0 then 6 * v m ^ 3 + 6 * u i * v m ^ 2 + 3 * u i ^ 2 * v m + u i ^ 3
  else 6 * v m ^ 3 + 2 * u i * v m ^ 2 - u i ^ 2 * v m - u i ^ 3

private theorem tilt_eq {m : ℕ} (hm : 0 < m) (j i : ℕ) :
    (source m).coefficient m j i = (tiltNum m j i : ℝ) / tiltDen m := by
  change Grid.tilt j (grid.x i * grid.d / (2 * (m : ℝ) ^ 2)) = _
  rw [Grid.x, d_eq]
  have hd : 0 < dDen := by decide
  unfold Grid.tilt tiltNum tiltDen u v
  split_ifs <;> push_cast <;> field_simp <;> ring

private abbrev Agreement (m : ℕ) : Prop :=
  ∀ j : Fin 2, ∀ i : Fin 39, 0 ≤ tiltNum m j i ∧
    (grid.priorLo j i : ℤ) * tiltDen m ≤
      (Dyadic.sourceLo grid.P (5 * xNum i) (dDen * m) : ℤ) * tiltNum m j i

private theorem covers {m : ℕ} (hm : 5 ≤ m) (ha : Agreement m) : (source m).Covers m := by
  have hm' : 0 < m := lt_of_lt_of_le (by decide : 0 < 5) hm
  have hd : 0 < dDen := by decide
  have hd' : 0 < (tiltDen m : ℝ) := by
    unfold tiltDen v
    positivity
  have hp : 0 < (grid.P : ℝ) := Nat.cast_pos.mpr spec.P_pos
  refine ⟨spec.d_pos, ?_, spec.P_pos, Nat.mul_pos hd hm', ?_, ?_, ?_⟩
  · have hm₀ : (5 : ℝ) ≤ m := by exact_mod_cast hm
    change grid.d ^ 2 / 4 ≤ 2 * (m : ℝ) ^ 2
    nlinarith only [spec.d_sq, hm₀, sq_nonneg ((m : ℝ) - 5)]
  · intro i _
    change (grid.x i) ^ 2 * 50 ≤
      ((↑(5 * xNum i : ℕ) : ℝ) / ↑(dDen * m : ℕ)) ^ 2 * (2 * (m : ℝ) ^ 2)
    rw [← sq_abs, x_abs]
    push_cast
    apply le_of_eq
    field_simp
    ring
  · intro j hj i hi
    have hz := (ha ⟨j, hj⟩ ⟨i, hi⟩).1
    rw [tilt_eq hm']
    exact div_nonneg (by exact_mod_cast hz) hd'.le
  · intro j hj i hi
    have he := (ha ⟨j, hj⟩ ⟨i, hi⟩).2
    have ht : (grid.priorLo j i : ℝ) * tiltDen m ≤
        (Dyadic.sourceLo grid.P (5 * xNum i) (dDen * m) : ℝ) * tiltNum m j i := by
      exact_mod_cast he
    refine ⟨(spec.prior_pos hj hi).le, ?_⟩
    rw [tilt_eq hm', div_mul_div_comm]
    change (grid.priorLo j i : ℝ) / grid.P ≤
      ((Dyadic.sourceLo grid.P (5 * xNum i) (dDen * m) : ℝ) * tiltNum m j i) /
        ((grid.P : ℝ) * tiltDen m)
    calc
      _ = ((grid.priorLo j i : ℝ) * tiltDen m) / ((grid.P : ℝ) * tiltDen m) := by
        field_simp
      _ ≤ _ := div_le_div_of_nonneg_right ht (by positivity)

-- The kernel evaluates 78 fixed-point exponentials for each source scale.
set_option maxHeartbeats 6000000 in
-- Finite induction runs the full directed exponential at all 78 entries.
set_option maxRecDepth 8192 in
/-- The arithmetic source checks at standard deviation five. -/
theorem covers_five : (source 5).Covers 5 := by
  simpa only [Nat.cast_ofNat] using covers (m := 5) le_rfl (by decide +kernel)

set_option maxHeartbeats 6000000 in
-- Finite induction runs the full directed exponential at all 78 entries.
set_option maxRecDepth 8192 in
/-- A second source scale using the identical prior table. -/
theorem covers_six : (source 6).Covers 6 := by
  simpa only [Nat.cast_ofNat] using covers (m := 6) (by decide) (by decide +kernel)

end

end Paper5.Example
