/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.BenchmarkCheckPrice
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# A finite integer rule for each observation interval

The input list gives distances from the final level to each earlier level,
newest first. Relative positions permit one check to serve many histories.
Only a consecutive subinterval of samples need be evaluated for a claimed
floor. No hypothesis about the remaining samples is required.
-/

@[expose] public section

open Finset

namespace Frontier.Benchmark

/-- Grid sizes and directed likelihood tables, with a common implicit scale. -/
structure Quadrature where
  /-- Subdivisions of one signal step. -/
  M : ℕ
  /-- Radius of a retained observation window in sample steps. -/
  W : ℕ
  /-- Lower likelihood mass by stage and absolute observation distance. -/
  lo : ℕ → ℕ → ℕ
  /-- Upper likelihood mass by stage and absolute observation distance. -/
  hi : ℕ → ℕ → ℕ

namespace Quadrature

/-- Natural-number sum for reduction in the kernel. -/
def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => f k + total f k

theorem total_eq (f : ℕ → ℕ) (n : ℕ) : total f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, sum_range_succ, Nat.add_comm]

/-- Integer division rounds the charge down. If an endpoint vanishes,
the quotient is zero, including any case with denominator zero. -/
def unit (a B c u v D : ℕ) : ℕ :=
  (a * c * (a * u * u * (B + c) + c * v * v * (a + B) +
    2 * u * v * (a + B) * (B + c))) /
    ((a + B + c) * (a + B) * (B + c) * D * D)

/-- Gap from the first to the last level. -/
def span (o : List ℕ) : ℕ := o.getLastD 0

/-- Distance of the interior level with reverse index r from the last level. -/
def back (o : List ℕ) (r : ℕ) : ℕ := o.getD r 0

/-- Distance of the same level from the first. -/
def front (o : List ℕ) (r : ℕ) : ℕ := span o - back o r

variable (q : Quadrature)

/-- The absolute sample coordinate relative to the center of the likelihood. -/
def index (y z : ℕ) : ℕ :=
  let a := y - q.M * z
  (q.W - a) + (a - q.W)

/-- Weighted sum over the interior, enumerated from right to left. -/
def interior (f : ℕ → ℕ → ℕ) (i : ℕ) (o : List ℕ) (y : ℕ) (dist : ℕ → ℕ) : ℕ :=
  total (fun r ↦ f (i - (r + 1)) (q.index y (front o r)) * dist r) (o.length - 1)

/-- An upper bound for interior mass. -/
def middle (i : ℕ) (o : List ℕ) (y : ℕ) : ℕ :=
  q.interior q.hi i o y (fun _ ↦ 1)

/-- Lower numerator for the distance from the left endpoint to the centroid. -/
def leftNum (i : ℕ) (o : List ℕ) (y : ℕ) : ℕ :=
  if o.length ≤ 2 then front o 0 else q.interior q.lo i o y (front o)

/-- Lower numerator for the distance from the centroid to the right endpoint. -/
def rightNum (i : ℕ) (o : List ℕ) (y : ℕ) : ℕ :=
  if o.length ≤ 2 then back o 0 else q.interior q.lo i o y (back o)

/-- No mass division is needed when there is at most one interior level. -/
def divisor (i : ℕ) (o : List ℕ) (y : ℕ) : ℕ :=
  if o.length ≤ 2 then 1 else q.middle i o y

/-- The nonnegative integer charge at one sample. -/
def sample (i : ℕ) (o : List ℕ) (y : ℕ) : ℕ :=
  unit (q.lo (i - o.length) (q.index y 0)) (q.middle i o y)
    (q.lo i (q.index y (span o))) (q.leftNum i o y) (q.rightNum i o y) (q.divisor i o y)

/-- Sum over a consecutive subinterval. -/
def partialSum (i : ℕ) (o : List ℕ) (first count : ℕ) : ℕ :=
  total (fun y ↦ q.sample i o (first + y)) count

theorem partialSum_eq (i : ℕ) (o : List ℕ) (first count : ℕ) :
    q.partialSum i o first count = ∑ y ∈ Ico first (first + count), q.sample i o y := by
  rw [partialSum, total_eq, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]

/-- Integer charge over all retained observations for this interval. -/
def delta (i : ℕ) (o : List ℕ) : ℕ :=
  q.partialSum i o (q.M * span o) (2 * q.W + 1 - q.M * span o) / (125 * q.M)

/-- Verify a proposed lower bound on one charge using a contiguous sample window. -/
def check (r : ChargeRow) : Bool :=
  decide (q.M * span r.offsets ≤ r.first) &&
  decide (r.first + r.count ≤ 2 * q.W + 1) &&
  decide (r.lower ≤ q.partialSum r.stage r.offsets r.first r.count / (125 * q.M))

theorem delta_eq (i : ℕ) (o : List ℕ) :
    q.delta i o = (∑ y ∈ Ico (q.M * span o) (2 * q.W + 1), q.sample i o y) /
      (125 * q.M) := by
  rw [delta, partialSum_eq]
  by_cases h : q.M * span o ≤ 2 * q.W + 1
  · rw [Nat.add_sub_of_le h]
  · rw [Nat.sub_eq_zero_of_le (by omega), add_zero, Ico_self,
      Ico_eq_empty_of_le (by omega : 2 * q.W + 1 ≤ q.M * span o)]

/-- Dropping observations outside the tested window is sound for every table. -/
theorem check_sound {r : ChargeRow} (hc : q.check r = true) :
    r.lower ≤ q.delta r.stage r.offsets := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, partialSum_eq] at hc
  rw [delta_eq]
  refine hc.2.trans (Nat.div_le_div_right (sum_le_sum_of_subset_of_nonneg ?_ ?_))
  · intro y hy
    exact mem_Ico.mpr ⟨hc.1.1.trans (mem_Ico.mp hy).1, (mem_Ico.mp hy).2.trans_le hc.1.2⟩
  · exact fun _ _ _ ↦ Nat.zero_le _

end Quadrature
end Frontier.Benchmark
