/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.BenchmarkCheckPrice
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.Ring

/-!
# A finite integer rule for each observation interval

The input list gives distances from the final level to each earlier level,
newest first. Relative positions permit one check to serve many histories.
The price of a level is the variance that it adds to the levels before it, at
the lower masses. The price of an interval is the part due to its oldest level,
so that the prices of nested intervals telescope.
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

variable (q : Quadrature)

/-- The absolute sample coordinate relative to the center of the likelihood. -/
def index (y z : ℕ) : ℕ :=
  let a := y - q.M * z
  (q.W - a) + (a - q.W)

/-- Lower mass at stage `s` as a function of the observation position, which runs
over `[0, 2 * W]` with the level at `W`. -/
def wing (s y : ℕ) : ℕ := if y ≤ 2 * q.W then q.lo s (q.index y 0) else 0

/-- Total mass of the earlier levels of a block. The block ends at stage `i`, its
newest level has position `y`, and `o` lists the offsets of the others, newest first. -/
def mass : ℕ → List ℕ → ℕ → ℕ
  | _, [], _ => 0
  | i, g :: o, y => q.wing (i - 1) (y + q.M * g) + mass (i - 1) o y

/-- First moment of the same masses about the newest level, in sixteenths of a step. -/
def moment : ℕ → List ℕ → ℕ → ℕ
  | _, [], _ => 0
  | i, g :: o, y => 16 * g * q.wing (i - 1) (y + q.M * g) + moment (i - 1) o y

/-- Additional variance due to a new level of mass `c` at distance `z / P` from the
centroid of a set of mass `P`. An empty set gives zero. -/
def split (c P z : ℕ) : ℕ := c * (z * z) / (P * (P + c))

/-- Loss at one sample due to the newest level of a block. -/
def gain (i : ℕ) (o : List ℕ) (y : ℕ) : ℕ :=
  split (q.wing i y) (q.mass i o y) (q.moment i o y)

/-- Integer price of the newest level given all other levels of the block. -/
def score (i : ℕ) (o : List ℕ) : ℕ :=
  (∑ y ∈ range (2 * q.W + 1), q.gain i o y) / (32000 * q.M)

/-- Part of the price due to the oldest level of the block. -/
def delta (i : ℕ) (o : List ℕ) : ℕ := q.score i o - q.score i o.dropLast

theorem mass_append (i : ℕ) (o : List ℕ) (g y : ℕ) :
    q.mass i (o ++ [g]) y = q.mass i o y + q.wing (i - o.length - 1) (y + q.M * g) := by
  induction o generalizing i with
  | nil => simp [mass]
  | cons x o ih =>
    rw [List.cons_append, mass, mass, ih, List.length_cons, add_assoc,
      show i - 1 - o.length = i - (o.length + 1) by omega]

theorem moment_append (i : ℕ) (o : List ℕ) (g y : ℕ) :
    q.moment i (o ++ [g]) y =
      q.moment i o y + 16 * g * q.wing (i - o.length - 1) (y + q.M * g) := by
  induction o generalizing i with
  | nil => simp [moment]
  | cons x o ih =>
    rw [List.cons_append, moment, moment, ih, List.length_cons, add_assoc,
      show i - 1 - o.length = i - (o.length + 1) by omega]

theorem mass_eq (i : ℕ) (o : List ℕ) (y : ℕ) :
    q.mass i o y = ∑ r ∈ range o.length, q.wing (i - (r + 1)) (y + q.M * o.getD r 0) := by
  induction o generalizing i with
  | nil => simp [mass]
  | cons x o ih =>
    rw [mass, ih, List.length_cons, sum_range_succ', add_comm]
    simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.sub_sub, Nat.add_comm 1, zero_add]

theorem moment_eq (i : ℕ) (o : List ℕ) (y : ℕ) :
    q.moment i o y = ∑ r ∈ range o.length,
      16 * o.getD r 0 * q.wing (i - (r + 1)) (y + q.M * o.getD r 0) := by
  induction o generalizing i with
  | nil => simp [moment]
  | cons x o ih =>
    rw [moment, ih, List.length_cons, sum_range_succ', add_comm]
    simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.sub_sub, Nat.add_comm 1, zero_add]

theorem moment_le {o : List ℕ} {g : ℕ} (h : ∀ x ∈ o, x ≤ g) (i y : ℕ) :
    q.moment i o y ≤ 16 * g * q.mass i o y := by
  induction o generalizing i with
  | nil => simp [moment]
  | cons x o ih =>
    rw [moment, mass, mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (h x (by simp))))
      (ih (fun u hu ↦ h u (List.mem_cons_of_mem _ hu)) _)

/-- Mass beyond the centroid cannot reduce the additional variance. -/
theorem split_mono {P z g : ℕ} (h : z ≤ g * P) (c a : ℕ) :
    split c P z ≤ split c (P + a) (z + g * a) := by
  unfold split
  rcases Nat.eq_zero_or_pos (P * (P + c)) with h₀ | hB
  · simp [h₀]
  have hP : 0 < P := Nat.pos_of_mul_pos_right hB
  have h₁ : z * (P + a) ≤ (z + g * a) * P := by nlinarith only [Nat.mul_le_mul_right a h]
  have h₂ : z * (P + a + c) ≤ (z + g * a) * (P + c) := by
    nlinarith only [h₁, Nat.zero_le (g * a * c)]
  rw [Nat.le_div_iff_mul_le (by positivity)]
  refine Nat.le_of_mul_le_mul_right ?_ hB
  calc
    _ = c * (z * z) / (P * (P + c)) * (P * (P + c)) * ((P + a) * (P + a + c)) := by ring
    _ ≤ c * (z * z) * ((P + a) * (P + a + c)) :=
      Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    _ = c * (z * (P + a) * (z * (P + a + c))) := by ring
    _ ≤ c * ((z + g * a) * P * ((z + g * a) * (P + c))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul h₁ h₂)
    _ = _ := by ring

/-- One more level behind all others can only increase the price. -/
theorem score_append {o : List ℕ} {g : ℕ} (h : ∀ x ∈ o, x ≤ g) (i : ℕ) :
    q.score i o ≤ q.score i (o ++ [g]) := by
  refine Nat.div_le_div_right (sum_le_sum fun y _ ↦ ?_)
  rw [gain, gain, mass_append, moment_append]
  exact split_mono (q.moment_le h i y) _ _

@[simp] theorem score_nil (i : ℕ) : q.score i [] = 0 := by
  simp [score, gain, split, mass, moment]

/-- The prices of all nested intervals add up to the price of the newest level. -/
theorem sum_delta {o : List ℕ} (h : o.Pairwise (· ≤ ·)) (i : ℕ) :
    ∑ r ∈ range o.length, q.delta i (o.take (r + 1)) = q.score i o := by
  suffices H : ∀ m ≤ o.length,
      ∑ r ∈ range m, q.delta i (o.take (r + 1)) = q.score i (o.take m) by
    simpa using H _ le_rfl
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    intro hm
    have he : o.take (m + 1) = o.take m ++ [o[m]] := (List.take_append_getElem hm).symm
    have h' := h.sublist (List.take_sublist (m + 1) o)
    have hs : q.score i (o.take m) ≤ q.score i (o.take (m + 1)) := by
      rw [he] at h' ⊢
      exact q.score_append (fun x hx ↦ (List.pairwise_append.mp h').2.2 x hx _ (by simp)) i
    rw [sum_range_succ, ih (by omega), delta, he, List.dropLast_concat, ← he,
      Nat.add_sub_of_le hs]

end Quadrature
end Frontier.Benchmark
