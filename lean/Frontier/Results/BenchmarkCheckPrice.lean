/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.BenchmarkBellman
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Integer charges for an ordered chain

Symbols below the overflow code are consecutive displacement indices.
An interval is listed newest first, including its endpoint at the current stage.
The numerical comparison defines the control and interval charges separately.
-/

@[expose] public section

namespace Frontier.Benchmark

/-- Data for a finite nonnegative integer chain with equally spaced reference positions. -/
structure PriceData where
  /-- Number of decisions, with stages numbered from zero. -/
  horizon : ℕ
  /-- Difference between consecutive reference positions in units of the level step. -/
  gap : ℕ
  /-- Largest symbol. It combines all levels outside the finite displacement range. -/
  over : ℕ
  /-- Maximum length of a charged interval, including both endpoints. -/
  p : ℕ
  /-- First-stage charge by index and symbol. -/
  control : ℕ → ℕ → ℕ
  /-- Charge of a single interval by final index and symbols in reverse order. -/
  delta : ℕ → List ℕ → ℕ

namespace PriceData

open Finset

variable (d : PriceData)

/-- Require order between adjacent finite levels. Overflow interrupts this constraint. -/
def legal (_i : ℕ) (c : List ℕ) (x : ℕ) : Prop :=
  x ≤ d.over ∧ match c with
    | [] => True
    | y :: _ => y = d.over ∨ x = d.over ∨ y ≤ d.gap + x

/-- Charge the current control and the retained intervals ending at this stage. -/
def price (i : ℕ) (c : List ℕ) (x : ℕ) : ℕ :=
  d.control i x + ∑ j ∈ range (min c.length (d.p - 1)), d.delta i (x :: c.take (j + 1))

theorem price_mono (i : ℕ) (c t : List ℕ) (x : ℕ) :
    d.price i c x ≤ d.price i (c ++ t) x := by
  unfold price
  apply Nat.add_le_add_left
  refine le_trans (b := ∑ j ∈ range (min c.length (d.p - 1)),
    d.delta i (x :: (c ++ t).take (j + 1))) (le_of_eq (sum_congr rfl ?_)) ?_
  · intro j hj
    have h : j + 1 ≤ c.length := by
      simp only [mem_range] at hj
      omega
    exact congrArg (fun s => d.delta i (x :: s)) (List.take_append_of_le_length h).symm
  · apply sum_le_sum_of_subset_of_nonneg
    · apply range_mono
      simp only [List.length_append]
      omega
    · exact fun _ _ _ => Nat.zero_le _

/-- The integer optimization problem to which the sparse certificate applies. -/
def chain : Chain ℕ where
  horizon := d.horizon
  legal := d.legal
  price := d.price
  forget _ c _ _ h := by cases c with
    | nil => exact ⟨h.1, trivial⟩
    | cons => exact h
  mono i c t x _ := d.price_mono i c t x

end PriceData

/-- Relative offsets from the latest symbol to the remaining earlier symbols.
The accumulator is the translated position of the latest symbol relative to the
reference position of the next symbol to process. -/
def offsetsAux (gap : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | base, x :: xs => (base - x) :: offsetsAux gap (base + gap) xs

/-- The first coordinate is understood to be zero and is omitted. -/
def offsetsOf (gap : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => offsetsAux gap (gap + x) xs

/-- A block is finite precisely when every member is below the overflow code. -/
def valid (over : ℕ) (block : List ℕ) : Prop :=
  block.all (fun x => decide (x < over)) = true

instance (over : ℕ) (block : List ℕ) : Decidable (valid over block) := by
  unfold valid
  infer_instance

/-- A reusable lower bound for all blocks with the same relative geometry. -/
structure ChargeRow where
  /-- Index of the final level of the block. -/
  stage : ℕ
  /-- Offsets from the final level, as returned by `offsetsOf`. -/
  offsets : List ℕ
  /-- First observation sample used for this bound. -/
  first : ℕ
  /-- Number of consecutive samples used, starting at `first`. -/
  count : ℕ
  /-- Proposed floor on the interval charge in integer units. -/
  lower : ℕ

end Frontier.Benchmark
