/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.BenchmarkCheckGeneric

/-!
# Simultaneous integer moments for a whole observation window

Each digit represents one sample. Shifting a packed mass stream translates all
the indices together. Summing shifted streams computes an interior moment for
every observation position in a single pass over the signal levels.
-/

@[expose] public section

namespace Frontier.Benchmark.Generic.Check

open Finset Quadrature
open Frontier.Benchmark.Check (allBelow allBelow_iff allFrom allFrom_iff)

/-- Each natural number stores the mass digits for all observation positions at one stage. -/
structure Packet where
  /-- Packed lower masses. -/
  lo : ℕ → ℕ
  /-- Packed upper masses. -/
  hi : ℕ → ℕ

namespace Packet

/-- Radix for a 48-bit digit. -/
def base : ℕ := 281474976710656

/-- Remove the first i digits. -/
def drop (z i : ℕ) : ℕ := z >>> (48 * i)

/-- Digit number i, counting from zero. -/
def digit (z i : ℕ) : ℕ := drop z i % base

/-- Insert i zero digits. -/
def push (z i : ℕ) : ℕ := z <<< (48 * i)

/-- The source stage and every mass digit used by this rule must be checked. -/
def test (p : Packet) (r : Row) : Bool :=
  allBelow (fun i ↦ allBelow (fun y ↦
    let a := digit (p.lo i) y
    let b := digit (p.hi i) y
    a == r.q.lo i (r.q.index y 0) && b == r.q.hi i (r.q.index y 0) &&
      a < 4294967296 && b < 4294967296) (2 * r.q.W + 1)) r.horizon

/-- Weighted mass sum over the interior positions at a common observation origin. -/
def moment (q : Quadrature) (f : ℕ → ℕ) (i : ℕ) (o : List ℕ) (dist : ℕ → ℕ) : ℕ :=
  total (fun k ↦ push (f (i - (k + 1))) (q.M * front o k) * dist k) (o.length - 1)

/-- Read the five needed masses or first moments at each sample. -/
def window (p : Packet) (q : Quadrature) (i : ℕ) (o : List ℕ) (first count : ℕ) : ℕ :=
  let a := p.lo (i - o.length)
  let c := push (p.lo i) (q.M * span o)
  let b := moment q p.hi i o (fun _ ↦ 1)
  if o.length ≤ 2 then
    total (fun y ↦
      let n := first + y
      unit (digit a n) (digit b n) (digit c n) (front o 0) (back o 0) 1) count
  else
    let u := moment q p.lo i o (front o)
    let v := moment q p.lo i o (back o)
    total (fun y ↦
      let n := first + y
      unit (digit a n) (digit b n) (digit c n) (digit u n) (digit v n) (digit b n)) count

/-- Bounds used to preclude carries in the moment sums. -/
def small (o : List ℕ) : Bool :=
  decide (o.length ≤ 32) &&
    allBelow (fun k ↦ decide (front o k < 256 ∧ back o k < 256)) (o.length - 1)

/-- The same interval comparison as the direct rule, using the packed window. -/
def check (p : Packet) (r : Row) (w : ChargeRow) : Bool :=
  decide (w.stage < r.horizon) && small w.offsets &&
  decide (r.q.M * span w.offsets ≤ w.first) &&
  decide (w.first + w.count ≤ 2 * r.q.W + 1) &&
  decide (w.lower ≤ p.window r.q w.stage w.offsets w.first w.count / (125 * r.q.M))

/-- Batch of independent interval comparisons. -/
def batch (p : Packet) (r : Row) (stage : ℕ) (s : Series) (lo len : ℕ) : Bool :=
  allFrom (fun i ↦ p.check r (s.chargeAt stage i)) lo len

private theorem base_pos : 0 < base := by decide

private theorem drop_eq (z i : ℕ) : drop z i = z / base ^ i := by
  rw [drop, Nat.shiftRight_eq_div_pow, pow_mul]
  rfl

private theorem push_eq (z i : ℕ) : push z i = z * base ^ i := by
  rw [push, Nat.shiftLeft_eq, pow_mul]
  rfl

private theorem drop_succ (z i : ℕ) : drop z (i + 1) = drop z i / base := by
  rw [drop_eq, drop_eq, Nat.div_div_eq_div_mul, pow_succ]

private theorem digit_push (z k y : ℕ) :
    digit (push z k) y = if k ≤ y then digit z (y - k) else 0 := by
  rw [digit, push_eq, drop_eq]
  split
  · rename_i h
    have he : base ^ y = base ^ k * base ^ (y - k) := by
      rw [← pow_add, Nat.add_sub_of_le h]
    rw [he, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (Nat.pow_pos base_pos),
      digit, drop_eq]
  · rename_i h
    have he : base ^ k = base ^ (k - y - 1 + 1) * base ^ y := by
      rw [← pow_add, show k - y - 1 + 1 + y = k by omega]
    rw [he, ← mul_assoc, Nat.mul_div_cancel _ (Nat.pow_pos base_pos), pow_succ, ← mul_assoc,
      Nat.mul_mod_left]

private theorem split_sum (n y : ℕ) (z v : ℕ → ℕ) :
    ∑ i ∈ range n, drop (z i) y * v i =
      (∑ i ∈ range n, digit (z i) y * v i) +
        base * ∑ i ∈ range n, drop (z i) (y + 1) * v i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : drop (z n) y * v n =
        digit (z n) y * v n + base * (drop (z n) (y + 1) * v n) := by
      rw [digit, drop_succ, ← Nat.mul_assoc, ← Nat.add_mul, Nat.mod_add_div]
    simp only [sum_range_succ, Nat.mul_add]
    rw [ih, he]
    omega

private theorem no_carry (n y : ℕ) (z v : ℕ → ℕ)
    (h : ∀ t ≤ y, ∑ i ∈ range n, digit (z i) t * v i < base) :
    drop (∑ i ∈ range n, z i * v i) y =
      ∑ i ∈ range n, drop (z i) y * v i := by
  induction y with
  | zero => simp [drop_eq]
  | succ y ih =>
    rw [drop_succ, ih (fun t ht ↦ h t (by omega)), split_sum, Nat.add_mul_div_left _ _ base_pos,
      Nat.div_eq_of_lt (h y (by omega)), zero_add]

/-- Without carries from the lower positions, digit extraction commutes with weighted sums. -/
theorem digit_sum (n y : ℕ) (z v : ℕ → ℕ)
    (h : ∀ t ≤ y, ∑ i ∈ range n, digit (z i) t * v i < base) :
    digit (∑ i ∈ range n, z i * v i) y =
      ∑ i ∈ range n, digit (z i) y * v i := by
  rw [digit, no_carry n y z v h, split_sum, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (h y le_rfl)]

/-- Every digit in the required ranges agrees with the specified likelihood and is small. -/
def Correct (r : Row) (z : ℕ → ℕ) (f : ℕ → ℕ → ℕ) : Prop :=
  ∀ i < r.horizon, ∀ y ≤ 2 * r.q.W,
    digit (z i) y = f i (r.q.index y 0) ∧ digit (z i) y < 4294967296

variable {p : Packet} {r : Row} {z : ℕ → ℕ} {f : ℕ → ℕ → ℕ}

theorem test_sound (h : p.test r = true) : Correct r p.lo r.q.lo ∧ Correct r p.hi r.q.hi := by
  unfold test at h
  simp only [allBelow_iff, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  constructor
  · intro i hi y hy
    specialize h i hi y (by omega)
    exact ⟨h.1.1.1, h.1.2⟩
  · intro i hi y hy
    specialize h i hi y (by omega)
    exact ⟨h.1.1.2, h.2⟩

theorem Correct.shift (h : Correct r z f) {i y k : ℕ} (hi : i < r.horizon)
    (hy : y ≤ 2 * r.q.W) (hk : r.q.M * k ≤ y) :
    digit (push (z i) (r.q.M * k)) y = f i (r.q.index y k) := by
  rw [digit_push, ite_eq_left hk, (h i hi _ ((Nat.sub_le _ _).trans hy)).1]
  simp [index]

theorem Correct.bound (h : Correct r z f) {i y : ℕ} (hi : i < r.horizon)
    (hy : y ≤ 2 * r.q.W) (k : ℕ) :
    digit (push (z i) k) y < 4294967296 := by
  rw [digit_push]
  split
  · exact (h i hi _ ((Nat.sub_le _ _).trans hy)).2
  · decide

theorem Correct.moment_eq (h : Correct r z f) {i y : ℕ} {o : List ℕ}
    (hi : i < r.horizon) (hy : y ≤ 2 * r.q.W) (hs : r.q.M * span o ≤ y)
    (hn : o.length ≤ 32) (v : ℕ → ℕ) (hv : ∀ k < o.length - 1, v k ≤ 256) :
    digit (moment r.q z i o v) y = r.q.interior f i o y v := by
  unfold moment interior
  rw [total_eq, total_eq]
  let a := fun k ↦ push (z (i - (k + 1))) (r.q.M * front o k)
  have hb : ∀ t ≤ y, ∑ k ∈ range (o.length - 1), digit (a k) t * v k < base := by
    intro t ht
    calc
      _ ≤ ∑ _k ∈ range (o.length - 1), 4294967296 * 256 := by
        apply sum_le_sum
        intro k hk
        apply Nat.mul_le_mul _ (hv k (mem_range.mp hk))
        exact (h.bound ((Nat.sub_le i (k + 1)).trans_lt hi) (ht.trans hy) _).le
      _ = (o.length - 1) * (4294967296 * 256) := by
        rw [sum_const_nat (m := 4294967296 * 256) (fun _ _ ↦ rfl), card_range]
      _ ≤ 32 * (4294967296 * 256) := Nat.mul_le_mul_right _ (by omega)
      _ < base := by decide
  rw [digit_sum _ _ a v hb]
  apply sum_congr rfl
  intro k _
  apply congrArg (· * v k)
  exact h.shift ((Nat.sub_le i (k + 1)).trans_lt hi) hy
    ((Nat.mul_le_mul_left r.q.M (Nat.sub_le (span o) (back o k))).trans hs)

/-- Every checked window gives exactly the same integer sum as direct sampling. -/
theorem window_eq (h : p.test r = true) {i first count : ℕ} {o : List ℕ}
    (hi : i < r.horizon) (ho : small o = true)
    (hf : r.q.M * span o ≤ first) (hc : first + count ≤ 2 * r.q.W + 1) :
    p.window r.q i o first count = r.q.partialSum i o first count := by
  obtain ⟨hl, hu⟩ := test_sound h
  simp only [small, Bool.and_eq_true, allBelow_iff, decide_eq_true_eq] at ho
  unfold window partialSum
  dsimp only
  split <;> rename_i hs <;> rw [total_eq, total_eq] <;> apply sum_congr rfl <;> intro k hk
  · have hk' := mem_range.mp hk
    have a : first + k ≤ 2 * r.q.W := by omega
    have b : r.q.M * span o ≤ first + k := by omega
    rw [sample, middle, leftNum, rightNum, divisor, ite_eq_left hs, ite_eq_left hs, ite_eq_left hs,
      (hl (i - o.length) ((Nat.sub_le _ _).trans_lt hi) _ a).1, hl.shift hi a b,
      hu.moment_eq hi a b ho.1 (fun _ ↦ 1) (by intros; decide)]
  · have hk' := mem_range.mp hk
    have a : first + k ≤ 2 * r.q.W := by omega
    have b : r.q.M * span o ≤ first + k := by omega
    rw [sample, leftNum, rightNum, divisor, middle, ite_eq_right hs, ite_eq_right hs,
      ite_eq_right hs,
      (hl (i - o.length) ((Nat.sub_le _ _).trans_lt hi) _ a).1, hl.shift hi a b,
      hu.moment_eq hi a b ho.1 (fun _ ↦ 1) (by intros; decide),
      hl.moment_eq hi a b ho.1 (front o) (fun j hj ↦ (ho.2 j hj).1.le),
      hl.moment_eq hi a b ho.1 (back o) (fun j hj ↦ (ho.2 j hj).2.le)]

/-- A verified packet may be reused across every stage of this row. -/
structure Passed (p : Packet) (r : Row) : Prop where
  /-- All source and observation positions have been compared. -/
  tested : p.test r = true

theorem check_sound (h : p.Passed r) {w : ChargeRow} (hw : p.check r w = true) :
    r.q.check w = true := by
  simp only [check, Quadrature.check, Bool.and_eq_true, decide_eq_true_eq] at hw ⊢
  rcases hw with ⟨⟨⟨⟨hi, ho⟩, hf⟩, hc⟩, hu⟩
  rw [window_eq h.tested hi ho hf hc] at hu
  exact ⟨⟨hf, hc⟩, hu⟩

/-- A batch verified by packed arithmetic gives the standard charge receipt. -/
theorem receipt {stage lo len : ℕ} {s : Series} (h : p.Passed r)
    (hc : p.batch r stage s lo len = true) : Receipt r stage s lo len := by
  constructor
  apply allFrom_iff.mpr
  intro i hi hu
  exact check_sound h (allFrom_iff.mp hc i hi hu)

end Packet

end Frontier.Benchmark.Generic.Check
