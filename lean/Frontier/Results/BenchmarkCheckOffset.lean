/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.BenchmarkRow

/-!
# Records for histories up to translation

Prices depend only on the offsets of earlier levels from the newest one. A record
therefore stores offsets, as digits in base 1024, and one value for each position
of the newest level. All lookups reduce well in proof kernels: indices are
evaluated once and every arithmetic operation acts on literals.
-/

@[expose] public section

namespace Frontier.Benchmark.Generic.Check.Offset

local infixl:65 " +ₙ " => Nat.add
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " &ₙ " => Nat.land
local infixl:75 " >>>ₙ " => Nat.shiftRight

/-- Binary search in a table of closed pages. -/
noncomputable def fork {α : Type} (k : ℕ) (l r : ℕ → α) (i : ℕ) : α :=
  Bool.rec (motive := fun _ ↦ ℕ → α) l r (Nat.ble k i) i

/-- Evaluate the index before the table. -/
noncomputable def get (s : ℕ → ℕ) (k : ℕ) : ℕ :=
  Nat.rec (motive := fun _ ↦ ℕ) 0 (fun j _ ↦ s j +ₙ 0) (Nat.succ k)

theorem get_eq (s : ℕ → ℕ) (k : ℕ) : get s k = s k := rfl

/-- Record `k` of a table with 32 records of 168 bits to a page. -/
noncomputable def pick (s : ℕ → ℕ) (k : ℕ) : ℕ :=
  (get s (k >>>ₙ 5) >>>ₙ ((k &ₙ 31) *ₙ 168)) &ₙ
    374144419156711147060143317175368453031918731001855

/-- Test every number below `n`. -/
def allBelow (f : ℕ → Bool) (n : ℕ) : Bool :=
  Nat.rec (motive := fun _ ↦ Bool) true (fun i ih ↦ f i && ih) n

theorem allBelow_iff {f : ℕ → Bool} {n : ℕ} : allBelow f n = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [allBelow]
  | succ n ih =>
    change (f n && allBelow f n) = true ↔ _
    rw [Bool.and_eq_true, ih]
    refine ⟨fun h i hi ↦ ?_, fun h ↦ ⟨h n n.lt_succ_self, fun i hi ↦ h i (by omega)⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | rfl
    · exact h.2 i h'
    · exact h.1

/-- Offsets as digits in base 1024, newest first and increased by one. -/
def code (o : List ℕ) : ℕ := o.foldl (fun a g ↦ 1024 * a + (g + 1)) 0

/-- Every symbol of the history is finite and the levels are in order. -/
def Safe (gap over : ℕ) : List ℕ → Prop
  | [] => True
  | x :: c => x < over ∧ (∀ y ∈ c.head?, y ≤ gap + x) ∧ Safe gap over c

/-- A price record: bits 0 to 7 hold `10 * (12 - n)` for `n` offsets, the next 40
the price and the rest the offsets. A claim concerns every ordered list with these offsets. -/
structure Priced (r : Row) (i C : ℕ) : Prop where
  form : C % 256 ≤ 120 ∧ C % 256 % 10 = 0
  small : (C >>> 8) % 2 ^ 40 < 2 ^ 37
  length : 10 * (13 - r.p) ≤ C % 256
  le : ∀ o : List ℕ, o.Pairwise (· ≤ ·) → (∀ g ∈ o, g < 1023) →
    C % 256 + 10 * o.length = 120 → C >>> 48 = code o →
      (C >>> 8) % 2 ^ 40 ≤ r.q.score i o

/-- Values of a history record by position of the newest level, 40 bits each. The
position is the symbol plus the gap. Bits 8 to 15 of the record contain a shift. -/
def lanes (R : ℕ) : ℕ := (R >>> 136) <<< (40 * ((R >>> 8) % 256))

/-- The history has the offsets of the record. The length is exact. -/
structure Fits (gap over R : ℕ) (c : List ℕ) : Prop where
  safe : Safe gap over c
  length : R % 256 + 10 * c.length = 130
  key : (R >>> 16) % 2 ^ 120 = code (offsetsOf gap c)

/-- A history record: `n` offsets as for prices, a shift, 120 bits of offsets and the
values. Older symbols than those of the record are arbitrary. -/
structure Secured (r : Row) (i R : ℕ) : Prop where
  form : R % 256 ≤ 120 ∧ R % 256 % 10 = 0
  small : ∀ e, (lanes R >>> (40 * e)) % 2 ^ 40 < 2 ^ 37
  le : ∀ x c t v, Fits r.gap r.over R (x :: c) → r.prices.chain.Run i (x :: c ++ t) v →
    (lanes R >>> (40 * (x + r.gap))) % 2 ^ 40 ≤ v

/-- A bound for all histories. -/
def Rooted (r : Row) (i v : ℕ) : Prop := ∀ c w, r.prices.chain.Run i c w → v ≤ w

end Frontier.Benchmark.Generic.Check.Offset
