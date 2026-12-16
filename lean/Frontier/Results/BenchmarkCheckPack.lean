/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.BenchmarkCheckPrice

/-!
# Reading packed natural-number data

All strings of bits have a meaning, including an incorrectly formatted input.
Only the decoded quantities enter the verification lemmas.
-/

@[expose] public section

namespace Frontier.Benchmark.Check

/-- Check every index strictly below a given natural number. -/
def allBelow (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => f n && allBelow f n

theorem allBelow_iff {f : ℕ → Bool} {n : ℕ} :
    allBelow f n = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [allBelow]
  | succ n ih =>
    rw [allBelow, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hl, hr⟩ i hi
      by_cases h : i = n
      · exact h ▸ hl
      · exact hr i (by omega)
    · exact fun h => ⟨h n (by omega), fun i hi => h i (by omega)⟩

/-- Evaluate a consecutive batch, so different batches can be checked independently. -/
def allFrom (f : ℕ → Bool) (lo len : ℕ) : Bool :=
  allBelow (fun i => f (lo + i)) len

theorem allFrom_iff {f : ℕ → Bool} {lo len : ℕ} :
    allFrom f lo len = true ↔ ∀ i, lo ≤ i → i < lo + len → f i = true := by
  rw [allFrom, allBelow_iff]
  constructor
  · intro h i hi hu
    have he : lo + (i - lo) = i := by omega
    exact he ▸ h (i - lo) (by omega)
  · intro h i hi
    exact h (lo + i) (by omega) (by omega)

/-- Read at most five bytes, with zero signalling an early end to the list.
Each nonzero byte stores a symbol plus one. -/
def readBytes : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, data =>
    let b := data % 256
    if b = 0 then [] else (b - 1) :: readBytes n (data >>> 8)

/-- The record at offset `index` of a stage-local sequence of 96-bit words.
The low 40 bits give the lower bound. The next five bytes encode earlier
offsets. The final two bytes locate a consecutive segment of the sample sum. -/
def chargeAt (stage packed index : ℕ) : ChargeRow :=
  let z := packed >>> (96 * index)
  { stage
    offsets := readBytes 5 (z >>> 40)
    first := (z >>> 80) % 256
    count := (z >>> 88) % 256
    lower := z % 1099511627776 }

end Frontier.Benchmark.Check
