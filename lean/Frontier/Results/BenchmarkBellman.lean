/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Mathlib.Data.List.Infix

/-!
# Bellman certificates with variable history length

A history lists previous symbols from newest to oldest. A smaller history forgets
the oldest symbols. Feasibility can only get easier and costs can only decrease.
A certificate may select the retained history separately after each move.
-/

@[expose] public section

namespace Frontier.Benchmark

variable {α : Type*}

/-- An integer-valued problem with a finite horizon. The two monotonicity conditions
express exactly what is needed to discard older observations. -/
structure Chain (α : Type*) where
  /-- Number of decisions. -/
  horizon : ℕ
  /-- Admissibility of the next symbol at each stage and history. -/
  legal : ℕ → List α → α → Prop
  /-- Nonnegative cost of appending the symbol. -/
  price : ℕ → List α → α → ℕ
  /-- Forgetting the earliest symbols preserves legal moves. -/
  forget : ∀ i c t x, legal i (c ++ t) x → legal i c x
  /-- Longer histories may charge additional nonnegative terms. -/
  mono : ∀ i c t x, legal i (c ++ t) x → price i c x ≤ price i (c ++ t) x

namespace Chain

variable (q : Chain α)

/-- Full-history path with a specified total remaining cost. The terminal cost is zero. -/
inductive Run : ℕ → List α → ℕ → Prop where
  | done (c : List α) : Run q.horizon c 0
  | step {i : ℕ} {c : List α} {x : α} {v : ℕ} (hi : i < q.horizon)
      (hx : q.legal i c x) (next : Run (i + 1) (x :: c) v) :
      Run i c (q.price i c x + v)

/-- A family of potential values, possibly with multiple bounds for one history.
Every legal move needs a witness. Any suffix of the chronological history may be used. -/
structure Certificate (limit : ℕ) (B : ℕ → List α → ℕ → Prop) : Prop where
  /-- At the root we certify the requested value. -/
  start : B 0 [] limit
  /-- No positive value may be charged after the horizon. -/
  terminal : ∀ c v, B q.horizon c v → v = 0
  /-- Each witness state must match the new history after discarding old symbols. -/
  bellman : ∀ i c v, i < q.horizon → B i c v → ∀ x, q.legal i c x →
    ∃ d t u, x :: c = d ++ t ∧ B (i + 1) d u ∧ v ≤ q.price i c x + u

variable {q} {limit : ℕ} {B : ℕ → List α → ℕ → Prop}

/-- Weak duality for a sparse certificate, even at histories with older symbols
that do not appear in the certificate. -/
theorem Certificate.le_run (h : q.Certificate limit B) {i : ℕ} {past : List α} {cost : ℕ}
    (r : q.Run i past cost) {c t : List α} {v : ℕ} (he : past = c ++ t)
    (hb : B i c v) : v ≤ cost := by
  induction r generalizing c t v with
  | done =>
    exact (h.terminal _ _ hb).le
  | @step i past x w hi hx _ ih =>
    subst past
    obtain ⟨d, rest, u, hd, hu, hl⟩ := h.bellman i c v hi hb x (q.forget i c t x hx)
    have hnext : x :: (c ++ t) = d ++ (rest ++ t) := by
      rw [← List.append_assoc, ← hd]
      rfl
    exact hl.trans (Nat.add_le_add (q.mono i c t x hx) (ih hnext hu))

/-- A root potential certifies a floor for every complete legal path. -/
theorem Certificate.lower (h : q.Certificate limit B) {v : ℕ} (r : q.Run 0 [] v) :
    limit ≤ v :=
  h.le_run r (t := []) rfl h.start

/-- Completeness of the certificate format. If the floor holds on all paths there
is a certificate whose values never exceed the floor and whose histories are no
longer than the elapsed part of the horizon. The witness set is finite for a
finite alphabet. This statement gives no size bound smaller than full enumeration. -/
theorem lower_iff_certificate (q : Chain α) (limit : ℕ) :
    (∀ v, q.Run 0 [] v → limit ≤ v) ↔
      ∃ B, q.Certificate limit B ∧
        ∀ i c v, B i c v → i ≤ q.horizon ∧ c.length ≤ i ∧ v ≤ limit := by
  constructor
  · intro h
    let B : ℕ → List α → ℕ → Prop := fun i c v ↦
      (i ≤ q.horizon ∧ c.length ≤ i ∧ v ≤ limit) ∧ ∀ w, q.Run i c w → v ≤ w
    refine ⟨B, ⟨⟨by simp, h⟩, ?_, ?_⟩, fun _ _ _ hb ↦ hb.1⟩
    · intro c v hv
      exact Nat.eq_zero_of_le_zero (hv.2 0 (.done c))
    · intro i c v hi hv x hx
      refine ⟨x :: c, [], v - q.price i c x, by simp, ⟨?_, ?_⟩, by omega⟩
      · obtain ⟨_, hc, hl⟩ := hv.1
        exact ⟨hi, Nat.succ_le_succ hc, (Nat.sub_le _ _).trans hl⟩
      · intro w hw
        have := hv.2 _ (.step hi hx hw)
        omega
  · rintro ⟨B, hb, _⟩ _ r
    exact hb.lower r

end Chain
end Frontier.Benchmark
