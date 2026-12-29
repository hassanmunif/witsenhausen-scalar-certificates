/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.BenchmarkCheckOffset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Moves on trees of histories

A batch is a binary tree of consecutive history records. One comparison
covers all records of a subtree and all positions of the newest level for a fixed
distance to the next one. Values are maxima over the subtree, and each
record must meet every distance on its path from the root of the tree.
All failures are added up: a batch is correct if the sum is zero.
-/

@[expose] public noncomputable section

namespace Frontier.Benchmark.Generic.Check.Tree

open Frontier.Benchmark.Generic.Check.Offset

local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " /ₙ " => Nat.div
local infixl:70 " &ₙ " => Nat.land
local infixl:75 " >>>ₙ " => Nat.shiftRight
local infixl:75 " <<<ₙ " => Nat.shiftLeft
/-- Evaluate a number before it is used. -/
local macro "given" x:term:max y:ident " ↦ " b:term : term =>
  `(Nat.rec (motive := fun _ ↦ ℕ) 1 (fun $y _ ↦ $b) (Nat.succ $x))

/-- Failures of a cited record with shift `e` and offsets `K`. All histories between the keys
`A` and `B` must have the offsets `K` after the move `X`, as far as `K` extends. -/
def link (e K A B X : ℕ) : ℕ :=
  (fun u ↦ (((u +ₙ X >>>ₙ e) -ₙ K) +ₙ (K -ₙ (u +ₙ X >>>ₙ e))) +ₙ
    (((B >>>ₙ (e +ₙ 10)) -ₙ u) +ₙ (110 -ₙ e) *ₙ (1 -ₙ (u &ₙ 1023)))) (A >>>ₙ (e +ₙ 10))

/-- The offsets of a record, aligned to 120 bits. -/
def key (R : ℕ) : ℕ := ((R >>>ₙ 16) &ₙ 1329227995784915872903807060280344575) <<<ₙ (R &ₙ 255)

/-- Positions where `M` exceeds `Q`. The top bits of `Q` are set, so nothing is borrowed. -/
def above (H Q M : ℕ) : ℕ := H -ₙ ((Q -ₙ M) &ₙ H)

/-- Values by position, 40 bits each. -/
def cast (R : ℕ) : ℕ := (R >>>ₙ 136) <<<ₙ (40 *ₙ ((R >>>ₙ 8) &ₙ 255))

set_option linter.dupNamespace false in
/-- A batch of histories. Each node has the set `S` of distances that it covers and its
packed moves `w`, with their number in the lowest 8 bits. -/
inductive Tree | leaf (S w : ℕ) | node (S w : ℕ) (l r : Tree)

/-- Failures of `n` moves of a subtree with values at most `M` and keys from `A` to `B`. A move
has 40 bits: the distance (8), the next history (16) and the price record (16). Their
distances must include the set `S`. -/
def moves (later cells : ℕ → ℕ) (last last' H O E M A B S : ℕ) (n : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ ↦ ℕ → ℕ → ℕ) (fun _ g ↦ S -ₙ (S &ₙ g)) (fun _ ih w g ↦
    given (w &ₙ 255) o ↦ given ((w >>>ₙ 8) &ₙ 65535) j ↦ given ((w >>>ₙ 24) &ₙ 65535) k ↦
    given (get later j) J ↦ given (pick cells k) C ↦
      (fun X ↦ ((j -ₙ last') +ₙ (k -ₙ last)) +ₙ
        ((link (J &ₙ 255) ((J >>>ₙ 16) &ₙ 1329227995784915872903807060280344575) A B X +ₙ
            link (C &ₙ 255) (C >>>ₙ 48) A B X) +ₙ
          above H (E >>>ₙ (40 *ₙ o) +ₙ
            (((C >>>ₙ 8) &ₙ 1099511627775) *ₙ O +ₙ cast J >>>ₙ (40 *ₙ o))) M))
        (o *ₙ 1299343104384081987198247370753025 +ₙ 1298074214633706907132624082305024) +ₙ
      ih (w >>>ₙ 40) (Nat.lor g (1 <<<ₙ o))) n

/-- The larger value at each position. -/
def larger (H x y : ℕ) : ℕ :=
  (fun z ↦ (fun d ↦ y +ₙ (z &ₙ (d -ₙ d >>>ₙ 39))) (z &ₙ H)) (x +ₙ H -ₙ y)

/-- Failures of a subtree and of `next`, which receives the values, both extreme keys and
the number of the next record. The mask `g` lists the distances met by the ancestors. -/
def visit (here later cells : ℕ → ℕ) (last last' H O E gap over bad full : ℕ) (t : Tree) :
    ℕ → ℕ → (ℕ → ℕ → ℕ → ℕ → ℕ) → ℕ :=
  Tree.rec (motive := fun _ ↦ ℕ → ℕ → (ℕ → ℕ → ℕ → ℕ → ℕ) → ℕ)
    (fun S w s g next ↦ given (get here s) R ↦ given (cast R >>>ₙ (40 *ₙ gap)) M ↦
      given (key R) A ↦
      (((cast R &ₙ bad) +ₙ (cast R >>>ₙ (40 *ₙ (over +ₙ gap)))) +ₙ
          (((R &ₙ 255) -ₙ 120) +ₙ Nat.mod (R &ₙ 255) 10)) +ₙ
        ((full -ₙ (full &ₙ Nat.lor g S)) +ₙ
          (moves later cells last last' H O E M A A S (w &ₙ 255) (w >>>ₙ 8) 0 +ₙ
            next M A A (Nat.succ s))))
    (fun S w _ _ left right s g next ↦ given (Nat.lor g S) g ↦
      left s g fun M A B s ↦ right s g fun N C D s ↦
      given (larger H M N) M ↦ (B -ₙ C) +ₙ
        (moves later cells last last' H O E M A D S (w &ₙ 255) (w >>>ₙ 8) 0 +ₙ next M A D s)) t

/-- Failures of a tree of histories from `s` to `e`. The overflow move costs at least `top`. -/
def rows (here later cells : ℕ → ℕ) (last last' H O E gap over bad full top s e : ℕ)
    (t : Tree) : ℕ :=
  visit here later cells last last' H O E gap over bad full t s 0 fun M _ _ s' ↦
    (e -ₙ s') +ₙ above H (H +ₙ top *ₙ O) M

/-- Failures of the bound `v` for all histories, from the record of one level. -/
def base (R H O E gap v : ℕ) : ℕ := above H (E >>>ₙ (40 *ₙ gap) +ₙ cast R >>>ₙ (40 *ₙ gap)) (v *ₙ O)

/-- Constants that depend only on the geometry. -/
structure Layout (r : Row) (H O bad full : ℕ) : Prop where
  ones : O = (2 ^ (40 * r.over) - 1) / (2 ^ 40 - 1)
  marks : H = O * 2 ^ 39
  high : bad = (2 ^ (40 * (r.over + r.gap)) - 1) / (2 ^ 40 - 1) * (2 ^ 40 - 2 ^ 37)
  all : full = 2 ^ (r.over + r.gap) - 1
  size : r.over + r.gap < 256 ∧ 12 * r.gap + r.over < 1000 ∧ 0 < r.gap ∧ 0 < r.over

/-- Control prices by position with bit 39 set. Positions without a symbol are free. -/
def controls (r : Row) (i E : ℕ) : Bool :=
  allBelow (fun e ↦
    let d := (E >>>ₙ (40 *ₙ e)) &ₙ 1099511627775
    Nat.ble 549755813888 d && Nat.ble d 824633720832 &&
      (Nat.ble (e + 1) r.gap || Nat.ble (r.gap + r.over) e ||
        Nat.ble d (549755813888 + r.control i (e - r.gap))))
    (2 * r.over + 2 * r.gap)

/-- What is known when the moves of stage `i` are checked. -/
structure Known (r : Row) (i : ℕ) (later cells : ℕ → ℕ) (last last' H O E bad full top : ℕ) :
    Prop where
  layout : Layout r H O bad full
  stage : i < r.horizon
  prices : ∀ k ≤ last, Priced r i (pick cells k)
  histories : ∀ j ≤ last', Secured r (i + 1) (later j)
  control : controls r i E = true
  over : ∃ v, Rooted r (i + 1) v ∧ top ≤ r.control i r.over + v
  small : top < 2 ^ 39

/-! ## Numbers with 40-bit digits -/

private def dig (N c : ℕ) : ℕ := (N >>> (40 * c)) % 2 ^ 40

private def ones : ℕ → ℕ
  | 0 => 0
  | n + 1 => 1 + 2 ^ 40 * ones n

private theorem dig_zero (N : ℕ) : dig N 0 = N % 2 ^ 40 := by simp [dig]

private theorem dig_succ (N c : ℕ) : dig N (c + 1) = dig (N / 2 ^ 40) c := by
  simp only [dig, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add]
  congr 3
  omega

private theorem dig_shift (N o c : ℕ) : dig (N >>> (40 * o)) c = dig N (c + o) := by
  simp only [dig, ← Nat.shiftRight_add]
  congr 2
  omega

private theorem dig_lt (N c : ℕ) : dig N c < 2 ^ 40 := Nat.mod_lt _ (by decide)

private theorem dig_of_lt {N n c : ℕ} (h : N < 2 ^ (40 * n)) (hc : n ≤ c) : dig N c = 0 := by
  rw [dig, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt, Nat.zero_mod]
  exact h.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

private theorem ones_eq (n : ℕ) : (2 ^ (40 * n) - 1) / (2 ^ 40 - 1) = ones n := by
  have h : 2 ^ (40 * n) = ones n * (2 ^ 40 - 1) + 1 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Nat.mul_succ, Nat.pow_add, ih, ones]
      omega
  rw [h, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by decide)]

private theorem div_lt {N n : ℕ} (h : N < 2 ^ (40 * (n + 1))) : N / 2 ^ 40 < 2 ^ (40 * n) := by
  apply Nat.div_lt_of_lt_mul
  rwa [← Nat.pow_add, show 40 + 40 * n = 40 * (n + 1) by omega]

private theorem land_split (N P : ℕ) :
    N &&& P = (N % 2 ^ 40 &&& P % 2 ^ 40) + 2 ^ 40 * (N / 2 ^ 40 &&& P / 2 ^ 40) := by
  rw [← Nat.and_mod_two_pow, ← Nat.and_div_two_pow, Nat.mod_add_div]

private theorem land_top {a : ℕ} (h : a < 2 ^ 40) :
    a &&& 2 ^ 39 = if 2 ^ 39 ≤ a then 2 ^ 39 else 0 := by
  have h0 : (a &&& 2 ^ 39) % 2 ^ 39 = 0 := by
    rw [Nat.and_mod_two_pow, Nat.mod_self, Nat.and_zero]
  have h1 : (a &&& 2 ^ 39) / 2 ^ 39 = a / 2 ^ 39 % 2 := by
    rw [Nat.and_div_two_pow, Nat.div_self (by decide)]
    exact Nat.and_two_pow_sub_one_eq_mod _ 1
  split <;> omega

/-- Only marked digits of `Q` lie above those of `M`. No digit borrows. -/
private theorem above_digits {n Q M : ℕ} (hM : M < 2 ^ (40 * n))
    (hm : ∀ c < n, dig M c < 2 ^ 39) (hQ : ∀ c < n, 2 ^ 39 ≤ dig Q c) :
    M ≤ Q ∧ (ones n * 2 ^ 39 ≤ (Q - M) &&& (ones n * 2 ^ 39) →
      ∀ c < n, dig M c + 2 ^ 39 ≤ dig Q c) := by
  induction n generalizing Q M with
  | zero => exact ⟨by simp at hM; omega, by simp⟩
  | succ n ih =>
    obtain ⟨hle, h⟩ := ih (Q := Q / 2 ^ 40) (div_lt hM)
      (fun c hc ↦ by rw [← dig_succ]; exact hm _ (by omega))
      (fun c hc ↦ by rw [← dig_succ]; exact hQ _ (by omega))
    have h0 := hm 0 (by omega)
    have h1 := hQ 0 (by omega)
    rw [dig_zero] at h0 h1
    refine ⟨by omega, fun ha c hc ↦ ?_⟩
    rw [ones, show (1 + 2 ^ 40 * ones n) * 2 ^ 39 = 2 ^ 39 + 2 ^ 40 * (ones n * 2 ^ 39) by ring,
      land_split, show (Q - M) % 2 ^ 40 = Q % 2 ^ 40 - M % 2 ^ 40 by omega,
      show (Q - M) / 2 ^ 40 = Q / 2 ^ 40 - M / 2 ^ 40 by omega,
      show (2 ^ 39 + 2 ^ 40 * (ones n * 2 ^ 39)) % 2 ^ 40 = 2 ^ 39 by omega,
      show (2 ^ 39 + 2 ^ 40 * (ones n * 2 ^ 39)) / 2 ^ 40 = ones n * 2 ^ 39 by omega,
      land_top (by omega)] at ha
    have hr := Nat.and_le_right (n := Q / 2 ^ 40 - M / 2 ^ 40) (m := ones n * 2 ^ 39)
    cases c with
    | zero =>
      rw [dig_zero, dig_zero]
      split at ha <;> omega
    | succ c =>
      rw [dig_succ, dig_succ]
      refine h ?_ c (by omega)
      split at ha <;> omega

private theorem dig_add {n E J v : ℕ} (h : ∀ c < n, dig E c + v + dig J c < 2 ^ 40) :
    ∀ c < n, dig (E + (v * ones n + J)) c = dig E c + v + dig J c := by
  induction n generalizing E J with
  | zero => simp
  | succ n ih =>
    have h0 := h 0 (by omega)
    rw [dig_zero, dig_zero] at h0
    have he : E + (v * ones (n + 1) + J) = (E % 2 ^ 40 + v + J % 2 ^ 40) +
        2 ^ 40 * (E / 2 ^ 40 + (v * ones n + J / 2 ^ 40)) := by
      rw [ones, show v * (1 + 2 ^ 40 * ones n) = v + 2 ^ 40 * (v * ones n) by ring]
      omega
    intro c hc
    cases c with
    | zero => rw [dig_zero, dig_zero, dig_zero, he]; omega
    | succ c =>
      rw [dig_succ, dig_succ, dig_succ, he, show ((E % 2 ^ 40 + v + J % 2 ^ 40) +
        2 ^ 40 * (E / 2 ^ 40 + (v * ones n + J / 2 ^ 40))) / 2 ^ 40 =
          E / 2 ^ 40 + (v * ones n + J / 2 ^ 40) by omega]
      refine ih (fun c hc ↦ ?_) c (by omega)
      rw [← dig_succ, ← dig_succ]
      exact h _ (by omega)

private theorem dig_const {n v : ℕ} (hv : v < 2 ^ 40) :
    v * ones n < 2 ^ (40 * n) ∧ ∀ c < n, dig (v * ones n) c = v := by
  constructor
  · induction n with
    | zero => simp [ones]
    | succ n ih =>
      rw [ones, show v * (1 + 2 ^ 40 * ones n) = v + 2 ^ 40 * (v * ones n) by ring,
        Nat.mul_succ, Nat.pow_add]
      omega
  · intro c hc
    have := dig_add (n := n) (E := 0) (J := 0) (v := v) (fun c _ ↦ by simpa [dig] using hv) c hc
    simpa [dig] using this

private theorem small_digits {n N : ℕ} (h : N &&& (ones n * (2 ^ 40 - 2 ^ 37)) = 0) :
    ∀ c < n, dig N c < 2 ^ 37 := by
  induction n generalizing N with
  | zero => simp
  | succ n ih =>
    rw [ones, show (1 + 2 ^ 40 * ones n) * (2 ^ 40 - 2 ^ 37) =
      (2 ^ 40 - 2 ^ 37) + 2 ^ 40 * (ones n * (2 ^ 40 - 2 ^ 37)) by ring, land_split,
      show ((2 ^ 40 - 2 ^ 37) + 2 ^ 40 * (ones n * (2 ^ 40 - 2 ^ 37))) % 2 ^ 40 =
        2 ^ 40 - 2 ^ 37 by omega,
      show ((2 ^ 40 - 2 ^ 37) + 2 ^ 40 * (ones n * (2 ^ 40 - 2 ^ 37))) / 2 ^ 40 =
        ones n * (2 ^ 40 - 2 ^ 37) by omega] at h
    intro c hc
    cases c with
    | zero =>
      rw [dig_zero]
      have h0 : (N % 2 ^ 40 &&& (2 ^ 40 - 2 ^ 37)) / 2 ^ 37 = 0 := by
        rw [show (N % 2 ^ 40 &&& (2 ^ 40 - 2 ^ 37)) = 0 by omega, Nat.zero_div]
      rw [Nat.and_div_two_pow, show (2 ^ 40 - 2 ^ 37) / 2 ^ 37 = 2 ^ 3 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod] at h0
      omega
    | succ c =>
      rw [dig_succ]
      exact ih (by omega) c (by omega)

private theorem land_mul (a b : ℕ) : (a &&& (b * 2 ^ 39)) % 2 ^ 39 = 0 := by
  rw [Nat.and_mod_two_pow, Nat.mul_mod_left, Nat.and_zero]

/-- Digits of `larger` from the lowest one up. -/
private theorem larger_split {x y O : ℕ} (hx : x % 2 ^ 40 < 2 ^ 37) (hy : y % 2 ^ 40 < 2 ^ 37)
    (hle : y / 2 ^ 40 ≤ x / 2 ^ 40 + O * 2 ^ 39) :
    larger (2 ^ 39 + 2 ^ 40 * (O * 2 ^ 39)) x y = max (x % 2 ^ 40) (y % 2 ^ 40) +
      2 ^ 40 * larger (O * 2 ^ 39) (x / 2 ^ 40) (y / 2 ^ 40) := by
  have hd := land_mul (x / 2 ^ 40 + O * 2 ^ 39 - y / 2 ^ 40) O
  change y + ((x + (2 ^ 39 + 2 ^ 40 * (O * 2 ^ 39)) - y) &&&
    (((x + (2 ^ 39 + 2 ^ 40 * (O * 2 ^ 39)) - y) &&& (2 ^ 39 + 2 ^ 40 * (O * 2 ^ 39))) -
      ((x + (2 ^ 39 + 2 ^ 40 * (O * 2 ^ 39)) - y) &&&
        (2 ^ 39 + 2 ^ 40 * (O * 2 ^ 39))) >>> 39)) = _ + 2 ^ 40 *
    (y / 2 ^ 40 + ((x / 2 ^ 40 + O * 2 ^ 39 - y / 2 ^ 40) &&&
    (((x / 2 ^ 40 + O * 2 ^ 39 - y / 2 ^ 40) &&& (O * 2 ^ 39)) -
      ((x / 2 ^ 40 + O * 2 ^ 39 - y / 2 ^ 40) &&& (O * 2 ^ 39)) >>> 39)))
  generalize O * 2 ^ 39 = H at *
  rw [land_split (x + (2 ^ 39 + 2 ^ 40 * H) - y) (2 ^ 39 + 2 ^ 40 * H),
    show (x + (2 ^ 39 + 2 ^ 40 * H) - y) % 2 ^ 40 = 2 ^ 39 + x % 2 ^ 40 - y % 2 ^ 40 by omega,
    show (x + (2 ^ 39 + 2 ^ 40 * H) - y) / 2 ^ 40 = x / 2 ^ 40 + H - y / 2 ^ 40 by omega,
    show (2 ^ 39 + 2 ^ 40 * H) % 2 ^ 40 = 2 ^ 39 by omega,
    show (2 ^ 39 + 2 ^ 40 * H) / 2 ^ 40 = H by omega, land_top (by omega)]
  generalize hD : (x / 2 ^ 40 + H - y / 2 ^ 40) &&& H = D at *
  have hs : D >>> 39 = D / 2 ^ 39 := Nat.shiftRight_eq_div_pow _ _
  rw [land_split, hs, Nat.shiftRight_eq_div_pow,
    show (x + (2 ^ 39 + 2 ^ 40 * H) - y) % 2 ^ 40 = 2 ^ 39 + x % 2 ^ 40 - y % 2 ^ 40 by omega,
    show (x + (2 ^ 39 + 2 ^ 40 * H) - y) / 2 ^ 40 = x / 2 ^ 40 + H - y / 2 ^ 40 by omega]
  split
  · rw [show (2 ^ 39 + 2 ^ 40 * D - (2 ^ 39 + 2 ^ 40 * D) / 2 ^ 39) % 2 ^ 40 = 2 ^ 39 - 1 by omega,
      show (2 ^ 39 + 2 ^ 40 * D - (2 ^ 39 + 2 ^ 40 * D) / 2 ^ 39) / 2 ^ 40 =
        D - D / 2 ^ 39 by omega, Nat.and_two_pow_sub_one_eq_mod]
    omega
  · rw [show (0 + 2 ^ 40 * D - (0 + 2 ^ 40 * D) / 2 ^ 39) % 2 ^ 40 = 0 by omega,
      show (0 + 2 ^ 40 * D - (0 + 2 ^ 40 * D) / 2 ^ 39) / 2 ^ 40 = D - D / 2 ^ 39 by omega,
      Nat.and_zero]
    omega

private theorem larger_digits {n x y : ℕ} (hx : x < 2 ^ (40 * n)) (hy : y < 2 ^ (40 * n))
    (h : ∀ c < n, dig x c < 2 ^ 37) (h' : ∀ c < n, dig y c < 2 ^ 37) :
    y ≤ x + ones n * 2 ^ 39 ∧ larger (ones n * 2 ^ 39) x y < 2 ^ (40 * n) ∧
      ∀ c < n, dig (larger (ones n * 2 ^ 39) x y) c = max (dig x c) (dig y c) := by
  induction n generalizing x y with
  | zero =>
    obtain rfl : x = 0 := by simpa using hx
    obtain rfl : y = 0 := by simpa using hy
    simp [ones, larger]
  | succ n ih =>
    obtain ⟨hle, hl, hd⟩ := ih (div_lt hx) (div_lt hy)
      (fun c hc ↦ by rw [← dig_succ]; exact h _ (by omega))
      (fun c hc ↦ by rw [← dig_succ]; exact h' _ (by omega))
    have h0 := h 0 (by omega)
    have h1 := h' 0 (by omega)
    rw [dig_zero] at h0 h1
    have hH : ones (n + 1) * 2 ^ 39 = 2 ^ 39 + 2 ^ 40 * (ones n * 2 ^ 39) := by rw [ones]; ring
    rw [hH, larger_split h0 h1 hle]
    refine ⟨by omega, ?_, fun c hc ↦ ?_⟩
    · rw [Nat.mul_succ, Nat.pow_add]
      omega
    · cases c with
      | zero => simp only [dig_zero]; omega
      | succ c =>
        simp only [dig_succ]
        rw [← hd c (by omega)]
        congr 1
        omega

/-! ## Offsets and their codes -/

private def rep : ℕ → ℕ
  | 0 => 0
  | n + 1 => 1024 ^ n + rep n

private theorem code_from (a : ℕ) (o : List ℕ) :
    o.foldl (fun a g ↦ 1024 * a + (g + 1)) a = a * 1024 ^ o.length + code o := by
  induction o generalizing a with
  | nil => simp [Offset.code]
  | cons g o ih =>
    rw [Offset.code, List.foldl_cons, List.foldl_cons, ih, ih (1024 * 0 + (g + 1)),
      List.length_cons, Nat.pow_succ]
    ring

private theorem code_cons (g : ℕ) (o : List ℕ) :
    code (g :: o) = (g + 1) * 1024 ^ o.length + code o := by
  have := code_from (g + 1) o
  simpa [Offset.code] using this

private theorem code_append (a b : List ℕ) :
    code (a ++ b) = code a * 1024 ^ b.length + code b := by
  rw [Offset.code, List.foldl_append, code_from]
  rfl

private theorem code_lt {o : List ℕ} (h : ∀ g ∈ o, g < 1023) : code o < 1024 ^ o.length := by
  induction o with
  | nil => simp [Offset.code]
  | cons g o ih =>
    have h0 := h g (by simp)
    have h1 := ih fun g hg ↦ h g (by simp [hg])
    have h2 := Nat.mul_le_mul_right (1024 ^ o.length) (show g + 1 ≤ 1023 by omega)
    rw [code_cons, List.length_cons, Nat.pow_succ]
    omega

private theorem code_take {o : List ℕ} (h : ∀ g ∈ o, g < 1023) (n : ℕ) :
    code o / 1024 ^ (o.length - n) = code (o.take n) := by
  have hl : (o.drop n).length = o.length - n := List.length_drop
  have hc := code_append (o.take n) (o.drop n)
  have hd := code_lt (o := o.drop n) fun g hg ↦ h g (List.mem_of_mem_drop hg)
  rw [List.take_append_drop, hl] at hc
  rw [hl] at hd
  rw [hc, Nat.mul_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hd, Nat.add_zero]

private theorem code_map (o : List ℕ) (d : ℕ) :
    code (o.map (· + d)) = code o + d * rep o.length := by
  induction o with
  | nil => simp [Offset.code, rep]
  | cons g o ih =>
    rw [List.map_cons, code_cons, code_cons, ih, List.length_map, List.length_cons, rep]
    ring

private theorem aux_length (gap a : ℕ) (c : List ℕ) : (offsetsAux gap a c).length = c.length := by
  induction c generalizing a with
  | nil => rfl
  | cons z c ih => rw [offsetsAux, List.length_cons, ih, List.length_cons]

private theorem aux_take (gap a n : ℕ) (c : List ℕ) :
    offsetsAux gap a (c.take n) = (offsetsAux gap a c).take n := by
  induction n generalizing c a with
  | zero => simp [offsetsAux]
  | succ n ih =>
    cases c with
    | nil => simp [offsetsAux]
    | cons x xs => simp only [List.take_succ_cons, offsetsAux, ih]

private theorem aux_bound (gap a : ℕ) (c : List ℕ) :
    ∀ g ∈ offsetsAux gap a c, g + gap ≤ a + c.length * gap := by
  induction c generalizing a with
  | nil => simp [offsetsAux]
  | cons z c ih =>
    intro g hg
    rw [List.length_cons, Nat.succ_mul]
    rcases List.mem_cons.mp hg with rfl | hg
    · omega
    · have := ih _ g hg
      omega

variable {gap over : ℕ}

private theorem aux_shift {y a : ℕ} {c : List ℕ} (h : Safe gap over (y :: c))
    (ha : gap + y ≤ a) (d : ℕ) :
    offsetsAux gap (a + d) c = (offsetsAux gap a c).map (· + d) := by
  induction c generalizing y a with
  | nil => rfl
  | cons z c ih =>
    have hz : z ≤ gap + y := h.2.1 z (by simp)
    rw [offsetsAux, offsetsAux, List.map_cons, Nat.add_right_comm a d gap,
      ih h.2.2 (by omega), show a + d - z = a - z + d by omega]

private theorem aux_sorted {y a : ℕ} {c : List ℕ} (h : Safe gap over (y :: c))
    (ha : gap + y ≤ a) : (offsetsAux gap a c).Pairwise (· ≤ ·) ∧
      ∀ g ∈ offsetsAux gap a c, a - (gap + y) ≤ g := by
  induction c generalizing y a with
  | nil => simp [offsetsAux]
  | cons z c ih =>
    have hz : z ≤ gap + y := h.2.1 z (by simp)
    obtain ⟨hp, hl⟩ := ih (a := a + gap) h.2.2 (by omega)
    refine ⟨List.pairwise_cons.mpr ⟨fun g hg ↦ ?_, hp⟩, fun g hg ↦ ?_⟩
    · have := hl g hg
      omega
    · rcases List.mem_cons.mp hg with rfl | hg
      · omega
      · have := hl g hg
        omega

private theorem safe_take {c : List ℕ} (h : Safe gap over c) (n : ℕ) :
    Safe gap over (c.take n) := by
  induction n generalizing c with
  | zero => trivial
  | succ n ih =>
    cases c with
    | nil => trivial
    | cons x c =>
      refine ⟨h.1, fun y hy ↦ h.2.1 y ?_, ih h.2.2⟩
      cases n <;> cases c <;> simp_all

private theorem safe_finite {c : List ℕ} (h : Safe gap over c) : ∀ x ∈ c, x < over := by
  induction c with
  | nil => simp
  | cons y c ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact ih h.2.2 x hx

private theorem offsets_take (x n : ℕ) (c : List ℕ) :
    offsetsOf gap (x :: c.take n) = (offsetsOf gap (x :: c)).take n := aux_take _ _ _ _

private theorem offsets_small {x : ℕ} {c : List ℕ} (h : Safe gap over (x :: c))
    (hc : c.length ≤ 12) (hs : 12 * gap + over < 1000) :
    ∀ g ∈ offsetsOf gap (x :: c), g < 1023 := by
  intro g hg
  have h1 := aux_bound _ _ _ g hg
  have h2 := Nat.mul_le_mul_right gap hc
  have := h.1
  omega

private theorem offsets_step {x y o : ℕ} {c : List ℕ} (h : Safe gap over (y :: c))
    (ho : gap + x = y + o) :
    offsetsOf gap (x :: y :: c) = o :: (offsetsOf gap (y :: c)).map (· + o) := by
  change (gap + x - y) :: offsetsAux gap (gap + x + gap) c =
    o :: (offsetsAux gap (gap + y) c).map (· + o)
  rw [← aux_shift h le_rfl, show gap + x + gap = gap + y + o by omega,
    show gap + x - y = o by omega]

private theorem mask_byte (x : ℕ) : Nat.land x 255 = x % 256 :=
  Nat.and_two_pow_sub_one_eq_mod x 8

private theorem key_eq {R : ℕ} {c : List ℕ} {y : ℕ} (h : Fits gap over R (y :: c)) :
    c.length ≤ 12 ∧ key R = code (offsetsOf gap (y :: c)) * 1024 ^ (12 - c.length) := by
  have hl := h.length
  rw [List.length_cons] at hl
  refine ⟨by omega, ?_⟩
  change Nat.shiftLeft (Nat.land (R >>> 16) (2 ^ 120 - 1)) (Nat.land R 255) = _
  rw [mask_byte, ← h.key, show 1024 = 2 ^ 10 by rfl, ← Nat.pow_mul,
    show 10 * (12 - c.length) = R % 256 by omega, ← Nat.shiftLeft_eq]
  exact congrArg (· <<< (R % 256)) (Nat.and_two_pow_sub_one_eq_mod _ _)

private theorem move_digits {m o : ℕ} (hm : m < 12) (ho : o < 256) :
    (o * 1299343104384081987198247370753025 + 1298074214633706907132624082305024) /
      2 ^ (10 * (11 - m)) = 1024 ^ m + o * rep (m + 1) := by
  interval_cases m <;> norm_num [rep] <;> omega

/-- A correct link names the first offsets after a move, for all records of the range. -/
private theorem link_sound {e K A B R o x y n : ℕ} {c : List ℕ} (hs : 12 * gap + over < 1000)
    (h : link e K A B
      (o * 1299343104384081987198247370753025 + 1298074214633706907132624082305024) = 0)
    (he : e + 10 * n = 120) (hA : A ≤ key R) (hB : key R ≤ B) (hf : Fits gap over R (y :: c))
    (hx : gap + x = y + o) (ho : o < 256) :
    n ≤ c.length + 1 ∧ K = code ((offsetsOf gap (x :: y :: c)).take n) := by
  obtain ⟨hc, hk⟩ := key_eq hf
  have hsmall := offsets_small hf.safe hc hs
  have hlen : (offsetsOf gap (y :: c)).length = c.length := aux_length _ _ _
  have hlt := code_lt hsmall
  rw [hlen] at hlt
  generalize hX : o * 1299343104384081987198247370753025 +
    1298074214633706907132624082305024 = X at h
  change (((A >>> (e + 10) + X >>> e) - K) + (K - (A >>> (e + 10) + X >>> e))) +
    ((B >>> (e + 10) - A >>> (e + 10)) +
      (110 - e) * (1 - (A >>> (e + 10) &&& (2 ^ 10 - 1)))) = 0 at h
  rw [Nat.and_two_pow_sub_one_eq_mod] at h
  simp only [Nat.shiftRight_eq_div_pow] at h
  have h1 := Nat.div_le_div_right (c := 2 ^ (e + 10)) hA
  have h2 := Nat.div_le_div_right (c := 2 ^ (e + 10)) hB
  have hu : A / 2 ^ (e + 10) = key R / 2 ^ (e + 10) := by omega
  rw [hu] at h
  have h3 : (110 - e) * (1 - key R / 2 ^ (e + 10) % 2 ^ 10) = 0 := by omega
  have hK : K = key R / 2 ^ (e + 10) + X / 2 ^ e := by omega
  cases n with
  | zero =>
    obtain rfl : e = 120 := by omega
    refine ⟨by omega, ?_⟩
    have hb : key R < 2 ^ 120 := by
      rw [hk]
      calc _ < 1024 ^ c.length * 1024 ^ (12 - c.length) :=
            Nat.mul_lt_mul_of_pos_right hlt (by positivity)
        _ = 2 ^ 120 := by rw [← Nat.pow_add, show c.length + (12 - c.length) = 12 by omega]; rfl
    rw [hK, List.take_zero]
    change _ = 0
    omega
  | succ m =>
    have he' : 2 ^ (e + 10) = 1024 ^ (12 - m) := by
      rw [show 1024 = 2 ^ 10 by rfl, ← Nat.pow_mul]
      congr 1
      omega
    rw [he'] at hK h3
    have hm : m ≤ c.length := by
      by_contra hm
      rw [hk, show 12 - c.length = (m - c.length - 1) + 1 + (12 - m) by omega,
        Nat.pow_add _ _ (12 - m), ← Nat.mul_assoc, Nat.mul_div_cancel _ (by positivity),
        Nat.pow_succ, ← Nat.mul_assoc, show 2 ^ 10 = 1024 by rfl, Nat.mul_mod_left] at h3
      omega
    refine ⟨by omega, ?_⟩
    have hq : key R / 1024 ^ (12 - m) = code ((offsetsOf gap (y :: c)).take m) := by
      rw [← code_take hsmall m, hk, hlen,
        show 12 - m = (c.length - m) + (12 - c.length) by omega, Nat.pow_add,
        Nat.mul_div_mul_right _ _ (by positivity)]
    rw [hK, hq, ← hX, show e = 10 * (11 - m) by omega, move_digits (by omega) ho,
      offsets_step hf.safe hx, List.take_succ_cons, ← List.map_take, code_cons, code_map,
      List.length_map, List.length_take, hlen, min_eq_left hm, rep]
    ring

/-! ## One move -/

/-- Prices of nested intervals telescope. -/
private theorem score_le (q : Quadrature) (i : ℕ) (o : List ℕ) {n : ℕ} (hn : n ≤ o.length) :
    q.score i (o.take n) ≤ ∑ j ∈ Finset.range n, q.delta i (o.take (j + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := ih (by omega)
    have hd : (o.take (n + 1)).dropLast = o.take n := by
      rw [List.dropLast_eq_take, List.length_take, min_eq_left hn, List.take_take]
      simp
    rw [Finset.sum_range_succ, Quadrature.delta, hd]
    omega

private theorem price_le {r : Row} {i C x n : ℕ} {h : List ℕ} (hC : Priced r i C)
    (hg : 12 * r.gap + r.over < 1000) (he : C % 256 + 10 * n = 120)
    (hs : Safe r.gap r.over (x :: h)) (hn : n ≤ h.length)
    (hK : C >>> 48 = code ((offsetsOf r.gap (x :: h)).take n)) :
    r.control i x + (C >>> 8) % 2 ^ 40 ≤ r.prices.price i h x := by
  have hp := hC.length
  have hlen : (offsetsOf r.gap (x :: h)).length = h.length := aux_length _ _ _
  have ho : (h.take n).length = n := by rw [List.length_take, min_eq_left hn]
  have hs' : Safe r.gap r.over (x :: h.take n) := by simpa using safe_take hs (n + 1)
  have hle := hC.le ((offsetsOf r.gap (x :: h)).take n)
    (by rw [← offsets_take]; exact (aux_sorted hs' le_rfl).1)
    (by rw [← offsets_take]; exact offsets_small hs' (by omega) hg)
    (by rw [List.length_take, hlen, min_eq_left hn]; exact he) hK
  refine Nat.add_le_add_left (hle.trans ((score_le _ _ _ (by omega)).trans ?_)) _
  refine le_trans (Finset.sum_le_sum fun j hj ↦ ?_) (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (show n ≤ min h.length (r.p - 1) by omega)) fun _ _ _ ↦ Nat.zero_le _)
  have hv : valid r.over (x :: h.take (j + 1)) := by
    rw [valid, List.all_eq_true]
    intro y hy
    rw [decide_eq_true_eq]
    exact safe_finite (by simpa using safe_take hs (j + 1 + 1)) y hy
  change _ ≤ if valid r.over (x :: h.take (j + 1)) then
    r.q.delta i (offsetsOf r.gap (x :: h.take (j + 1))) else 0
  rw [ite_eq_left hv, offsets_take]

private theorem cast_eq (R : ℕ) : cast R = lanes R := by
  change (R >>> 136) <<< (40 * Nat.land (R >>> 8) 255) = _
  rw [mask_byte, lanes]

/-- The claim of a record for all moves at one distance. -/
private def Handled (r : Row) (i R o : ℕ) : Prop :=
  ∀ y c t x v, Fits r.gap r.over R (y :: c) → x < r.over → r.gap + x = y + o →
    r.prices.chain.Run (i + 1) (x :: (y :: c ++ t)) v →
      dig (cast R) (y + r.gap) ≤ r.prices.price i (y :: c ++ t) x + v

private theorem controls_digits {r : Row} {i E : ℕ} (h : controls r i E = true) :
    ∀ e < 2 * r.over + 2 * r.gap, 2 ^ 39 ≤ dig E e ∧ dig E e ≤ 2 ^ 39 + 2 ^ 38 ∧
      (r.gap ≤ e → e < r.gap + r.over → dig E e ≤ 2 ^ 39 + r.control i (e - r.gap)) := by
  intro e he
  have hd : Nat.land (E >>> (40 * e)) 1099511627775 = dig E e :=
    Nat.and_two_pow_sub_one_eq_mod _ 40
  have := allBelow_iff.mp h e he
  change (Nat.ble 549755813888 (Nat.land (E >>> (40 * e)) 1099511627775) &&
    Nat.ble (Nat.land (E >>> (40 * e)) 1099511627775) 824633720832 &&
      (Nat.ble (e + 1) r.gap || Nat.ble (r.gap + r.over) e ||
        Nat.ble (Nat.land (E >>> (40 * e)) 1099511627775)
          (549755813888 + r.control i (e - r.gap)))) = true at this
  simp only [hd, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at this
  omega

private theorem above_zero {H Q M : ℕ} (h : above H Q M = 0) : H ≤ (Q - M) &&& H :=
  Nat.le_of_sub_eq_zero h

private theorem shift_form {e : ℕ} (h : e ≤ 120 ∧ e % 10 = 0) : ∃ n, e + 10 * n = 120 :=
  ⟨(120 - e) / 10, by omega⟩

private theorem offsets_mask (x : ℕ) :
    Nat.land x 1329227995784915872903807060280344575 = x % 2 ^ 120 :=
  Nat.and_two_pow_sub_one_eq_mod x 120

variable {r : Row} {i : ℕ} {here later cells : ℕ → ℕ} {last last' H O E bad full top : ℕ}

/-- The comparison made for distance `o` with price record `C` and history record `J`. -/
private def Tested (H O E M A B o J C : ℕ) : Prop :=
  link (Nat.land J 255) (Nat.land (J >>> 16) 1329227995784915872903807060280344575) A B
    (o * 1299343104384081987198247370753025 + 1298074214633706907132624082305024) = 0 ∧
  link (Nat.land C 255) (C >>> 48) A B
    (o * 1299343104384081987198247370753025 + 1298074214633706907132624082305024) = 0 ∧
  above H (E >>> (40 * o) + (Nat.land (C >>> 8) 1099511627775 * O + cast J >>> (40 * o))) M = 0

private theorem tested_sound (hL : Layout r H O bad full) (hE : controls r i E = true)
    {M A B o J C R : ℕ} (hC : Priced r i C) (hJ : Secured r (i + 1) J)
    (hM : M < 2 ^ (40 * r.over)) (hm : ∀ c < r.over, dig M c < 2 ^ 37)
    (ho : o < r.over + r.gap) (h : Tested H O E M A B o J C)
    (hA : A ≤ key R) (hB : key R ≤ B)
    (hR : ∀ c < r.over, dig (cast R) (c + r.gap) ≤ dig M c) : Handled r i R o := by
  intro y c t x v hf hx hxy run
  obtain ⟨hs1, hs2, _, _⟩ := hL.size
  obtain ⟨h1, h2, h3⟩ := h
  rw [mask_byte, offsets_mask] at h1
  rw [mask_byte] at h2
  obtain ⟨n, hn⟩ := shift_form hJ.form
  obtain ⟨m, hm'⟩ := shift_form hC.form
  obtain ⟨hn1, hn2⟩ := link_sound hs2 h1 hn hA hB hf hxy (by omega)
  obtain ⟨hm1, hm2⟩ := link_sound hs2 h2 hm' hA hB hf hxy (by omega)
  have hy : y < r.over := hf.safe.1
  have hsafe : Safe r.gap r.over (x :: y :: c) := ⟨hx, by simp; omega, hf.safe⟩
  -- the numerical comparison
  have hv : Nat.land (C >>> 8) 1099511627775 = (C >>> 8) % 2 ^ 40 :=
    Nat.and_two_pow_sub_one_eq_mod _ 40
  have hO : O = ones r.over := by rw [hL.ones, ones_eq]
  rw [hL.marks, hv, hO] at h3
  have hJs : ∀ e, dig (cast J) e < 2 ^ 37 := by rw [cast_eq]; exact hJ.small
  have hCs := hC.small
  have hQ : ∀ c < r.over, dig (E >>> (40 * o) + ((C >>> 8) % 2 ^ 40 * ones r.over +
      cast J >>> (40 * o))) c = dig E (c + o) + (C >>> 8) % 2 ^ 40 + dig (cast J) (c + o) := by
    intro c hc
    rw [dig_add (n := r.over) _ c hc, dig_shift, dig_shift]
    intro c hc
    rw [dig_shift, dig_shift]
    have := controls_digits hE (c + o) (by omega)
    have := hJs (c + o)
    omega
  have key := (above_digits hM (fun c hc ↦ (hm c hc).trans (by decide)) (fun c hc ↦ by
    rw [hQ c hc]
    have := controls_digits hE (c + o) (by omega)
    omega)).2 (above_zero h3) y hy
  rw [hQ y hy] at key
  have hctl := (controls_digits hE (y + o) (by omega)).2.2 (by omega) (by omega)
  rw [show y + o - r.gap = x by omega] at hctl
  -- the price and the remaining cost
  have hprice := (price_le hC hs2 hm' hsafe hm1 hm2).trans (r.prices.price_mono i (y :: c) t x)
  have hrest : dig (cast J) (y + o) ≤ v := by
    rw [show y + o = x + r.gap by omega, cast_eq]
    refine hJ.le x ((y :: c).take n) ((y :: c).drop n ++ t) v ⟨?_, ?_, ?_⟩ ?_
    · simpa using safe_take hsafe (n + 1)
    · rw [List.length_cons, List.length_take, min_eq_left (by simpa using hn1)]
      omega
    · rw [hn2, offsets_take]
    · rw [List.cons_append, ← List.append_assoc, List.take_append_drop]
      exact run
  have := hR y hy
  omega

private theorem moves_sound {M A B S n w g : ℕ}
    (h : moves later cells last last' H O E M A B S n w g = 0) :
    ∀ o, S.testBit o = true → g.testBit o = true ∨
      ∃ j k, j ≤ last' ∧ k ≤ last ∧ Tested H O E M A B o (later j) (pick cells k) := by
  induction n generalizing w g with
  | zero =>
    change S - (S &&& g) = 0 at h
    intro o ho
    have he : S &&& g = S := le_antisymm Nat.and_le_left (Nat.le_of_sub_eq_zero h)
    rw [← he, Nat.testBit_and, Bool.and_eq_true] at ho
    exact Or.inl ho.2
  | succ n ih =>
    have he : moves later cells last last' H O E M A B S (n + 1) w g =
      (((Nat.land (w >>> 8) 65535 - last') + (Nat.land (w >>> 24) 65535 - last)) +
        ((link (Nat.land (later (Nat.land (w >>> 8) 65535)) 255)
            (Nat.land (later (Nat.land (w >>> 8) 65535) >>> 16)
              1329227995784915872903807060280344575) A B
            (Nat.land w 255 * 1299343104384081987198247370753025 +
              1298074214633706907132624082305024) +
          link (Nat.land (pick cells (Nat.land (w >>> 24) 65535)) 255)
            (pick cells (Nat.land (w >>> 24) 65535) >>> 48) A B
            (Nat.land w 255 * 1299343104384081987198247370753025 +
              1298074214633706907132624082305024)) +
          above H (E >>> (40 * Nat.land w 255) +
            (Nat.land (pick cells (Nat.land (w >>> 24) 65535) >>> 8) 1099511627775 * O +
              cast (later (Nat.land (w >>> 8) 65535)) >>> (40 * Nat.land w 255))) M)) +
      moves later cells last last' H O E M A B S n (w >>> 40)
        (Nat.lor g (1 <<< Nat.land w 255)) := rfl
    rw [he] at h
    intro o ho
    have h' := Nat.eq_zero_of_add_eq_zero_right h
    rcases ih (Nat.eq_zero_of_add_eq_zero_left h) o ho with hg | hg
    · change (g ||| 1 <<< Nat.land w 255).testBit o = true at hg
      rw [Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow,
        decide_eq_true_eq] at hg
      rcases hg with hg | rfl
      · exact Or.inl hg
      · simp only [Nat.add_eq_zero_iff] at h'
        exact Or.inr ⟨_, _, Nat.le_of_sub_eq_zero h'.1.1, Nat.le_of_sub_eq_zero h'.1.2,
          h'.2.1.1, h'.2.1.2, h'.2.2⟩
    · exact Or.inr hg

/-! ## Trees -/

/-- Facts about one record of a subtree with extreme keys `A`, `B` and values `M`. All
distances outside `g` are done. -/
private structure Held (r : Row) (i M A B g R : ℕ) : Prop where
  form : R % 256 ≤ 120 ∧ R % 256 % 10 = 0
  small : ∀ e, dig (cast R) e < 2 ^ 37
  low : A ≤ key R
  high : key R ≤ B
  le : ∀ c < r.over, dig (cast R) (c + r.gap) ≤ dig M c
  moves : ∀ o < r.over + r.gap, g.testBit o = true ∨ Handled r i R o

/-- The conclusion for the records from `s` to `s'`. -/
private structure Covers (r : Row) (i : ℕ) (here : ℕ → ℕ) (g s M A B s' : ℕ) : Prop where
  lt : s < s'
  order : A ≤ B
  bound : M < 2 ^ (40 * r.over)
  small : ∀ c < r.over, dig M c < 2 ^ 37
  held : ∀ d, s ≤ d → d < s' → Held r i M A B g (here d)

private theorem Covers.close (K : Known r i later cells last last' H O E bad full top)
    {g S s M A B s' n w : ℕ} (h : Covers r i here (Nat.lor g S) s M A B s')
    (hw : moves later cells last last' H O E M A B S n w 0 = 0) : Covers r i here g s M A B s' where
  lt := h.lt
  order := h.order
  bound := h.bound
  small := h.small
  held d h1 h2 := by
    have hd := h.held d h1 h2
    refine { hd with moves := fun o ho ↦ ?_ }
    rcases hd.moves o ho with hg | hg
    · change (g ||| S).testBit o = true at hg
      rw [Nat.testBit_or, Bool.or_eq_true] at hg
      refine hg.imp id fun hS ↦ ?_
      rcases moves_sound hw o hS with h0 | ⟨j, k, hj, hk, ht⟩
      · simp at h0
      · exact tested_sound K.layout K.control (K.prices k hk) (K.histories j hj) h.bound h.small
          ho ht hd.low hd.high hd.le
    · exact Or.inr hg

private theorem Covers.leaf (K : Known r i later cells last last' H O E bad full top) {g s : ℕ}
    (hb : Nat.land (cast (here s)) bad = 0) (hz : cast (here s) >>> (40 * (r.over + r.gap)) = 0)
    (hf : here s % 256 ≤ 120 ∧ here s % 256 % 10 = 0) (hg : full - Nat.land full g = 0) :
    Covers r i here g s (cast (here s) >>> (40 * r.gap)) (key (here s)) (key (here s)) (s + 1) := by
  have hlt : cast (here s) < 2 ^ (40 * (r.over + r.gap)) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff] at hz
    exact hz.resolve_left (by positivity)
  have hsmall : ∀ e, dig (cast (here s)) e < 2 ^ 37 := by
    intro e
    by_cases he : e < r.over + r.gap
    · rw [K.layout.high, ones_eq] at hb
      exact small_digits hb e he
    · rw [dig_of_lt hlt (by omega)]
      decide
  refine ⟨Nat.lt_succ_self s, le_rfl, ?_, fun c _ ↦ by rw [dig_shift]; exact hsmall _, ?_⟩
  · rw [Nat.shiftRight_eq_div_pow]
    apply Nat.div_lt_of_lt_mul
    rwa [← Nat.pow_add, show 40 * r.gap + 40 * r.over = 40 * (r.over + r.gap) by ring]
  · intro d h1 h2
    obtain rfl : d = s := by omega
    refine ⟨hf, hsmall, le_rfl, le_rfl, fun c _ ↦ by rw [dig_shift], fun o ho ↦ Or.inl ?_⟩
    have he : full &&& g = full := le_antisymm Nat.and_le_left (Nat.le_of_sub_eq_zero hg)
    have ht : full.testBit o = true := by
      rw [K.layout.all, Nat.testBit_two_pow_sub_one, decide_eq_true ho]
    rw [← he, Nat.testBit_and, Bool.and_eq_true] at ht
    exact ht.2

private theorem Covers.join (K : Known r i later cells last last' H O E bad full top)
    {g s M A B s' N C D s'' : ℕ} (h : Covers r i here g s M A B s')
    (h' : Covers r i here g s' N C D s'') (hBC : B ≤ C) :
    Covers r i here g s (larger H M N) A D s'' := by
  have hO : O = ones r.over := by rw [K.layout.ones, ones_eq]
  obtain ⟨_, hl, hd⟩ := larger_digits h.bound h'.bound h.small h'.small
  rw [← hO, ← K.layout.marks] at hl hd
  refine ⟨h.lt.trans h'.lt, h.order.trans (hBC.trans h'.order), hl, fun c hc ↦ ?_, ?_⟩
  · rw [hd c hc]
    exact max_lt (h.small c hc) (h'.small c hc)
  · intro d h1 h2
    by_cases hs : d < s'
    · have := h.held d h1 hs
      exact { this with
        high := this.high.trans (hBC.trans h'.order)
        le := fun c hc ↦ by rw [hd c hc]; exact (this.le c hc).trans (le_max_left _ _) }
    · have := h'.held d (by omega) h2
      exact { this with
        low := (h.order.trans hBC).trans this.low
        le := fun c hc ↦ by rw [hd c hc]; exact (this.le c hc).trans (le_max_right _ _) }

private theorem visit_sound (K : Known r i later cells last last' H O E bad full top) (t : Tree)
    {s g : ℕ} {next : ℕ → ℕ → ℕ → ℕ → ℕ}
    (h : visit here later cells last last' H O E r.gap r.over bad full t s g next = 0) :
    ∃ M A B s', next M A B s' = 0 ∧ Covers r i here g s M A B s' := by
  induction t generalizing s g next with
  | leaf S w =>
    have he : visit here later cells last last' H O E r.gap r.over bad full (.leaf S w) s g next =
      (((Nat.land (cast (here s)) bad + cast (here s) >>> (40 * (r.over + r.gap))) +
        ((Nat.land (here s) 255 - 120) + Nat.land (here s) 255 % 10)) +
      ((full - Nat.land full (Nat.lor g S)) +
        (moves later cells last last' H O E (cast (here s) >>> (40 * r.gap)) (key (here s))
          (key (here s)) S (Nat.land w 255) (w >>> 8) 0 +
        next (cast (here s) >>> (40 * r.gap)) (key (here s)) (key (here s)) (s + 1)))) := rfl
    rw [he, mask_byte (here s)] at h
    simp only [Nat.add_eq_zero_iff] at h
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6, h7⟩ := h
    exact ⟨_, _, _, _, h7, (Covers.leaf K h1 h2 ⟨by omega, h4⟩ h5).close K h6⟩
  | node S w left right ihl ihr =>
    obtain ⟨M, A, B, s', h1, hl⟩ := ihl (g := Nat.lor g S) h
    obtain ⟨N, C, D, s'', h2, hr⟩ := ihr (g := Nat.lor g S) h1
    have h3 : (B - C) + (moves later cells last last' H O E (larger H M N) A D S
      (Nat.land w 255) (w >>> 8) 0 + next (larger H M N) A D s'') = 0 := h2
    simp only [Nat.add_eq_zero_iff] at h3
    exact ⟨_, _, _, _, h3.2.2, (hl.join K hr (Nat.le_of_sub_eq_zero h3.1)).close K h3.2.1⟩

/-- A batch with no failures proves the records from `s` up to `e`. -/
theorem rows_sound (K : Known r i later cells last last' H O E bad full top) {s e : ℕ} {t : Tree}
    (h : Nat.beq (rows here later cells last last' H O E r.gap r.over bad full top s e t) 0 =
      true) :
    ∀ d, s ≤ d → d < e → Secured r i (here d) := by
  obtain ⟨M, A, B, s', h0, hc⟩ := visit_sound K t (Nat.eq_of_beq_eq_true h)
  have h1 : (e - s') + above H (H + top * O) M = 0 := h0
  have hO : O = ones r.over := by rw [K.layout.ones, ones_eq]
  have ht := K.small
  intro d hd he
  have hR := hc.held d hd (by omega)
  refine ⟨hR.form, by rw [← cast_eq]; exact hR.small, fun y c t v hf run ↦ ?_⟩
  rw [← cast_eq]
  change dig (cast (here d)) (y + r.gap) ≤ v
  have hy : y < r.over := hf.safe.1
  cases run with
  | done => exact absurd K.stage (lt_irrefl _)
  | @step _ _ x v hi hx run =>
    have hx' : x ≤ r.over ∧ (y = r.over ∨ x = r.over ∨ y ≤ r.gap + x) := hx
    by_cases hxo : x = r.over
    · obtain ⟨w, hw, htop⟩ := K.over
      have hw := hw _ _ run
      have hq : ∀ c < r.over, dig (H + top * O) c = 2 ^ 39 + top := by
        intro c hc
        rw [K.layout.marks, hO, Nat.mul_comm (ones r.over), ← Nat.add_mul]
        exact (dig_const (by omega)).2 c hc
      have := (above_digits hc.bound (fun c h ↦ (hc.small c h).trans (by decide)) (fun c hc ↦ by
        rw [hq c hc]; omega)).2 (by rw [← hO, ← K.layout.marks]; exact above_zero (by omega)) y hy
      rw [hq y hy] at this
      have := hR.le y hy
      have hp : r.control i r.over ≤ r.prices.price i (y :: c ++ t) x := by
        rw [hxo]
        exact Nat.le_add_right _ _
      change _ ≤ r.prices.price i (y :: c ++ t) x + v
      omega
    · rcases hR.moves (r.gap + x - y) (by omega) with h | h
      · simp at h
      · exact h y c t x v hf (by omega) (by omega) run

/-- The bound for all histories at the previous stage. The first record has no offsets. -/
theorem base_sound (K : Known r i later cells last last' H O E bad full top) {v : ℕ}
    (h0 : later 0 % 256 = 120 ∧ (later 0 >>> 16) % 2 ^ 120 = 0)
    (hv : v ≤ top) (h : Nat.beq (base (later 0) H O E r.gap v) 0 = true) : Rooted r i v := by
  have hO : O = ones r.over := by rw [K.layout.ones, ones_eq]
  have ht := K.small
  have hJ := K.histories 0 (Nat.zero_le _)
  have hJs : ∀ e, dig (cast (later 0)) e < 2 ^ 37 := by rw [cast_eq]; exact hJ.small
  have h1 : above H (E >>> (40 * r.gap) + cast (later 0) >>> (40 * r.gap)) (v * O) = 0 :=
    Nat.eq_of_beq_eq_true h
  intro c w run
  cases run with
  | done => exact absurd K.stage (lt_irrefl _)
  | @step _ _ x w hi hx run =>
    have hx' : x ≤ r.over := hx.1
    have hp : r.control i x ≤ r.prices.chain.price i c x := Nat.le_add_right _ _
    by_cases hxo : x = r.over
    · obtain ⟨u, hu, htop⟩ := K.over
      have := hu _ _ run
      rw [hxo] at hp ⊢
      omega
    · have hq : ∀ c < r.over, dig (E >>> (40 * r.gap) + cast (later 0) >>> (40 * r.gap)) c =
          dig E (c + r.gap) + dig (cast (later 0)) (c + r.gap) := by
        intro c hc
        have := dig_add (n := r.over) (E := E >>> (40 * r.gap)) (v := 0)
          (J := cast (later 0) >>> (40 * r.gap)) (fun c hc ↦ ?_) c hc
        · simpa [dig_shift] using this
        · rw [dig_shift, dig_shift]
          have := controls_digits K.control (c + r.gap) (by omega)
          have := hJs (c + r.gap)
          omega
      have hd := dig_const (n := r.over) (v := v) (by omega)
      rw [hO, K.layout.marks, hO] at h1
      have := (above_digits hd.1 (fun c hc ↦ by rw [hd.2 c hc]; omega) (fun c hc ↦ by
        rw [hq c hc]
        have := controls_digits K.control (c + r.gap) (by omega)
        omega)).2 (above_zero h1) x (by omega)
      rw [hd.2 x (by omega), hq x (by omega)] at this
      have hc := (controls_digits K.control (x + r.gap) (by omega)).2.2 (by omega) (by omega)
      rw [Nat.add_sub_cancel] at hc
      have hrest : dig (cast (later 0)) (x + r.gap) ≤ w := by
        rw [cast_eq]
        exact hJ.le x [] c w ⟨⟨by omega, by simp, trivial⟩, by simp [h0.1], h0.2⟩ run
      omega

/-- Nothing is claimed after the last stage. -/
theorem secured_none {r : Row} {i : ℕ} : Secured r i 120 := by
  have h : ∀ e, (lanes 120 >>> (40 * e)) % 2 ^ 40 = 0 := by simp [lanes]
  exact ⟨by decide, fun e ↦ by rw [h]; decide, fun _ _ _ _ _ _ ↦ by rw [h]; exact Nat.zero_le _⟩

theorem rooted_none {r : Row} {i : ℕ} : Rooted r i 0 := fun _ _ _ ↦ Nat.zero_le _

end Frontier.Benchmark.Generic.Check.Tree
