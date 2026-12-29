/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.BenchmarkCheckMoves
public import Frontier.Results.BenchmarkCheckPacket

/-!
# Packed certificates for integer paths

A record describes a history by its length and its base-256 code. Its claim
is conditional on a matching history. In particular, we never need to decode
or trust arbitrary byte strings. The same convention applies to interval
offsets. Each cumulative interval price cites at most one shorter prefix.

For each history we collect the bits of the moves justified by the witnesses.
Equality with the mask inherited from the parent checks coverage, even for
unsorted or repeated witnesses. The rest of the moves inherit the parent's
stronger bound.
-/

@[expose] public noncomputable section

namespace Frontier.Benchmark.Generic.Check.Tally

open Finset Quadrature
open Frontier.Benchmark.Check (allBelow allBelow_iff)
open Moves (Bytes code)

/- Direct natural number operations keep the inner loops small under kernel reduction. -/
local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " /ₙ " => Nat.div
local infixl:70 " &ₙ " => Nat.land
local infixl:75 " >>>ₙ " => Nat.shiftRight
local infixl:75 " <<<ₙ " => Nat.shiftLeft

/-- A table consists of pages of 64 records. Surplus bits are ignored. -/
structure Table where
  size : ℕ
  page : ℕ → ℕ

/-- Internal node of a generated binary tree of pages. -/
def fork (k : ℕ) (l r : ℕ → ℕ) (i : ℕ) : ℕ :=
  (bif Nat.ble k i then r else l) i

/-- Evaluate the index before traversing the tree so repeated reads of a page share work. -/
def lookup (f : ℕ → ℕ) (i : ℕ) : ℕ :=
  Nat.rec (motive := fun _ ↦ ℕ) 0 (fun j _ ↦ f j) (i +ₙ 1)

/-- Both layouts start with a 40-bit value, a 4-bit length and twelve history bytes.
Interval records end with a 16-bit link and two 8-bit window parameters.
History records end with a 40-bit ceiling and an 88-bit mask. -/
def record (s : Table) (width i : ℕ) : ℕ :=
  lookup s.page (i >>>ₙ 6) >>>ₙ ((i &ₙ 63) *ₙ width)

def value (w : ℕ) : ℕ := w &ₙ 1099511627775
def len (w : ℕ) : ℕ := (w >>>ₙ 40) &ₙ 15
def payload (w : ℕ) : ℕ := (w >>>ₙ 44) &ₙ 79228162514264337593543950335
def link (w : ℕ) : ℕ := (w >>>ₙ 140) &ₙ 65535
def first (w : ℕ) : ℕ := (w >>>ₙ 156) &ₙ 255
def count (w : ℕ) : ℕ := (w >>>ₙ 164) &ₙ 255
def ceiling (w : ℕ) : ℕ := (w >>>ₙ 140) &ₙ 1099511627775
def active (w : ℕ) : ℕ := (w >>>ₙ 180) &ₙ 309485009821345068724781055

def cell (s : Table) (i : ℕ) := record s 172 i
def entry (l : Table) (i : ℕ) := record l 268 i

def low (z n : ℕ) : ℕ := z &ₙ ((1 <<<ₙ (8 *ₙ n)) -ₙ 1)

private theorem low_code {c : List ℕ} (hc : Bytes c) (n : ℕ) :
    low (code c) n = code (c.take n) := by
  rw [← Moves.low_code c n hc]
  change code c &&& ((1 <<< (8 * n)) - 1) = code c % (1 <<< (8 * n))
  rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]

private theorem mask_eq (x n : ℕ) : Nat.land x (2 ^ n - 1) = x % 2 ^ n :=
  Nat.and_two_pow_sub_one_eq_mod x n

private theorem len_lt (w : ℕ) : len w < 16 := by
  change Nat.land (w >>> 40) (2 ^ 4 - 1) < 2 ^ 4
  rw [mask_eq]
  exact Nat.mod_lt _ (by decide)

def testRange (f : ℕ → Bool) (start size : ℕ) : Bool :=
  Nat.rec (motive := fun _ ↦ Bool) true (fun j ok ↦ f (start +ₙ j) && ok) size

private theorem testRange_sound {f : ℕ → Bool} {start size : ℕ}
    (h : testRange f start size = true) :
    ∀ i, start ≤ i → i < start + size → f i = true := by
  induction size with
  | zero => intros; omega
  | succ n ih =>
    change (f (start + n) && testRange f start n) = true at h
    rw [Bool.and_eq_true] at h
    intro i hi hu
    by_cases he : i = start + n
    · exact he.symm ▸ h.1
    · exact ih h.2 i hi (by omega)

/-! ## Observation sums directly from packed offsets -/

def byte (z j : ℕ) : ℕ := ((z >>>ₙ (8 *ₙ j)) &ₙ 255) -ₙ 1

private theorem byte_eq {o : List ℕ} (ho : Bytes o) {j : ℕ} (hj : j < o.length) :
    byte (code o) j = back o j := by
  induction j generalizing o with
  | zero =>
    cases o with
    | nil => simp at hj
    | cons x xs =>
      have hx := ho x (by simp)
      change Nat.land (code (x :: xs)) (2 ^ 8 - 1) - 1 = x
      rw [mask_eq, Moves.code, show 2 ^ 8 = 256 by decide, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega : x + 1 < 256), Nat.add_sub_cancel]
  | succ j ih =>
    cases o with
    | nil => simp at hj
    | cons x xs =>
      have hx := ho x (by simp)
      have hd : code (x :: xs) >>> 8 = code xs := by
        rw [Moves.code, Nat.shiftRight_eq_div_pow, show 2 ^ 8 = 256 by decide,
          Nat.add_mul_div_left _ _ (by decide : 0 < 256),
          Nat.div_eq_of_lt (by omega : x + 1 < 256), zero_add]
      change (code (x :: xs) >>> (8 * (j + 1)) &&& 255) - 1 = back xs j
      rw [Nat.mul_succ, Nat.add_comm, Nat.shiftRight_add, hd]
      exact ih (fun y hy ↦ ho y (by simp [hy])) (by simpa using hj)

private theorem span_eq {o : List ℕ} (ho : Bytes o) (hn : 0 < o.length) :
    byte (code o) (o.length - 1) = span o := by
  rw [byte_eq ho (by omega)]
  simp only [back, span, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
    List.getD_eq_getElem?_getD]

private theorem small {o : List ℕ} (ho : Bytes o) (hn : o.length < 16) :
    Packet.small o = true := by
  rw [Packet.small, Bool.and_eq_true, decide_eq_true_eq, allBelow_iff]
  refine ⟨by omega, fun j hj ↦ ?_⟩
  have hs : span o < 256 := by
    rcases List.mem_cons.mp (List.getLastD_mem_cons (a := 0) (l := o)) with h | h
    · rw [span, h]; decide
    · exact (ho _ h).trans (by decide)
  have hj' : j < o.length := by omega
  have hb : back o j < 256 := by
    rw [back, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
    exact (ho _ (List.getElem_mem hj')).trans (by decide)
  exact decide_eq_true ⟨(Nat.sub_le _ _).trans_lt hs, hb⟩

def accumulate (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ ↦ ℕ) 0 (fun j a ↦ f j +ₙ a) n

private theorem accumulate_eq (f : ℕ → ℕ) (n : ℕ) : accumulate f n = ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp [accumulate]
  | succ n ih =>
    change f n + accumulate f n = _
    rw [ih, sum_range_succ, Nat.add_comm]

/-- All observation positions share one sum of shifted mass streams. -/
def moment (m : ℕ) (f : ℕ → ℕ) (i z n h : ℕ) (v : ℕ → ℕ) : ℕ :=
  accumulate (fun j ↦
    let b := byte z j
    let a := h -ₙ b
    (lookup f (i -ₙ (j +ₙ 1)) *ₙ v b) <<<ₙ (48 *ₙ (m *ₙ a))) (n -ₙ 1)

private theorem moment_eq (q : Quadrature) (f : ℕ → ℕ) (i : ℕ) {o : List ℕ}
    (ho : Bytes o) (v : ℕ → ℕ) :
    moment q.M f i (code o) o.length (span o) v =
      Packet.moment q f i o (fun j ↦ v (back o j)) := by
  rw [moment, accumulate_eq, Packet.moment, total_eq]
  refine sum_congr rfl ?_
  intro j hj
  have hj' : j < o.length - 1 := mem_range.mp hj
  dsimp only
  rw [byte_eq ho (by omega : j < o.length)]
  change (f (i - (j + 1)) * v (back o j)) <<< (48 * (q.M * front o j)) =
    (f (i - (j + 1)) <<< (48 * (q.M * front o j))) * v (back o j)
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.mul_right_comm]

def digit (z j : ℕ) : ℕ := (z >>>ₙ (48 *ₙ j)) &ₙ 281474976710655

private theorem digit_eq (z j : ℕ) : digit z j = Packet.digit z j :=
  mask_eq (z >>> (48 * j)) 48

/-- The arithmetic of `Quadrature.unit` with the kernel's natural number primitives. -/
def unitPrice (a B c u v D : ℕ) : ℕ :=
  (a *ₙ c *ₙ (a *ₙ u *ₙ u *ₙ (B +ₙ c) +ₙ c *ₙ v *ₙ v *ₙ (a +ₙ B) +ₙ
    2 *ₙ u *ₙ v *ₙ (a +ₙ B) *ₙ (B +ₙ c))) /ₙ
    ((a +ₙ B +ₙ c) *ₙ (a +ₙ B) *ₙ (B +ₙ c) *ₙ D *ₙ D)

def window (p : Packet) (m i z n start size : ℕ) : ℕ :=
  let h := byte z (n -ₙ 1)
  let a := lookup p.lo (i -ₙ n)
  let c := lookup p.lo i <<<ₙ (48 *ₙ (m *ₙ h))
  let b := moment m p.hi i z n h (fun _ ↦ 1)
  bif Nat.ble n 2 then
    accumulate (fun j ↦
      let k := start +ₙ j
      unitPrice (digit a k) (digit b k) (digit c k) (h -ₙ byte z 0) (byte z 0) 1) size
  else
    let u := moment m p.lo i z n h (Nat.sub h)
    let v := moment m p.lo i z n h (fun x ↦ x)
    accumulate (fun j ↦
      let k := start +ₙ j
      unitPrice (digit a k) (digit b k) (digit c k) (digit u k) (digit v k) (digit b k)) size

private theorem window_eq (p : Packet) (q : Quadrature) (i start size : ℕ) {o : List ℕ}
    (ho : Bytes o) (hn : 0 < o.length) :
    window p q.M i (code o) o.length start size = p.window q i o start size := by
  unfold window Packet.window
  dsimp only
  erw [span_eq ho hn]
  split <;> rename_i h
  · rw [Nat.ble_eq_true_of_le h]
    simp only [Bool.cond_true, byte_eq ho hn, accumulate_eq, total_eq, digit_eq, moment_eq q _ _ ho]
    rfl
  · have hb : Nat.ble o.length 2 = false := by simp [← Bool.not_eq_true, h]
    rw [hb]
    simp only [Bool.cond_false, accumulate_eq, total_eq, digit_eq, moment_eq q _ _ ho]
    rfl

/-! ## Cumulative interval prices -/

/-- The link is one-based. A zero link asks for the entire price at this record. -/
def prefixOK (s : Table) (k w : ℕ) : Bool :=
  let j := link w
  let v := cell s (j -ₙ 1)
  Nat.beq j 0 || (Nat.ble j k && Nat.ble 1 (len v) &&
    Nat.ble (len v +ₙ 1) (len w) && Nat.beq (low (payload w) (len v)) (payload v))

def residual (s : Table) (w : ℕ) : ℕ :=
  value w -ₙ (bif Nat.beq (link w) 0 then 0 else value (cell s (link w -ₙ 1)))

/-- An observation window pays only the increment over the referenced prefix. -/
def paid (p : Packet) (q : Quadrature) (i : ℕ) (s : Table) (w : ℕ) : Bool :=
  Nat.ble (q.M *ₙ byte (payload w) (len w -ₙ 1)) (first w) &&
  Nat.ble (first w +ₙ count w) (2 *ₙ q.W +ₙ 1) &&
  Nat.ble (residual s w)
    (window p q.M i (payload w) (len w) (first w) (count w) /ₙ (125 *ₙ q.M))

def check (p : Packet) (r : Row) (i : ℕ) (s : Table) (start size : ℕ) : Bool :=
  testRange (fun k ↦ prefixOK s k (cell s k) && paid p r.q i s (cell s k)) start size

variable {p : Packet} {r : Row} {s : Table} {stage lo n m : ℕ}

/-- Only a matching offset list may use a cell's price. -/
structure Receipt (r : Row) (i : ℕ) (s : Table) (lo size : ℕ) : Prop where
  checked : ∀ k, lo ≤ k → k < lo + size →
    prefixOK s k (cell s k) = true ∧
    ∀ o, Bytes o → 0 < o.length → len (cell s k) = o.length → payload (cell s k) = code o →
      residual s (cell s k) ≤ r.q.delta i o

theorem receipt (hp : p.Passed r) (hi : stage < r.horizon)
    (h : check p r stage s lo n = true) : Receipt r stage s lo n := by
  constructor
  intro k hk hu
  obtain ⟨hl, hw⟩ := Bool.and_eq_true_iff.mp (testRange_sound h k hk hu)
  refine ⟨hl, ?_⟩
  intro o ho hn he hz
  have hs : o.length < 16 := he ▸ len_lt _
  simp only [paid, Bool.and_eq_true, Nat.ble_eq, he, hz] at hw
  have ha : r.q.M * span o ≤ first (cell s k) := by
    have := hw.1.1
    erw [span_eq ho hn] at this
    exact this
  have hb : first (cell s k) + count (cell s k) ≤ 2 * r.q.W + 1 := hw.1.2
  apply r.q.check_sound (r := ⟨stage, o, first (cell s k), count (cell s k), residual s (cell s k)⟩)
  simp only [Quadrature.check, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨ha, hb⟩, ?_⟩
  rw [← Packet.window_eq hp.tested hi (small ho hs) ha hb, ← window_eq p r.q _ _ _ ho hn]
  exact hw.2

theorem Receipt.join (a : Receipt r stage s lo n)
    (b : Receipt r stage s (lo + n) m) : Receipt r stage s lo (n + m) := by
  constructor
  intro k hk hu
  by_cases h : k < lo + n
  · exact a.checked k hk h
  · exact b.checked k (by omega) (by omega)

private theorem take_offsets (gap a n : ℕ) (c : List ℕ) :
    (offsetsAux gap a c).take n = offsetsAux gap a (c.take n) := by
  induction n generalizing c a with
  | zero => simp [offsetsAux]
  | succ n ih =>
    cases c with
    | nil => simp [offsetsAux]
    | cons x xs =>
      simp only [List.take_succ_cons, offsetsAux, ih]

private theorem take_twice {m n : ℕ} (h : m ≤ n) (c : List ℕ) :
    (c.take n).take m = c.take m := by
  induction m generalizing n c with
  | zero => simp
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases c with
      | nil => simp
      | cons x xs =>
        simp only [List.take_succ_cons, ih (by omega : m ≤ n)]

private theorem sum_mono (f : ℕ → ℕ) (h : m ≤ n) :
    ∑ j ∈ range m, f j ≤ ∑ j ∈ range n, f j :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ ↦ Nat.zero_le _)

/-- A cell is usable on an actual history when its geometry matches the first
`n` offsets. The induction on the cell number follows strictly decreasing links. -/
theorem Receipt.bound (hq : Receipt r stage s 0 s.size) {k : ℕ} (hk : k < s.size)
    {c : List ℕ} {x : ℕ} (hs : Moves.safe r.gap r.over c = true)
    (hx : x < r.over) (ha : Moves.Starts (r.gap + x) c)
    (hn : 0 < n) (hu : n ≤ c.length) (hb : r.gap + x + n * r.gap < 255)
    (hl : len (cell s k) = n)
    (he : payload (cell s k) = code (offsetsAux r.gap (r.gap + x) (c.take n))) :
    value (cell s k) ≤ ∑ j ∈ range n, r.prices.delta stage (x :: c.take (j + 1)) := by
  induction k using Nat.strong_induction_on generalizing n with
  | ind k ih =>
    obtain ⟨hd, ho, _⟩ := Moves.diagonal_eq hs ha hb hu
    obtain ⟨hp, hw⟩ := hq.checked k (Nat.zero_le _) (by omega)
    let w := cell s k
    let j := link w
    let prev := bif Nat.beq j 0 then 0 else value (cell s (j - 1))
    let f := fun t ↦ r.prices.delta stage (x :: c.take (t + 1))
    have current : value w - prev ≤ f (n - 1) := by
      have hv : valid r.over (x :: c.take n) := by
        rw [valid, List.all_eq_true]
        intro v hv
        rw [decide_eq_true_eq]
        rcases List.mem_cons.mp hv with rfl | hv
        · exact hx
        · exact Moves.finite_of_safe hs v (List.mem_of_mem_take hv)
      change _ ≤ if valid r.over (x :: c.take (n - 1 + 1)) then
        r.q.delta stage (offsetsOf r.gap (x :: c.take (n - 1 + 1))) else 0
      rw [show n - 1 + 1 = n by omega, ite_eq_left hv]
      exact hw _ hd (ho.symm ▸ hn) (hl.trans ho.symm) he
    have prior : prev ≤ ∑ t ∈ range (n - 1), f t := by
      change (Nat.beq j 0 || (Nat.ble j k && Nat.ble 1 (len (cell s (j - 1))) &&
        Nat.ble (len (cell s (j - 1)) + 1) (len w) &&
        Nat.beq (low (payload w) (len (cell s (j - 1)))) (payload (cell s (j - 1))))) = true at hp
      simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hp
      rcases hp with h0 | ⟨⟨⟨hj, hpos⟩, hlt⟩, hgeom⟩
      · simp [prev, h0]
      let q := len (cell s (j - 1))
      have hqn : q < n := by change _ + 1 ≤ len (cell s k) at hlt; omega
      have hm := Nat.mul_le_mul_right r.gap hqn.le
      unfold prev
      cases hzero : Nat.beq j 0
      · have : j ≠ 0 := by simpa [← Bool.not_eq_true] using hzero
        refine (ih (j - 1) (by omega) (n := q) (by omega) hpos (by omega) (by omega) rfl ?_).trans
          (sum_mono f (by omega : q ≤ n - 1))
        rw [← hgeom]
        change low (payload (cell s k)) q = _
        rw [he, low_code hd, take_offsets, take_twice hqn.le]
      · exact Nat.zero_le _
    change value w ≤ ∑ t ∈ range n, f t
    rw [show n = n - 1 + 1 by omega, sum_range_succ]
    omega


/-! ## Checking a set of moves -/

/-- Sum of corresponding history and offset bytes, independent of the history. -/
def diagonal (gap x n : ℕ) : ℕ :=
  let ones := ((1 <<<ₙ (8 *ₙ n)) -ₙ 1) /ₙ 255
  (x +ₙ 2) *ₙ ones +ₙ gap *ₙ (((n <<<ₙ (8 *ₙ n)) -ₙ ones) /ₙ 255)

private def ones (n : ℕ) := ((1 <<< (8 * n)) - 1) / 255

private def weights (n : ℕ) := ((n <<< (8 * n)) - ones n) / 255

private theorem step_digits :
    allBelow (fun n ↦ decide (ones (n + 1) = 1 + 256 * ones n ∧
      weights (n + 1) = 1 + 256 * (ones n + weights n))) 32 = true := by
  decide +kernel

private theorem diagonal_eq (gap x n : ℕ) (hn : n ≤ 32) :
    diagonal gap x n = Moves.diagonal gap (gap + x) n := by
  change (x + 2) * ones n + gap * weights n = _
  induction n generalizing x with
  | zero => simp [ones, weights, Moves.diagonal]
  | succ n ih =>
    have hh := of_decide_eq_true (allBelow_iff.mp step_digits n (by omega))
    rw [Moves.diagonal, Nat.add_assoc gap x gap, ← ih (x + gap) (by omega), hh.1, hh.2,
      Nat.mul_add (x + 2), Nat.mul_add gap, Nat.mul_one, Nat.mul_one,
      Nat.mul_left_comm (x + 2) 256, Nat.mul_left_comm gap 256, Nat.mul_add gap,
      show x + gap + 2 = x + 2 + gap by omega, Nat.add_mul (x + 2)]
    omega

/-- Prices, interval claims and continuation values for a single stage. -/
structure Ledger where
  row : Row
  controls : ℕ
  charges : Table
  later : Table

def control (ctrl x : ℕ) := value (ctrl >>>ₙ (40 *ₙ x))

def demand (w x : ℕ) := bif (active w).testBit x then value w else ceiling w

/-- A nonzero selector cites an initial segment of the new history. Overflow
cannot be used as part of a finite history. -/
def futureOK (b : Ledger) (w x j : ℕ) : Bool :=
  let v := entry b.later (j -ₙ 1)
  Nat.beq j 0 || (Nat.ble j b.later.size && Nat.ble (len v) (len w +ₙ 1) &&
    (Nat.ble (x +ₙ 1) b.row.over || Nat.beq (len v) 0) &&
    Nat.beq (low (x +ₙ 1 +ₙ 256 *ₙ payload w) (len v)) (payload v))

def termOK (b : Ledger) (w x k : ℕ) : Bool :=
  let u := cell b.charges (k -ₙ 1)
  let n := len u
  Nat.beq k 0 || (Nat.ble k b.charges.size && Nat.ble 1 n && Nat.ble n (len w) &&
    Nat.ble (n +ₙ 1) b.row.p && Nat.ble (x +ₙ 1) b.row.over &&
    Nat.beq (low (payload w) n +ₙ payload u) (diagonal b.row.gap x n))

def future (b : Ledger) (j : ℕ) : ℕ :=
  bif Nat.beq j 0 then 0 else value (entry b.later (j -ₙ 1))

def term (b : Ledger) (k : ℕ) : ℕ :=
  bif Nat.beq k 0 then 0 else value (cell b.charges (k -ₙ 1))

/-- A move is covered either by its prices or by failure of the ordering condition. -/
def edge (b : Ledger) (w x j k : ℕ) : Bool :=
  (Nat.ble (demand w x) (control b.controls x +ₙ future b j +ₙ term b k) &&
    futureOK b w x j && termOK b w x k) ||
  (Nat.ble (x +ₙ 1) b.row.over && Nat.ble (b.row.gap +ₙ x +ₙ 2) (payload w &ₙ 255))

/-- Each 40-bit witness names an 8-bit move and two one-based 16-bit selectors. -/
def coverage (b : Ledger) (w bits n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ ↦ ℕ) 0 (fun i a ↦
    let t := bits >>>ₙ (40 *ₙ i)
    let x := t &ₙ 255
    let ok := edge b w x ((t >>>ₙ 8) &ₙ 65535) ((t >>>ₙ 24) &ₙ 65535)
    Nat.lor (bif ok then 1 <<<ₙ x else 0) a) n

def parentOK (l : Table) (i w j : ℕ) : Bool :=
  let v := entry l (j -ₙ 1)
  Nat.beq j 0 || (Nat.ble j i && Nat.ble (ceiling w) (ceiling v) &&
    Nat.ble (len v) (len w) && Nat.beq (low (payload w) (len v)) (payload v))

def required (l : Table) (over j : ℕ) : ℕ :=
  bif Nat.beq j 0 then (1 <<<ₙ (over +ₙ 1)) -ₙ 1 else active (entry l (j -ₙ 1))

def row (l : Table) (b : Ledger) (i parent bits n : ℕ) : Bool :=
  let w := entry l i
  Nat.ble (value w) (ceiling w) && parentOK l i w parent &&
    Nat.beq (coverage b w bits n) (required l b.row.over parent)

/-- Each 40-bit header contains a parent, a bit offset in the move stream
and the number of moves. No disjointness of the streams is required. -/
def checkBatch (l : Table) (b : Ledger) (start size heads moves : ℕ) : Bool :=
  testRange (fun i ↦
    let h := heads >>>ₙ (40 *ₙ (i -ₙ start))
    row l b i (h &ₙ 65535) (moves >>>ₙ ((h >>>ₙ 16) &ₙ 65535)) ((h >>>ₙ 32) &ₙ 255))
    start size

variable {l : Table} {b : Ledger}

/-- A checked row needs witnesses only for the moves specified by its parent. -/
def RangeOK (l : Table) (b : Ledger) (lo size : ℕ) : Prop :=
  ∀ i, lo ≤ i → i < lo + size → ∃ parent bits n, row l b i parent bits n = true

theorem batch_ok (heads moves : ℕ) (h : checkBatch l b lo n heads moves = true) :
    RangeOK l b lo n := by
  intro i hi hu
  exact ⟨_, _, _, testRange_sound h i hi hu⟩

theorem RangeOK.append (a : RangeOK l b lo n) (c : RangeOK l b (lo + n) m) :
    RangeOK l b lo (n + m) := by
  intro i hi hu
  by_cases h : i < lo + n
  · exact a i hi h
  · exact c i (by omega) (by omega)

/-! ## Soundness for compatible histories -/

def Matches (w : ℕ) (c : List ℕ) : Prop := len w = c.length ∧ payload w = code c

def Table.Proved (l : Table) (r : Row) (i : ℕ) : Prop :=
  ∀ j < l.size, ∀ c, Matches (entry l j) c → Moves.safe r.gap r.over c = true →
    ∀ t v, r.prices.chain.Run i (c ++ t) v → value (entry l j) ≤ v

def empty : Table := ⟨0, fun _ ↦ 0⟩

theorem empty_proved (r : Row) (i : ℕ) : empty.Proved r i := by
  intro j hj
  exact (Nat.not_lt_zero j hj).elim

private theorem take_safe {gap over : ℕ} {c : List ℕ} (h : Moves.safe gap over c = true)
    (n : ℕ) : Moves.safe gap over (c.take n) = true := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    cases c with
    | nil => rfl
    | cons x xs =>
      rw [List.take_succ_cons, Moves.safe.eq_def, Bool.and_eq_true, Bool.and_eq_true]
      rw [Moves.safe.eq_def, Bool.and_eq_true, Bool.and_eq_true] at h
      refine ⟨⟨h.1.1, ?_⟩, ih h.2⟩
      cases n with
      | zero => rfl
      | succ n => cases xs <;> exact h.1.2

private theorem bytes {gap over : ℕ} {c : List ℕ} (h : Moves.safe gap over c = true)
    (ho : over < 255) : Bytes c := fun x hx ↦ (Moves.finite_of_safe h x hx).trans ho

private theorem match_take {w : ℕ} {c : List ℕ} (hc : Bytes c)
    (hn : len w ≤ c.length) (hz : low (code c) (len w) = payload w) :
    Matches w (c.take (len w)) := by
  rw [low_code hc] at hz
  exact ⟨by rw [List.length_take, min_eq_left hn], hz.symm⟩

/-- Set union is exact even for a proposed witness stream with duplicates. -/
private theorem covered {w bits x : ℕ} (h : (coverage b w bits n).testBit x = true) :
    ∃ j k, edge b w x j k = true := by
  induction n with
  | zero => simp [coverage] at h
  | succ n ih =>
    let t := bits >>>ₙ (40 *ₙ n)
    let y := t &ₙ 255
    let j := (t >>>ₙ 8) &ₙ 65535
    let k := (t >>>ₙ 24) &ₙ 65535
    change ((bif edge b w y j k then 1 <<< y else 0) ||| coverage b w bits n).testBit x = true at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · cases ok : edge b w y j k with
      | false => simp [ok] at h
      | true =>
        simp only [ok, Bool.cond_true, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow,
          decide_eq_true_eq] at h
        exact ⟨j, k, h ▸ ok⟩
    · exact ih h


private theorem future_le {c t : List ℕ} {w x j v : ℕ}
    (ho : b.row.over < 255) (next : b.later.Proved b.row (stage + 1))
    (hm : Matches w c) (hs : Moves.safe b.row.gap b.row.over c = true)
    (hx : x ≤ b.row.over) (ha : x < b.row.over → Moves.Starts (b.row.gap + x) c)
    (hr : b.row.prices.chain.Run (stage + 1) (x :: (c ++ t)) v)
    (ok : futureOK b w x j = true) : future b j ≤ v := by
  by_cases h0 : j = 0
  · simp [future, h0]
  have hb : Nat.beq j 0 = false := by simp [← Bool.not_eq_true, h0]
  rw [future, hb, Bool.cond_false]
  simp only [futureOK, hb, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq,
    Nat.beq_eq, hm.1, hm.2] at ok
  let a := entry b.later (j - 1)
  let n := len a
  have hn : n ≤ (x :: c).length := ok.1.1.2
  have hc : Bytes (x :: c) := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx.trans_lt ho
    · exact bytes hs ho y hy
  have hs' : Moves.safe b.row.gap b.row.over ((x :: c).take n) = true := by
    rcases ok.1.2 with h | h
    · apply take_safe
      rw [Moves.safe.eq_def, Bool.and_eq_true, Bool.and_eq_true]
      refine ⟨⟨decide_eq_true h, ?_⟩, hs⟩
      specialize ha h
      cases c with
      | nil => rfl
      | cons => exact decide_eq_true ha
    · change n = 0 at h
      rw [h]
      rfl
  have hj : j ≤ b.later.size := ok.1.1.1
  apply next (j - 1) (by omega) _ (match_take hc hn ok.2) hs' (((x :: c).drop n) ++ t)
  rw [← List.append_assoc, List.take_append_drop]
  exact hr

private theorem term_le {c : List ℕ} {w x k : ℕ}
    (hp : b.row.p * b.row.gap + b.row.over < 255)
    (hq : Receipt b.row stage b.charges 0 b.charges.size)
    (hm : Matches w c) (hs : Moves.safe b.row.gap b.row.over c = true)
    (ha : x < b.row.over → Moves.Starts (b.row.gap + x) c)
    (ok : termOK b w x k = true) :
    term b k ≤ ∑ j ∈ range (min c.length (b.row.p - 1)),
      b.row.prices.delta stage (x :: c.take (j + 1)) := by
  by_cases h0 : k = 0
  · simp [term, h0]
  have hb : Nat.beq k 0 = false := by simp [← Bool.not_eq_true, h0]
  rw [term, hb, Bool.cond_false]
  simp only [termOK, hb, Bool.false_or, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq,
    hm.1, hm.2] at ok
  rcases ok with ⟨⟨⟨⟨⟨hk, hn⟩, hl⟩, hlen⟩, hx⟩, he⟩
  let u := cell b.charges (k - 1)
  let n := len u
  change 0 < n at hn
  change n ≤ c.length at hl
  change x < b.row.over at hx
  change n + 1 ≤ b.row.p at hlen
  have hm' := Nat.mul_le_mul_right b.row.gap hlen
  rw [Nat.succ_mul] at hm'
  have hg : b.row.gap + x + n * b.row.gap < 255 := by omega
  have hc := bytes hs (by omega : b.row.over < 255)
  obtain ⟨_, _, hd⟩ := Moves.diagonal_eq hs (ha hx) hg hl
  change low (code c) n + payload u = diagonal b.row.gap x n at he
  rw [diagonal_eq _ _ _ (by have := len_lt u; omega), low_code hc, ← hd] at he
  refine (hq.bound (k := k - 1) (by omega) hs hx (ha hx) hn hl hg rfl
    (Nat.add_left_cancel he)).trans ?_
  exact sum_mono _ (by omega)

private theorem edge_sound {c t : List ℕ} {w x j k v : ℕ}
    (ho : b.row.over < 255) (hp : b.row.p * b.row.gap + b.row.over < 255)
    (hc : controlBatch b.row stage b.controls = true)
    (hq : Receipt b.row stage b.charges 0 b.charges.size)
    (next : b.later.Proved b.row (stage + 1))
    (hm : Matches w c) (hs : Moves.safe b.row.gap b.row.over c = true)
    (hl : b.row.prices.legal stage (c ++ t) x)
    (hr : b.row.prices.chain.Run (stage + 1) (x :: (c ++ t)) v)
    (ok : edge b w x j k = true) :
    demand w x ≤ b.row.prices.price stage (c ++ t) x + v := by
  have hl' : b.row.prices.legal stage c x := b.row.prices.chain.forget stage c t x hl
  have hx : x ≤ b.row.over := hl'.1
  have ha : x < b.row.over → Moves.Starts (b.row.gap + x) c := by
    intro h
    cases c with
    | nil => trivial
    | cons y ys =>
      have hy : y < b.row.over := Moves.finite_of_safe hs y (by simp)
      have := hl'.2
      change y = b.row.over ∨ x = b.row.over ∨ y ≤ b.row.gap + x at this
      rw [Moves.Starts]
      omega
  simp only [edge, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at ok
  rcases ok with ⟨⟨he, hf⟩, ht⟩ | ⟨h, hg⟩
  · have hu : control b.controls x ≤ b.row.control stage x := by
      change Nat.land (b.controls >>> (40 * x)) (2 ^ 40 - 1) ≤ _
      rw [mask_eq]
      exact of_decide_eq_true (allBelow_iff.mp hc x (Nat.lt_succ_of_le hx))
    refine he.trans ?_
    change control b.controls x + future b j + term b k ≤ _
    rw [Nat.add_right_comm]
    refine Nat.add_le_add ?_ (future_le ho next hm hs hx ha hr hf)
    exact (Nat.add_le_add hu (term_le hp hq hm hs ha ht)).trans
      (b.row.prices.price_mono stage c t x)
  · specialize ha h
    change b.row.gap + x + 2 ≤ Nat.land (payload w) (2 ^ 8 - 1) at hg
    rw [hm.2, mask_eq, show 2 ^ 8 = 256 by decide] at hg
    cases c with
    | nil => simp [Moves.code] at hg
    | cons y ys =>
      have hy : y < b.row.over := Moves.finite_of_safe hs y (by simp)
      rw [Moves.code, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : y + 1 < 256)] at hg
      rw [Moves.Starts] at ha
      omega


private theorem secured
    (ho : b.row.over < 255) (hp : b.row.p * b.row.gap + b.row.over < 255)
    (hc : controlBatch b.row stage b.controls = true)
    (hq : Receipt b.row stage b.charges 0 b.charges.size)
    (next : b.later.Proved b.row (stage + 1)) (ok : RangeOK l b 0 l.size)
    {i : ℕ} (hi : i < l.size) {c t : List ℕ} {x v : ℕ}
    (hm : Matches (entry l i) c) (hs : Moves.safe b.row.gap b.row.over c = true)
    (hl : b.row.prices.legal stage (c ++ t) x)
    (hr : b.row.prices.chain.Run (stage + 1) (x :: (c ++ t)) v) :
    demand (entry l i) x ≤ b.row.prices.price stage (c ++ t) x + v := by
  induction i using Nat.strong_induction_on generalizing c t with
  | ind i ih =>
    obtain ⟨parent, bits, size, h⟩ := ok i (Nat.zero_le _) (by omega)
    simp only [row, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
    obtain ⟨⟨hf, hpar⟩, hmask⟩ := h
    by_cases hit : (required l b.row.over parent).testBit x = true
    · rw [← hmask] at hit
      obtain ⟨j, k, he⟩ := covered hit
      exact edge_sound ho hp hc hq next hm hs hl hr he
    have h0 : parent ≠ 0 := by
      intro he
      have hx : x < b.row.over + 1 := Nat.lt_succ_of_le hl.1
      apply hit
      rw [required, he, Nat.beq_refl, Bool.cond_true]
      change (1 <<< (b.row.over + 1) - 1).testBit x = true
      rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true hx]
    have hb : Nat.beq parent 0 = false := by simp [← Bool.not_eq_true, h0]
    rw [required, hb, Bool.cond_false] at hit
    simp only [parentOK, hb, Bool.false_or, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq,
      hm.1, hm.2] at hpar
    rcases hpar with ⟨⟨⟨hj, hu⟩, hn⟩, hz⟩
    let j := parent - 1
    let n := len (entry l j)
    change (active (entry l j)).testBit x ≠ true at hit
    have hmatch := match_take (bytes hs ho) hn hz
    have he : c.take n ++ (c.drop n ++ t) = c ++ t := by
      rw [← List.append_assoc, List.take_append_drop]
    have prior := ih j (by omega) (by omega) (c := c.take n) (t := c.drop n ++ t)
      hmatch (take_safe hs n)
      (by rw [he]; exact hl) (by rw [he]; exact hr)
    rw [he, demand, Bool.eq_false_iff.mpr hit, Bool.cond_false] at prior
    refine le_trans (le_trans ?_ hu) prior
    unfold demand
    cases (active (entry l i)).testBit x
    · exact le_rfl
    · exact hf

/-- All checked rows at one stage extend the path bound by one decision. -/
theorem lift_stage {here later : Table} {controls : ℕ}
    (hs : stage < r.horizon) (hp : r.over < 255 ∧ r.p * r.gap + r.over < 255)
    (hc : controlBatch r stage controls = true) (hq : Receipt r stage s 0 s.size)
    (ok : RangeOK here ⟨r, controls, s, later⟩ 0 here.size)
    (next : later.Proved r (stage + 1)) : here.Proved r stage := by
  intro i hi c hm hsafe t v run
  obtain ⟨x, u, rfl, hl, hr⟩ := Layer.run_step hs run
  refine le_trans ?_ (secured hp.1 hp.2 hc hq next ok hi hm hsafe hl hr)
  obtain ⟨_, _, _, hw⟩ := ok i (Nat.zero_le _) (by omega)
  simp only [row, Bool.and_eq_true, Nat.ble_eq] at hw
  unfold demand
  cases (active (entry here i)).testBit x
  · exact hw.1.1
  · exact le_rfl

/-- The empty history matches the first record at stage zero. -/
theorem root_lower {limit v : ℕ} (h : l.Proved r 0) (hn : 0 < l.size)
    (he : len (entry l 0) = 0 ∧ payload (entry l 0) = 0)
    (hv : limit ≤ value (entry l 0)) (run : r.prices.chain.Run 0 [] v) : limit ≤ v :=
  hv.trans (h 0 hn [] he rfl [] v run)

end Frontier.Benchmark.Generic.Check.Tally
