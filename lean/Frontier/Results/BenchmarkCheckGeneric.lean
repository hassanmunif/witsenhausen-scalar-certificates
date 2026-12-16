/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.BenchmarkCheckPack
public import Frontier.Results.BenchmarkRow

/-!
# Checking Bellman witnesses with a variable number of interval charges

A witness may choose a different successor history on each move. Invalid indices
contribute zero, and valid indices must pass a check of the actual history or the
relative level offsets. The lower bound remains valid with any extra older symbols.
-/

@[expose] public section

namespace Frontier.Benchmark.Generic.Check

open Finset
open Frontier.Benchmark.Check (allBelow allBelow_iff allFrom allFrom_iff readBytes)

/-- A page of potential records, each with a floor, ceiling, and exceptions. -/
structure Page where
  /-- Packed records, each with a 40-bit floor followed by history bytes. -/
  data : ℕ
  /-- Per record, a 40-bit ceiling and 24-bit offset into this page's exceptions. -/
  limits : ℕ
  /-- Null-terminated byte lists of moves still to examine at longer histories. -/
  exceptions : ℕ

/-- Potential records for one stage, split into pages of at most 128 entries.
Each lookup function is total. The proof checks whatever data it returns. -/
structure Layer where
  /-- Number of potential records. -/
  size : ℕ
  /-- Number of bytes reserved for one history. -/
  depth : ℕ
  /-- Data for each page. -/
  page : ℕ → Page

namespace Layer

/-- Claimed lower bound at a record. -/
def floor (l : Layer) (i : ℕ) : ℕ :=
  ((l.page (i >>> 7)).data >>> ((40 + 8 * l.depth) * (i % 128))) % 1099511627776

/-- History at a record, with its newest symbol first. -/
def past (l : Layer) (i : ℕ) : List ℕ :=
  readBytes l.depth ((l.page (i >>> 7)).data >>> ((40 + 8 * l.depth) * (i % 128) + 40))

/-- A bound to be met on moves not in the exception list. -/
def ceiling (l : Layer) (i : ℕ) : ℕ :=
  ((l.page (i >>> 7)).limits >>> (64 * (i % 128))) % 1099511627776

/-- Moves inherited by a longer history. -/
def active (l : Layer) (i : ℕ) : List ℕ :=
  let p := l.page (i >>> 7)
  let a := (p.limits >>> (64 * (i % 128) + 40)) % 16777216
  readBytes 255 (p.exceptions >>> (8 * a))

/-- Every recorded floor lower-bounds the cost of all compatible continuations. -/
def Proved (l : Layer) (d : PriceData) (i : ℕ) : Prop :=
  ∀ j < l.size, ∀ t v, d.chain.Run i (l.past j ++ t) v → l.floor j ≤ v

/-- No information is required at the terminal stage. -/
def empty : Layer := ⟨0, 0, fun _ ↦ ⟨0, 0, 0⟩⟩

theorem empty_proved (d : PriceData) (i : ℕ) : empty.Proved d i := by
  intro j hj
  exact (Nat.not_lt_zero j hj).elim

/-- The selector is one-based, with zero asking for the trivial bound. -/
def future (l : Layer) (history : List ℕ) (selector : ℕ) : ℕ :=
  if selector = 0 then 0
  else
    let j := selector - 1
    if j < l.size ∧ history.take (l.past j).length = l.past j then l.floor j else 0

theorem future_le {l : Layer} {d : PriceData} {i : ℕ} (h : l.Proved d i)
    {history t : List ℕ} {v : ℕ} (r : d.chain.Run i (history ++ t) v) (selector : ℕ) :
    l.future history selector ≤ v := by
  unfold future
  split
  · exact Nat.zero_le _
  · dsimp only
    split
    · rename_i hsel
      let j := selector - 1
      have he : l.past j ++ history.drop (l.past j).length = history := by
        exact (congrArg (fun z => z ++ history.drop (l.past j).length) hsel.2.symm).trans
          (List.take_append_drop _ _)
      apply h j hsel.1 (history.drop (l.past j).length ++ t) v
      rwa [← List.append_assoc, he]
    · exact Nat.zero_le _

end Layer

/-- Paged lower bounds on interval charges at one stage. -/
structure Series where
  /-- Maximum number of offsets stored per charge. -/
  depth : ℕ
  /-- Each page contains up to 128 consecutive charges. -/
  page : ℕ → ℕ

/-- The first 40 bits give the bound. Two 12-bit fields specify the sample interval.
The remaining bytes encode relative offsets. -/
def Series.chargeAt (s : Series) (stage i : ℕ) : ChargeRow :=
  let z := s.page (i >>> 7) >>> ((64 + 8 * s.depth) * (i % 128))
  { stage
    offsets := readBytes s.depth (z >>> 64)
    first := (z >>> 40) % 4096
    count := (z >>> 52) % 4096
    lower := z % 1099511627776 }

/-- Information used by each Bellman comparison at a fixed stage. -/
structure Book where
  /-- Current stage. -/
  stage : ℕ
  /-- Spacing in integer units. -/
  gap : ℕ
  /-- Overflow symbol. -/
  over : ℕ
  /-- Maximum length of a charged interval. -/
  p : ℕ
  /-- Control floors packed at 40 bits per symbol. -/
  controls : ℕ
  /-- Number of checked interval records. -/
  count : ℕ
  /-- Interval records, read by `Series.chargeAt`. -/
  charges : Series
  /-- Bits used to identify a continuation at this stage. -/
  nextBits : ℕ
  /-- Bits used to identify a verified interval. -/
  termBits : ℕ
  /-- The already justified family of continuation bounds. -/
  later : Layer

namespace Book

/-- Read a proposed integer control price. -/
def control (b : Book) (x : ℕ) : ℕ :=
  (b.controls >>> (40 * x)) % 1099511627776

/-- The facts needed from the arithmetic checker. -/
structure Sound (b : Book) (d : PriceData) : Prop where
  /-- The spacing is correct. -/
  gap : b.gap = d.gap
  /-- The overflow symbol is correct. -/
  over : b.over = d.over
  /-- No extra intervals are charged. -/
  length : b.p ≤ d.p
  /-- Each control price is a lower bound. -/
  control : ∀ x ≤ d.over, b.control x ≤ d.control b.stage x
  /-- Each interval price is justified for every block with the given geometry. -/
  charge : ∀ j < b.count, ∀ block, valid b.over block →
    offsetsOf b.gap block = (b.charges.chargeAt b.stage j).offsets →
    (b.charges.chargeAt b.stage j).lower ≤ d.delta b.stage block

variable {b : Book} {d : PriceData}

/-- Read an interval selector, and check its interval length and relative positions. -/
def term (b : Book) (c : List ℕ) (x bits j : ℕ) : ℕ :=
  let slot := (bits >>> (b.termBits * j)) % (1 <<< b.termBits)
  if slot = 0 then 0
  else
    let row := b.charges.chargeAt b.stage (slot - 1)
    let block := x :: c.take (j + 1)
    if slot - 1 < b.count ∧ valid b.over block ∧ offsetsOf b.gap block = row.offsets then
      row.lower
    else 0

theorem term_le (h : b.Sound d) (c : List ℕ) (x bits j : ℕ) :
    b.term c x bits j ≤ d.delta b.stage (x :: c.take (j + 1)) := by
  unfold term
  dsimp only
  split
  · exact Nat.zero_le _
  · split
    · rename_i hr
      exact h.charge _ hr.1 _ hr.2.1 hr.2.2
    · exact Nat.zero_le _

/-- A partial sum is enough for any particular move. -/
def terms (b : Book) (c : List ℕ) (x bits : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => terms b c x bits n + b.term c x bits n

theorem terms_le (h : b.Sound d) (c : List ℕ) (x bits n : ℕ) :
    b.terms c x bits n ≤ ∑ j ∈ range n, d.delta b.stage (x :: c.take (j + 1)) := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [terms, sum_range_succ]
    exact Nat.add_le_add ih (term_le h c x bits n)

/-- Each move specifies a continuation followed by a five-bit term count.
The rest consists of exactly that many interval selectors. -/
def width (b : Book) (w : ℕ) : ℕ :=
  b.nextBits + 5 + b.termBits * ((w >>> b.nextBits) % 32)

/-- Lower estimate from the initial segment of the witness stream. -/
def estimate (b : Book) (c : List ℕ) (x witness : ℕ) : ℕ :=
  let n := (witness >>> b.nextBits) % 32
  if n ≤ min c.length (b.p - 1) then
    b.control x + b.terms c x (witness >>> (b.nextBits + 5)) n +
      b.later.future (x :: c) (witness % (1 <<< b.nextBits))
  else 0

theorem estimate_le (h : b.Sound d) (next : b.later.Proved d (b.stage + 1))
    {c t : List ℕ} {x v : ℕ} (hx : x ≤ d.over) (w : ℕ)
    (r : d.chain.Run (b.stage + 1) (x :: (c ++ t)) v) :
    b.estimate c x w ≤ d.price b.stage (c ++ t) x + v := by
  unfold estimate
  dsimp only
  split
  · rename_i hn
    apply Nat.add_le_add _ (Layer.future_le next (history := x :: c) (t := t) r _)
    apply le_trans _ (d.price_mono b.stage c t x)
    apply Nat.add_le_add (h.control x hx)
    refine le_trans (terms_le h c x _ _) ?_
    apply sum_le_sum_of_subset_of_nonneg
    · apply range_mono
      have := h.length
      omega
    · exact fun _ _ _ => Nat.zero_le _
  · exact Nat.zero_le _

/-- Compare one legal move with its requested bound. -/
def edge (b : Book) (c : List ℕ) (x target witness : ℕ) : Bool :=
  let legal := x ≤ b.over && match c with
    | [] => true
    | y :: _ => y == b.over || x == b.over || y ≤ b.gap + x
  if legal then decide (target ≤ b.estimate c x witness) else true

/-- A move is justified even when its history has older symbols. -/
def Covers (b : Book) (d : PriceData) (c : List ℕ) (x target : ℕ) : Prop :=
  ∀ t v, d.legal b.stage (c ++ t) x →
    d.chain.Run (b.stage + 1) (x :: (c ++ t)) v →
    target ≤ d.price b.stage (c ++ t) x + v

theorem edge_sound (h : b.Sound d) (next : b.later.Proved d (b.stage + 1))
    {c : List ℕ} {x target witness : ℕ} (test : b.edge c x target witness = true) :
    b.Covers d c x target := by
  intro t v hl r
  have hl' : d.legal b.stage c x := d.chain.forget b.stage c t x hl
  have ht : target ≤ b.estimate c x witness := by
    cases c with
    | nil => simpa [edge, h.over, hl'.1] using test
    | cons y ys =>
      have ho : y = d.over ∨ x = d.over ∨ y ≤ d.gap + x := hl'.2
      have hB : x ≤ b.over := by rw [h.over]; exact hl'.1
      have hy : (y == b.over || x == b.over || decide (y ≤ b.gap + x)) = true := by
        simp only [h.over, h.gap, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
        tauto
      simpa [edge, hB, hy] using test
  exact ht.trans (estimate_le h next hl'.1 _ r)

end Book

/-- Execute one witness for each explicitly retained symbol, in list order. -/
def along (stride : ℕ → ℕ) (f : ℕ → ℕ → Bool) : List ℕ → ℕ → Bool
  | [], _ => true
  | x :: xs, w => f x w && along stride f xs (w >>> stride w)

theorem along_sound {stride : ℕ → ℕ} {f : ℕ → ℕ → Bool} {xs : List ℕ} {w : ℕ}
    (h : along stride f xs w = true) {x : ℕ} (hx : x ∈ xs) :
    ∃ z, f x z = true := by
  induction xs generalizing w with
  | nil => simp at hx
  | cons y ys ih =>
    rw [along, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, h.1⟩
    · exact ih h.2 hx

namespace Layer

/-- At each record, only the exceptional moves may miss the stronger bound. -/
def demand (l : Layer) (i x : ℕ) : ℕ :=
  if x ∈ l.active i then l.floor i else l.ceiling i

/-- A nonzero selector names a shorter, already checked history in this stage. -/
def row (l : Layer) (b : Book) (i selector bits : ℕ) : Bool :=
  let check := fun x w => b.edge (l.past i) x (l.demand i x) w
  decide (l.floor i ≤ l.ceiling i) &&
    if selector = 0 then
      let size := b.nextBits + 5 + b.termBits * (b.p - 1)
      allBelow (fun x => check x (bits >>> (size * x))) (b.over + 1)
    else
      let j := selector - 1
      decide (j < i ∧ l.ceiling i ≤ l.ceiling j ∧
        (l.past i).take (l.past j).length = l.past j) &&
      along b.width check (l.active j) bits

/-- A row is justified for every extension of its recorded past. -/
def Secured (l : Layer) (b : Book) (d : PriceData) (i : ℕ) : Prop :=
  l.floor i ≤ l.ceiling i ∧
    ∀ x ≤ d.over, b.Covers d (l.past i) x (l.demand i x)

variable {l : Layer} {b : Book} {d : PriceData}

theorem row_sound (h : b.Sound d) (next : b.later.Proved d (b.stage + 1))
    {i selector bits : ℕ} (ok : l.row b i selector bits = true)
    (ih : ∀ j < i, l.Secured b d j) : l.Secured b d i := by
  unfold row at ok
  dsimp only at ok
  rw [Bool.and_eq_true, decide_eq_true_eq] at ok
  refine ⟨ok.1, ?_⟩
  intro x hx
  have branch := ok.2
  split at branch
  · rw [allBelow_iff] at branch
    exact Book.edge_sound h next (branch x (by rw [h.over]; omega))
  · rw [Bool.and_eq_true, decide_eq_true_eq] at branch
    let j := selector - 1
    by_cases active : x ∈ l.active j
    · obtain ⟨_, he⟩ := along_sound branch.2 active
      exact Book.edge_sound h next he
    · have hp : l.Secured b d j := ih j branch.1.1
      have parent := hp.2 x hx
      simp only [demand, active, ↓reduceIte] at parent
      have hceiling : l.demand i x ≤ l.ceiling j := by
        apply le_trans _ branch.1.2.1
        unfold demand
        split
        · exact ok.1
        · exact le_rfl
      have he : l.past j ++ (l.past i).drop (l.past j).length = l.past i := by
        exact (congrArg (fun z => z ++ (l.past i).drop (l.past j).length)
          branch.1.2.2.symm).trans (List.take_append_drop _ _)
      intro t v hl r
      specialize parent ((l.past i).drop (l.past j).length ++ t) v
      rw [← List.append_assoc, he] at parent
      exact hceiling.trans (parent hl r)

/-- A batch provides the selectors and the move witnesses for a run of records. -/
structure Batch where
  /-- Index of the first record in this batch. -/
  start : ℕ
  /-- Number of consecutive records. -/
  size : ℕ
  /-- One 40-bit word per record, with a 20-bit parent and 20-bit starting bit offset. -/
  heads : ℕ
  /-- A stream of move witnesses. Only full-alphabet rows use a fixed stride. -/
  moves : ℕ

/-- Check the indicated record of a batch. -/
def checkAt (l : Layer) (b : Book) (t : Batch) (i : ℕ) : Bool :=
  let a := (t.heads >>> (40 * (i - t.start))) % 1099511627776
  l.row b i (a % 1048576) (t.moves >>> (a >>> 20))

/-- All records in the stated segment must pass. -/
def checkBatch (l : Layer) (b : Book) (t : Batch) : Bool :=
  allFrom (l.checkAt b t) t.start t.size

/-- Every index in this range has a witness for its Bellman comparison. -/
def RangeOK (l : Layer) (b : Book) (lo len : ℕ) : Prop :=
  ∀ i, lo ≤ i → i < lo + len → ∃ selector bits, l.row b i selector bits = true

theorem batch_ok {t : Batch} (h : l.checkBatch b t = true) :
    l.RangeOK b t.start t.size := by
  rw [checkBatch, allFrom_iff] at h
  intro i hi hu
  specialize h i hi hu
  unfold checkAt at h
  dsimp only at h
  exact ⟨_, _, h⟩

theorem RangeOK.append {lo n m : ℕ} (a : l.RangeOK b lo n) (c : l.RangeOK b (lo + n) m) :
    l.RangeOK b lo (n + m) := by
  intro i hi hu
  by_cases h : i < lo + n
  · exact a i hi h
  · exact c i (by omega) (by omega)

theorem secured (h : b.Sound d) (next : b.later.Proved d (b.stage + 1))
    (ok : l.RangeOK b 0 l.size) (i : ℕ) (hi : i < l.size) : l.Secured b d i := by
  suffices ∀ n j, j < n → j < l.size → l.Secured b d j from
    this (i + 1) i (by omega) hi
  intro n
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    intro j hj hsize
    obtain ⟨_, _, he⟩ := ok j (Nat.zero_le _) (by omega)
    exact row_sound h next he (fun k hk => ih k (by omega) (by omega))

theorem run_step {i : ℕ} {c : List ℕ} {v : ℕ} (hi : i < d.horizon)
    (r : d.chain.Run i c v) :
    ∃ x u, v = d.price i c x + u ∧ d.legal i c x ∧ d.chain.Run (i + 1) (x :: c) u := by
  cases r with
  | done => exact (Nat.lt_irrefl d.horizon hi).elim
  | step _ hl r => exact ⟨_, _, rfl, hl, r⟩

/-- One step of the reverse verification. -/
theorem proved_of_range (h : b.Sound d) (hi : b.stage < d.horizon)
    (next : b.later.Proved d (b.stage + 1)) (ok : l.RangeOK b 0 l.size) :
    l.Proved d b.stage := by
  intro j hj t v r
  have s := secured h next ok j hj
  obtain ⟨x, u, rfl, hl, hr⟩ := run_step hi r
  refine le_trans ?_ (s.2 x hl.1 t u hl hr)
  unfold demand
  split
  · exact le_rfl
  · exact s.1

/-- The empty history at the first stage gives a uniform lower bound on all paths. -/
theorem root_lower {limit : ℕ} (h : l.Proved d 0)
    (hn : 0 < l.size) (he : l.past 0 = []) (hv : limit ≤ l.floor 0)
    {v : ℕ} (r : d.chain.Run 0 [] v) : limit ≤ v := by
  apply hv.trans
  apply h 0 hn [] v
  rwa [he]

end Layer

/-- Check the indicated segment of a stage's interval records. -/
def chargeBatch (r : Row) (stage : ℕ) (s : Series) (lo len : ℕ) : Bool :=
  allFrom (fun i ↦ r.q.check (s.chargeAt stage i)) lo len

/-- Keeping the indices in the proof type avoids reducing the charge arithmetic
when adjacent verified batches are joined. -/
structure Receipt (r : Row) (stage : ℕ) (s : Series) (lo len : ℕ) : Prop where
  /-- All listed charges in this range have been checked. -/
  checked : chargeBatch r stage s lo len = true

theorem Receipt.join {r : Row} {stage : ℕ} {s : Series} {lo n m : ℕ}
    (a : Receipt r stage s lo n) (b : Receipt r stage s (lo + n) m) :
    Receipt r stage s lo (n + m) := by
  constructor
  apply allFrom_iff.mpr
  intro i hi hu
  by_cases h : i < lo + n
  · exact allFrom_iff.mp a.checked i hi h
  · exact allFrom_iff.mp b.checked i (by omega) (by omega)

/-- The geometry and all prices come from one row. Witness widths are arbitrary. -/
def makeBook (r : Row) (stage controls n : ℕ) (s : Series) (nb tb : ℕ) (later : Layer) :
    Book :=
  ⟨stage, r.gap, r.over, r.p, controls, n, s, nb, tb, later⟩

/-- Verify a control bound for every symbol, including overflow. -/
def controlBatch (r : Row) (stage controls : ℕ) : Bool :=
  allBelow (fun x => decide ((controls >>> (40 * x)) % 1099511627776 ≤
    r.control stage x)) (r.over + 1)

theorem makeBook_sound {r : Row} {stage controls n nb tb : ℕ} {s : Series} {later : Layer}
    (hc : controlBatch r stage controls = true) (hq : Receipt r stage s 0 n) :
    (makeBook r stage controls n s nb tb later).Sound r.prices := by
  refine ⟨rfl, rfl, le_rfl, ?_, ?_⟩
  · intro x hx
    exact of_decide_eq_true (allBelow_iff.mp hc x (Nat.lt_succ_of_le hx))
  · intro i hi block hv ho
    change i < n at hi
    change valid r.over block at hv
    change (s.chargeAt stage i).lower ≤
      if valid r.over block then r.q.delta stage (offsetsOf r.gap block) else 0
    change offsetsOf r.gap block = (s.chargeAt stage i).offsets at ho
    simp only [hv, ↓reduceIte, ho]
    exact r.q.check_sound (r := s.chargeAt stage i)
      (allFrom_iff.mp hq.checked i (Nat.zero_le _) (by omega))

/-- A verified stage preserves the lower-bound property. -/
theorem lift_stage {r : Row} {stage controls n nb tb : ℕ} {s : Series} {later here : Layer}
    (hs : stage < r.horizon)
    (hc : controlBatch r stage controls = true)
    (hq : Receipt r stage s 0 n)
    (hb : here.RangeOK (makeBook r stage controls n s nb tb later) 0 here.size)
    (hp : later.Proved r.prices (stage + 1)) :
    here.Proved r.prices stage :=
  Layer.proved_of_range (makeBook_sound hc hq) hs hp hb

end Frontier.Benchmark.Generic.Check
