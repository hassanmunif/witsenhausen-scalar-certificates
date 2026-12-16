/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.BenchmarkCheckMoves
public import Frontier.Results.BenchmarkCheckPacket

/-!
# A shared sum of interval charges for each geometry

Each record may cite a shorter prefix. Its lower bound can use the sum
already justified for that prefix plus one new charge. Checking one such
sum per move avoids rereading all its suffix charges.
-/

@[expose] public section

namespace Frontier.Benchmark.Generic.Check.Tally

open Finset
open Frontier.Benchmark.Check (allBelow allBelow_iff allFrom allFrom_iff readBytes)
open Moves (low nbytes)

/-- Parent selectors, packed as 24-bit entries in 128-entry pages. -/
def parent (links : ℕ → ℕ) (i : ℕ) : ℕ :=
  (links (i >>> 7) >>> (24 * (i % 128))) % 16777216

/-- Read the first word of the selected charge. -/
def cell (s : Series) (i : ℕ) : ℕ :=
  s.page (i >>> 7) >>> ((64 + 8 * s.depth) * (i % 128))

/-- Read the packed offsets of one charge. -/
def offsets (s : Series) (i : ℕ) : ℕ :=
  low (cell s i >>> 64) s.depth

/-- A positive link must lead to an earlier charge with strictly shorter geometry. -/
def predecessor (s : Series) (i link : ℕ) : Bool :=
  if link = 0 then true
  else
    let c := offsets s i
    let prev := offsets s (link - 1)
    let n := nbytes prev
    decide (link ≤ i ∧ 0 < n ∧ n ≤ s.depth ∧ prev < c ∧ low c n = prev)

/-- The selected prefix already pays part of the requested sum. -/
def adjusted (s : Series) (stage i link : ℕ) : ChargeRow :=
  let r := s.chargeAt stage i
  let prev := if link = 0 then 0 else (s.chargeAt stage (link - 1)).lower
  { r with lower := r.lower - prev }

/-- Check the new charge and any link reported for each geometry. -/
def check (p : Packet) (r : Row) (stage : ℕ) (s : Series) (links : ℕ → ℕ)
    (lo len : ℕ) : Bool :=
  allFrom (fun i ↦
    let link := parent links i
    predecessor s i link &&
      p.check r (adjusted s stage i link)) lo len

/-- A fixed-width move names a continuation and one cumulative charge. -/
def stride (b : Book) : ℕ := b.nextBits + 5 + b.termBits

/-- The leading bytes describe nonzero finite symbols in weak level order. -/
def safe (gap over z : ℕ) : ℕ → Bool
  | 0 => z == 0
  | n + 1 =>
    let v := z % 256
    decide (0 < v ∧ v ≤ over ∧ (z >>> 8) % 256 ≤ v + gap) &&
      safe gap over (z >>> 8) n

/-- Packed past and floor. -/
def recordAt (l : Layer) (i : ℕ) : ℕ :=
  (l.page (i >>> 7)).data >>> ((40 + 8 * l.depth) * (i % 128))

/-- A packed history prefix. -/
def hasPrefix (data depth z len : ℕ) : Bool :=
  let payload := low (data >>> 40) depth
  let n := nbytes payload
  decide (n ≤ depth ∧ n ≤ len ∧ low z n = payload)

/-- A usable successor must have an initial segment of the new past. -/
def future (l : Layer) (z len selector : ℕ) : ℕ :=
  if selector = 0 then 0
  else
    let j := selector - 1
    let data := recordAt l j
    if j < l.size && hasPrefix data l.depth z len then data % 1099511627776 else 0

/-- Add the same linear function of the position to every packed byte. -/
def diagonal (gap x n : ℕ) : ℕ :=
  let ones := ((1 <<< (8 * n)) - 1) / 255
  (x + 2) * ones + gap * (((n <<< (8 * n)) - ones) / 255)

/-- The selected term stores a sum over an approved chain of shorter terms. -/
def term (b : Book) (z x bits n : ℕ) : ℕ :=
  let slot := bits % (1 <<< b.termBits)
  let k := slot - 1
  let s := b.charges
  if slot ≠ 0 ∧ k < b.count ∧ n ≤ s.depth ∧
      low z n + offsets s k = diagonal b.gap x n then
    cell s k % 1099511627776
  else 0

/-- Lower estimate from the initial segment of the witness stream. -/
def estimate (b : Book) (z len x w : ℕ) : ℕ :=
  let n := (w >>> b.nextBits) % 32
  if n ≤ min len (b.p - 1) ∧ (n = 0 ∨ x < b.over) then
    let localSum :=
      if n = 0 then 0
      else term b z x (w >>> (b.nextBits + 5)) n
    b.control x + localSum +
      future b.later (x + 1 + 256 * z) (len + 1) (w % (1 <<< b.nextBits))
  else 0

/-- Compare one legal move with the required value. -/
def edge (b : Book) (z len x target w : ℕ) : Bool :=
  let legal := x ≤ b.over && (x == b.over || z % 256 ≤ b.gap + x + 1)
  if legal then decide (target ≤ estimate b z len x w) else true

/-- Recheck the exceptions passed from a shorter history. -/
def row (l : Layer) (b : Book) (i selector bits : ℕ) : Bool :=
  let z := low (recordAt l i >>> 40) l.depth
  let len := nbytes z
  let verify := fun x w => edge b z len x (l.demand i x) w
  decide (b.over < 255 ∧ b.p * b.gap + b.over < 255 ∧ len ≤ l.depth) &&
    safe b.gap b.over z len && decide (l.floor i ≤ l.ceiling i) &&
    if selector = 0 then
      allBelow (fun x => verify x (bits >>> (stride b * x))) (b.over + 1)
    else
      let j := selector - 1
      decide (j < i ∧ l.ceiling i ≤ l.ceiling j) &&
      hasPrefix (recordAt l j) l.depth z len &&
      along (fun _ ↦ stride b) verify (l.active j) bits

/-- Validate the packed records for one batch. -/
def checkBatch (l : Layer) (b : Book) (t : Layer.Batch) : Bool :=
  allFrom (fun i ↦
    let a := (t.heads >>> (40 * (i - t.start))) % 1099511627776
    row l b i (a % 1048576) (t.moves >>> (a >>> 20))) t.start t.size

/-! ## Reading the packed histories -/

private theorem code_head {x : ℕ} (hx : x < 255) (c : List ℕ) :
    Moves.code (x :: c) % 256 = x + 1 := by
  rw [Moves.code, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : x + 1 < 256)]

private theorem unpack {gap over z n : ℕ} (ho : over < 255)
    (h : safe gap over z n = true) :
    ∃ c, Moves.Bytes c ∧ Moves.safe gap over c = true ∧ c.length = n ∧ Moves.code c = z := by
  induction n generalizing z with
  | zero =>
    rw [safe, beq_iff_eq] at h
    exact ⟨[], by simp [Moves.Bytes], rfl, rfl, h.symm⟩
  | succ n ih =>
    rw [safe, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨c, hc, hv, hl, hz⟩ := ih h.2
    let x := z % 256 - 1
    have hx : x < over := by dsimp [x]; omega
    refine ⟨x :: c, ?_, ?_, by simp [hl], ?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx.trans ho
      · exact hc y hy
    · rw [Moves.safe.eq_def, Bool.and_eq_true, Bool.and_eq_true]
      refine ⟨⟨decide_eq_true hx, ?_⟩, hv⟩
      cases c with
      | nil => rfl
      | cons y ys =>
        have he : (z >>> 8) % 256 = y + 1 := by
          rw [← hz, code_head (hc y (by simp))]
        apply decide_eq_true
        dsimp [x]
        omega
    · rw [Moves.code, hz, Nat.shiftRight_eq_div_pow, show 2 ^ 8 = 256 by decide]
      have hm := Nat.mod_add_div z 256
      dsimp [x]
      omega

private theorem past_read (l : Layer) (j : ℕ) :
    l.past j = readBytes l.depth (recordAt l j >>> 40) := by
  simp only [Layer.past, recordAt, Nat.shiftRight_eq_div_pow, pow_add, Nat.div_div_eq_div_mul]

private theorem read_safe {gap over : ℕ} {l : Layer} {i n : ℕ}
    (ho : over < 255) (hn : n ≤ l.depth)
    (h : safe gap over (low (recordAt l i >>> 40) l.depth) n = true) :
    Moves.safe gap over (l.past i) = true ∧ (l.past i).length = n ∧
      Moves.code (l.past i) = low (recordAt l i >>> 40) l.depth := by
  obtain ⟨c, hc, hv, hl, hz⟩ := unpack ho h
  rw [past_read, Moves.decode hc (hl.le.trans hn) hz.symm]
  exact ⟨hv, hl, hz⟩

private theorem prefix_sound {l : Layer} {j : ℕ} {c : List ℕ} (hc : Moves.Bytes c)
    (h : hasPrefix (recordAt l j) l.depth (Moves.code c) c.length = true) :
    c.take (l.past j).length = l.past j := by
  unfold hasPrefix at h
  dsimp only at h
  rw [decide_eq_true_eq] at h
  let m := nbytes (low (recordAt l j >>> 40) l.depth)
  have hl : (c.take m).length = m := by rw [List.length_take, min_eq_left h.2.1]
  have he : l.past j = c.take m := by
    rw [past_read]
    refine Moves.decode (fun y hy ↦ hc y (List.mem_of_mem_take hy)) (hl.le.trans h.1) ?_
    exact h.2.2.symm.trans (Moves.low_code c m hc)
  rw [he, hl]

private theorem future_le (l : Layer) (c : List ℕ) (selector : ℕ) (hc : Moves.Bytes c) :
    future l (Moves.code c) c.length selector ≤ l.future c selector := by
  unfold future Layer.future
  split
  · exact le_rfl
  · dsimp only
    split
    · rename_i hit
      rw [Bool.and_eq_true, decide_eq_true_eq] at hit
      rw [ite_eq_left ⟨hit.1, prefix_sound hc hit.2⟩]
      exact le_rfl
    · exact Nat.zero_le _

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

/-! ## Combining a charge with an earlier prefix -/

/-- Every record in the specified range pays for its own increment. -/
structure Receipt (r : Row) (stage : ℕ) (s : Series) (links : ℕ → ℕ) (lo len : ℕ) : Prop where
  /-- The prefix relation and the residual observation price are both verified. -/
  checked : ∀ i, lo ≤ i → i < lo + len →
    predecessor s i (parent links i) = true ∧
      r.q.check (adjusted s stage i (parent links i)) = true

variable {p : Packet} {r : Row} {s : Series} {stage lo len n m : ℕ} {links : ℕ → ℕ}

theorem receipt (hp : p.Passed r) (h : check p r stage s links lo len = true) :
    Receipt r stage s links lo len := by
  constructor
  intro i hi hu
  have t := allFrom_iff.mp h i hi hu
  rw [Bool.and_eq_true] at t
  exact ⟨t.1, Packet.check_sound hp t.2⟩

theorem Receipt.join (a : Receipt r stage s links lo n)
    (b : Receipt r stage s links (lo + n) m) : Receipt r stage s links lo (n + m) := by
  constructor
  intro i hi hu
  by_cases h : i < lo + n
  · exact a.checked i hi h
  · exact b.checked i (by omega) (by omega)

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

private theorem take_full (c : List ℕ) (h : c.length ≤ n) : c.take n = c := by
  induction c generalizing n with
  | nil => simp
  | cons x xs ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      rw [List.take_succ_cons, ih (by simpa using h)]

private theorem link_sound {k link : ℕ} {o : List ℕ} (hn : link ≠ 0)
    (h : predecessor s k link = true) (hc : Moves.Bytes o)
    (he : offsets s k = Moves.code o) :
    link - 1 < k ∧ ∃ q, 0 < q ∧ q < o.length ∧ q ≤ s.depth ∧
      offsets s (link - 1) = Moves.code (o.take q) := by
  unfold predecessor at h
  rw [ite_eq_right hn] at h
  dsimp only at h
  rw [decide_eq_true_eq, he, Moves.low_code _ _ hc] at h
  refine ⟨by omega, _, h.2.1, ?_, h.2.2.1, h.2.2.2.2.symm⟩
  by_contra! hle
  have hh := h.2.2.2.2
  rw [take_full o hle] at hh
  exact (ne_of_lt h.2.2.2.1) hh.symm

private theorem sum_mono (f : ℕ → ℕ) (h : m ≤ n) :
    ∑ j ∈ range m, f j ≤ ∑ j ∈ range n, f j :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ ↦ Nat.zero_le _)

/-- Every cumulative claim pays at most the sum of the corresponding initial intervals. -/
def ChargeOK (d : PriceData) (s : Series) (i k : ℕ) : Prop :=
  ∀ c x n, Moves.safe d.gap d.over c = true → x < d.over → Moves.Starts (d.gap + x) c →
    0 < n → n ≤ c.length → n ≤ s.depth → d.gap + x + n * d.gap < 255 →
    offsets s k = Moves.code (offsetsAux d.gap (d.gap + x) (c.take n)) →
    (s.chargeAt i k).lower ≤ ∑ j ∈ range n, d.delta i (x :: c.take (j + 1))

theorem Receipt.bound {N k : ℕ} (hq : Receipt r stage s links 0 N) (hk : k < N) :
    ChargeOK r.prices s stage k := by
  suffices ∀ m k, k < m → k < N → ChargeOK r.prices s stage k from
    this (k + 1) k (by omega) hk
  intro m
  induction m with
  | zero => intro k hk; omega
  | succ m ih =>
    intro k hkm hk c x n hs hx ha hn hlen hdepth hb he
    obtain ⟨hd, hl, _⟩ := Moves.diagonal_eq hs ha hb hlen
    let link := parent links k
    let prev := if link = 0 then 0 else (s.chargeAt stage (link - 1)).lower
    let f := fun j ↦ r.prices.delta stage (x :: c.take (j + 1))
    have t := hq.checked k (Nat.zero_le _) (by omega)
    have current : (s.chargeAt stage k).lower - prev ≤ f (n - 1) := by
      have hv : valid r.over (x :: c.take n) := by
        rw [valid, List.all_eq_true]
        intro v hv
        rw [decide_eq_true_eq]
        rcases List.mem_cons.mp hv with rfl | hv
        · exact hx
        · exact Moves.finite_of_safe hs v (List.mem_of_mem_take hv)
      have ho : (s.chargeAt stage k).offsets =
          offsetsOf r.gap (x :: c.take n) :=
        Moves.decode hd (hl.le.trans hdepth) he
      change _ ≤ if valid r.over (x :: c.take (n - 1 + 1)) then
        r.q.delta stage (offsetsOf r.gap (x :: c.take (n - 1 + 1))) else 0
      rw [show n - 1 + 1 = n by omega, ite_eq_left hv, ← ho]
      exact r.q.check_sound t.2
    have prior : prev ≤ ∑ j ∈ range (n - 1), f j := by
      by_cases h0 : link = 0
      · simp [prev, h0]
      obtain ⟨hi, q, hpos, hq', hdep, hp⟩ := link_sound h0 t.1 hd he
      rw [hl] at hq'
      rw [take_offsets, take_twice hq'.le] at hp
      have hm := Nat.mul_le_mul_right r.prices.gap hq'.le
      rw [show prev = (s.chargeAt stage (link - 1)).lower from ite_eq_right h0]
      exact (ih (link - 1) (by omega) (by omega) c x q hs hx ha hpos
        (hq'.le.trans hlen) hdep (by omega) hp).trans (sum_mono f (by omega))
    change (s.chargeAt stage k).lower ≤ ∑ j ∈ range n, f j
    rw [show n = n - 1 + 1 by omega, sum_range_succ]
    omega

variable {b : Book} {d : PriceData}

/-- The data needed to justify a cumulative move witness. -/
structure Sound (b : Book) (d : PriceData) : Prop where
  /-- Gap between the integer reference positions. -/
  gap : b.gap = d.gap
  /-- Overflow symbol. -/
  over : b.over = d.over
  /-- No intervals beyond the prescribed length are charged. -/
  length : b.p ≤ d.p
  /-- Control floors are valid for all symbols, including overflow. -/
  control : ∀ x ≤ d.over, b.control x ≤ d.control b.stage x
  /-- Each cumulative charge covers the same geometry as the move. -/
  charge : ∀ k < b.count, ChargeOK d b.charges b.stage k

theorem makeBook_sound {controls N nb tb : ℕ} {later : Layer}
    (hc : controlBatch r stage controls = true) (hq : Receipt r stage s links 0 N) :
    Sound (makeBook r stage controls N s nb tb later) r.prices := by
  refine ⟨rfl, rfl, le_rfl, ?_, ?_⟩
  · intro x hx
    exact of_decide_eq_true (allBelow_iff.mp hc x (Nat.lt_succ_of_le hx))
  · exact fun _ hk ↦ hq.bound hk

/-! ## Applying a cumulative charge to a move -/

private theorem term_le (h : Sound b d) {c : List ℕ} {x bits : ℕ}
    (hs : Moves.safe b.gap b.over c = true) (hc : Moves.Bytes c) (hx : x < b.over)
    (ha : Moves.Starts (b.gap + x) c) (hb : b.p * b.gap + b.over < 255)
    (hn : 0 < n) (hu : n ≤ min c.length (b.p - 1)) (hw : n ≤ 32) :
    term b (Moves.code c) x bits n ≤
      ∑ j ∈ range n, d.delta b.stage (x :: c.take (j + 1)) := by
  unfold term
  dsimp only
  split
  · rename_i hit
    have hmul := Nat.mul_le_mul_right b.gap (show n + 1 ≤ b.p by omega)
    rw [Nat.succ_mul] at hmul
    have hb' : b.gap + x + n * b.gap < 255 := by omega
    obtain ⟨_, _, he⟩ := Moves.diagonal_eq hs ha hb' (show n ≤ c.length by omega)
    have hh := hit.2.2.2
    rw [diagonal_eq _ _ _ hw, Moves.low_code _ _ hc, ← he] at hh
    apply h.charge _ hit.2.1 c x n
    · rwa [← h.gap, ← h.over]
    · rwa [← h.over]
    · rwa [← h.gap]
    · exact hn
    · omega
    · exact hit.2.2.1
    · rwa [← h.gap]
    · rw [← h.gap]
      exact Nat.add_left_cancel hh
  · exact Nat.zero_le _

private theorem estimate_le (h : Sound b d) (next : b.later.Proved d (b.stage + 1))
    {c t : List ℕ} {x w v : ℕ} (hs : Moves.safe b.gap b.over c = true)
    (hb : b.over < 255 ∧ b.p * b.gap + b.over < 255)
    (hx : x ≤ b.over) (ha : x < b.over → Moves.Starts (b.gap + x) c)
    (r : d.chain.Run (b.stage + 1) (x :: (c ++ t)) v) :
    estimate b (Moves.code c) c.length x w ≤ d.price b.stage (c ++ t) x + v := by
  have hc : Moves.Bytes c := fun z hz ↦ (Moves.finite_of_safe hs z hz).trans hb.1
  have hd : Moves.Bytes (x :: c) := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hx.trans_lt hb.1
    · exact hc z hz
  unfold estimate
  dsimp only
  split
  · rename_i hit
    apply Nat.add_le_add _ ((future_le b.later (x :: c) _ hd).trans
      (Layer.future_le next (history := x :: c) (t := t) r _))
    apply le_trans _ (d.price_mono b.stage c t x)
    apply Nat.add_le_add (h.control x (h.over ▸ hx))
    split
    · exact Nat.zero_le _
    · rename_i hn
      have hv := hit.2.resolve_left hn
      have hw := Nat.mod_lt (w >>> b.nextBits) (by decide : 0 < 32)
      refine le_trans (term_le h hs hc hv (ha hv) hb.2 (by omega) hit.1 hw.le) ?_
      apply sum_mono
      have := h.length
      omega
  · exact Nat.zero_le _

private theorem edge_sound (h : Sound b d) (next : b.later.Proved d (b.stage + 1))
    {c : List ℕ} {x target w : ℕ} (hs : Moves.safe b.gap b.over c = true)
    (hb : b.over < 255 ∧ b.p * b.gap + b.over < 255)
    (ok : edge b (Moves.code c) c.length x target w = true) :
    b.Covers d c x target := by
  intro t v hl r
  have hl' : d.legal b.stage c x := d.chain.forget b.stage c t x hl
  have hx : x ≤ b.over := by rw [h.over]; exact hl'.1
  have ha : x < b.over → Moves.Starts (b.gap + x) c := by
    intro hfin
    cases c with
    | nil => trivial
    | cons y ys =>
      have hy : y < b.over := Moves.finite_of_safe hs y (by simp)
      have ho : y = d.over ∨ x = d.over ∨ y ≤ d.gap + x := hl'.2
      rw [Moves.Starts]
      rw [← h.over, ← h.gap] at ho
      omega
  have legal : (decide (x ≤ b.over) &&
      (x == b.over || decide (Moves.code c % 256 ≤ b.gap + x + 1))) = true := by
    rw [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    refine ⟨hx, ?_⟩
    by_cases h0 : x = b.over
    · exact Or.inl h0
    right
    specialize ha (by omega)
    cases c with
    | nil => simp [Moves.code]
    | cons y ys =>
      have hy : y < b.over := Moves.finite_of_safe hs y (by simp)
      rw [code_head (hy.trans hb.1)]
      rw [Moves.Starts] at ha
      omega
  simp only [edge, ite_eq_left legal, decide_eq_true_eq] at ok
  exact ok.trans (estimate_le h next hs hb hx ha r)

/-! ## Completing the Bellman comparison -/

variable {l : Layer}

private theorem row_sound (h : Sound b d) (next : b.later.Proved d (b.stage + 1))
    {i selector bits : ℕ} (ok : row l b i selector bits = true)
    (ih : ∀ j < i, l.Secured b d j) : l.Secured b d i := by
  unfold row at ok
  dsimp only at ok
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
  rcases ok with ⟨⟨⟨hb, ha⟩, hf⟩, edges⟩
  have hr := of_decide_eq_true hf
  obtain ⟨hs, hl, hz⟩ := read_safe hb.1 hb.2.2 ha
  rw [← hl, ← hz] at edges
  refine ⟨hr, ?_⟩
  intro x hx
  split at edges
  · rw [allBelow_iff] at edges
    exact edge_sound h next hs ⟨hb.1, hb.2.1⟩ (edges x (by rw [h.over]; omega))
  · rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at edges
    let j := selector - 1
    by_cases active : x ∈ l.active j
    · obtain ⟨_, he⟩ := along_sound edges.2 active
      exact edge_sound h next hs ⟨hb.1, hb.2.1⟩ he
    · have hp : l.Secured b d j := ih j edges.1.1.1
      have prior := hp.2 x hx
      simp only [Layer.demand, active, ↓reduceIte] at prior
      have hu : l.demand i x ≤ l.ceiling j := by
        apply le_trans _ edges.1.1.2
        unfold Layer.demand
        split
        · exact hr
        · exact le_rfl
      have hc : Moves.Bytes (l.past i) := fun y hy ↦
        (Moves.finite_of_safe hs y hy).trans hb.1
      have he : l.past j ++ (l.past i).drop (l.past j).length = l.past i := by
        exact (congrArg (fun z => z ++ (l.past i).drop (l.past j).length)
          (prefix_sound hc edges.1.2).symm).trans (List.take_append_drop _ _)
      intro t v hl' r
      specialize prior ((l.past i).drop (l.past j).length ++ t) v
      rw [← List.append_assoc, he] at prior
      exact hu.trans (prior hl' r)

/-- Every index in this range has a witness for its Bellman comparison. -/
def RangeOK (l : Layer) (b : Book) (lo len : ℕ) : Prop :=
  ∀ i, lo ≤ i → i < lo + len → ∃ selector bits, row l b i selector bits = true

theorem batch_ok {t : Layer.Batch} (h : checkBatch l b t = true) :
    RangeOK l b t.start t.size := by
  rw [checkBatch, allFrom_iff] at h
  intro i hi hu
  exact ⟨_, _, h i hi hu⟩

theorem RangeOK.append (a : RangeOK l b lo n) (c : RangeOK l b (lo + n) m) :
    RangeOK l b lo (n + m) := by
  intro i hi hu
  by_cases h : i < lo + n
  · exact a i hi h
  · exact c i (by omega) (by omega)

private theorem secured (h : Sound b d) (next : b.later.Proved d (b.stage + 1))
    (ok : RangeOK l b 0 l.size) (i : ℕ) (hi : i < l.size) : l.Secured b d i := by
  suffices ∀ n j, j < n → j < l.size → l.Secured b d j from
    this (i + 1) i (by omega) hi
  intro n
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    intro j hj hsize
    obtain ⟨_, _, he⟩ := ok j (Nat.zero_le _) (by omega)
    exact row_sound h next he (fun k hk ↦ ih k (by omega) (by omega))

theorem proved_of_range (h : Sound b d) (hi : b.stage < d.horizon)
    (next : b.later.Proved d (b.stage + 1)) (ok : RangeOK l b 0 l.size) :
    l.Proved d b.stage := by
  intro j hj t v r
  have hrow := secured h next ok j hj
  obtain ⟨x, u, rfl, hl, hr⟩ := Layer.run_step hi r
  refine le_trans ?_ (hrow.2 x hl.1 t u hl hr)
  unfold Layer.demand
  split
  · exact le_rfl
  · exact hrow.1

/-- Every verified stage preserves the lower-bound property for the original prices. -/
theorem lift_stage {controls N nb tb : ℕ} {later here : Layer}
    (hs : stage < r.horizon)
    (hc : controlBatch r stage controls = true)
    (hq : Receipt r stage s links 0 N)
    (hb : RangeOK here (makeBook r stage controls N s nb tb later) 0 here.size)
    (hp : later.Proved r.prices (stage + 1)) : here.Proved r.prices stage :=
  proved_of_range (makeBook_sound hc hq) hs hp hb

end Frontier.Benchmark.Generic.Check.Tally
