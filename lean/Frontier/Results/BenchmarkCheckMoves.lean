/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.BenchmarkCheckGeneric

/-!
# Comparing histories and interval positions by byte arithmetic

Number each symbol by its value plus one. Initial segments become remainders
modulo powers of 256. At each position, the symbol code plus the offset code
depends only on the latest symbol, the gap, and the position in the history.
-/

@[expose] public section

namespace Frontier.Benchmark.Generic.Check.Moves

open Frontier.Benchmark.Check (allBelow allBelow_iff allFrom allFrom_iff readBytes)

/-- Choose between closed lookup functions before passing the index to the selected side. -/
def fork {α : Type} (k : ℕ) (l r : ℕ → α) (i : ℕ) : α := if i < k then l i else r i

/-- Read the first n bytes. -/
def low (z n : ℕ) : ℕ := z % (1 <<< (8 * n))

/-- Newer symbols occupy the less significant bytes. -/
def code : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + 1 + 256 * code xs

/-- At nonempty histories require all symbols to be finite and in order. -/
def safe (gap over : ℕ) : List ℕ → Bool
  | [] => true
  | x :: xs =>
    decide (x < over) && (match xs with
      | [] => true
      | y :: _ => decide (y ≤ gap + x)) && safe gap over xs

/-- Sum of the symbol and offset codes of an interval, using its initial reference. -/
def diagonal (gap : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | a, n + 1 => a + 2 + 256 * diagonal gap (a + gap) n

/-- Guess the length of the continuation. Its value has no bearing on soundness. -/
def nbytes (z : ℕ) : ℕ :=
  if z = 0 then 0 else z.log2 / 8 + 1

/-- Look up a continuation by comparing the claimed initial segment as a single number. -/
def future (l : Layer) (c : List ℕ) (selector : ℕ) : ℕ :=
  if selector = 0 then 0
  else
    let j := selector - 1
    let z := (l.page (j >>> 7)).data >>> ((40 + 8 * l.depth) * (j % 128) + 40)
    let payload := low z l.depth
    let n := nbytes payload
    if j < l.size ∧ n ≤ l.depth ∧ n ≤ c.length ∧ low (code c) n = payload then
      l.floor j
    else 0

/-- Test the offsets by comparing two packed natural numbers. -/
def term (b : Book) (c : List ℕ) (x bits j : ℕ) : ℕ :=
  let slot := (bits >>> (b.termBits * j)) % (1 <<< b.termBits)
  if slot = 0 then 0
  else
    let s := b.charges
    let k := slot - 1
    let z := s.page (k >>> 7) >>> ((64 + 8 * s.depth) * (k % 128))
    if k < b.count ∧ j + 1 ≤ s.depth ∧
        low (code c) (j + 1) + low (z >>> 64) s.depth =
          diagonal b.gap (b.gap + x) (j + 1) then
      z % 1099511627776
    else 0

/-- Sum the indicated interval prices. -/
def terms (b : Book) (c : List ℕ) (x bits : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => terms b c x bits k + term b c x bits k

/-- A witness on an overflow move must not request interval prices. -/
def estimate (b : Book) (c : List ℕ) (x witness : ℕ) : ℕ :=
  let n := (witness >>> b.nextBits) % 32
  if n ≤ min c.length (b.p - 1) ∧ (n = 0 ∨ x < b.over) then
    b.control x + terms b c x (witness >>> (b.nextBits + 5)) n +
      future b.later (x :: c) (witness % (1 <<< b.nextBits))
  else 0

/-- One move check. -/
def edge (b : Book) (c : List ℕ) (x target w : ℕ) : Bool :=
  let legal := x ≤ b.over && match c with
    | [] => true
    | y :: _ => y == b.over || x == b.over || y ≤ b.gap + x
  if legal then decide (target ≤ estimate b c x w) else true

/-- A complete comparison at one record. -/
def row (l : Layer) (b : Book) (i selector bits : ℕ) : Bool :=
  let c := l.past i
  let check := fun x w => edge b c x (l.demand i x) w
  decide (b.over < 255 ∧ b.p * b.gap + b.over < 255) && safe b.gap b.over c &&
    decide (l.floor i ≤ l.ceiling i) &&
    if selector = 0 then
      let size := b.nextBits + 5 + b.termBits * (b.p - 1)
      allBelow (fun x => check x (bits >>> (size * x))) (b.over + 1)
    else
      let j := selector - 1
      decide (j < i ∧ l.ceiling i ≤ l.ceiling j ∧
        (l.past i).take (l.past j).length = l.past j) &&
      along b.width check (l.active j) bits

/-- Evaluate all records assigned to this batch. -/
def checkBatch (l : Layer) (b : Book) (t : Layer.Batch) : Bool :=
  allFrom (fun i ↦
    let a := (t.heads >>> (40 * (i - t.start))) % 1099511627776
    row l b i (a % 1048576) (t.moves >>> (a >>> 20))) t.start t.size

/-- Every list entry, increased by one for the end marker, fits in one byte. -/
def Bytes (c : List ℕ) : Prop := ∀ y ∈ c, y < 255

private theorem low_eq (z n : ℕ) : low z n = z % (256 ^ n) := by
  rw [low, Nat.shiftLeft_eq, one_mul, pow_mul]
  rfl

private theorem low_succ (z n : ℕ) :
    low z (n + 1) = z % 256 + 256 * low (z / 256) n := by
  rw [low_eq, low_eq, pow_succ', Nat.mod_mul]

theorem low_code (c : List ℕ) (n : ℕ) (h : Bytes c) :
    low (code c) n = code (c.take n) := by
  induction n generalizing c with
  | zero => simp [low_eq, code, Nat.mod_one]
  | succ n ih =>
    cases c with
    | nil => simp [low_eq, code]
    | cons x xs =>
      have hx : x + 1 < 256 := by
        have := h x (by simp)
        omega
      have ht : Bytes xs := fun y hy ↦ h y (by simp [hy])
      rw [low_succ, code, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx,
        Nat.add_mul_div_left _ _ (by decide : 0 < 256), Nat.div_eq_of_lt hx, zero_add, ih xs ht]
      rfl

theorem decode {c : List ℕ} {n z : ℕ} (h : Bytes c) (hn : c.length ≤ n)
    (he : low z n = code c) : readBytes n z = c := by
  induction n generalizing c z with
  | zero =>
    cases c with
    | nil => rfl
    | cons => simp at hn
  | succ n ih =>
    rw [low_succ] at he
    have hb := Nat.mod_lt z (by decide : 0 < 256)
    cases c with
    | nil =>
      rw [code] at he
      rw [readBytes, ite_eq_left (show z % 256 = 0 by omega)]
    | cons x xs =>
      rw [code] at he
      have hx := h x (by simp)
      have hh : z % 256 = x + 1 := by omega
      have ht : low (z / 256) n = code xs := by omega
      have hc : Bytes xs := fun y hy ↦ h y (by simp [hy])
      have hl : xs.length ≤ n := by simpa using hn
      rw [readBytes, hh, ite_eq_right (by omega : ¬ x + 1 = 0), Nat.add_sub_cancel,
        Nat.shiftRight_eq_div_pow]
      exact congrArg (x :: ·) (ih hc hl ht)

theorem future_le (l : Layer) (c : List ℕ) (s : ℕ) (h : Bytes c) :
    future l c s ≤ l.future c s := by
  unfold future Layer.future
  split
  · exact le_rfl
  · dsimp only
    split
    · rename_i hit
      let n := nbytes (low ((l.page ((s - 1) >>> 7)).data >>>
        ((40 + 8 * l.depth) * ((s - 1) % 128) + 40)) l.depth)
      have hn : n ≤ c.length := hit.2.2.1
      have hlen : (c.take n).length = n := by rw [List.length_take, min_eq_left hn]
      have hp : l.past (s - 1) = c.take n := by
        refine decode (fun y hy ↦ h y (List.mem_of_mem_take hy)) ?_ ?_
        · rw [hlen]
          exact hit.2.1
        · exact hit.2.2.2.symm.trans (low_code c n h)
      have he : c.take (l.past (s - 1)).length = l.past (s - 1) := by rw [hp, hlen]
      rw [ite_eq_left ⟨hit.1, he⟩]
    · exact Nat.zero_le _

/-- A bound on the newest symbol, when present. -/
def Starts (bound : ℕ) : List ℕ → Prop
  | [] => True
  | y :: _ => y ≤ bound

theorem finite_of_safe {gap over : ℕ} {c : List ℕ} (h : safe gap over c = true) :
    ∀ x ∈ c, x < over := by
  induction c with
  | nil => simp
  | cons y ys ih =>
    rw [safe.eq_def, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1.1
    · exact ih h.2 x hx

theorem diagonal_eq {gap over n a : ℕ} {c : List ℕ} (h : safe gap over c = true)
    (ha : Starts a c) (hb : a + n * gap < 255) (hn : n ≤ c.length) :
    Bytes (offsetsAux gap a (c.take n)) ∧ (offsetsAux gap a (c.take n)).length = n ∧
      code (c.take n) + code (offsetsAux gap a (c.take n)) = diagonal gap a n := by
  induction n generalizing a c with
  | zero => simp [Bytes, offsetsAux, code, diagonal]
  | succ n ih =>
    cases c with
    | nil => simp at hn
    | cons x xs =>
      rw [safe.eq_def, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [Starts] at ha
      rw [Nat.succ_mul] at hb
      have ht : Starts (a + gap) xs := by
        cases xs with
        | nil => trivial
        | cons y ys =>
          have hxy : y ≤ gap + x := of_decide_eq_true h.1.2
          rw [Starts]
          omega
      have hl : n ≤ xs.length := by simpa using hn
      obtain ⟨hd, hk, he⟩ := ih h.2 ht (by omega) hl
      change Bytes ((a - x) :: offsetsAux gap (a + gap) (xs.take n)) ∧ _
      refine ⟨?_, ?_, ?_⟩
      · intro t hmem
        rcases List.mem_cons.mp hmem with rfl | hmem
        · omega
        · exact hd t hmem
      · simp only [List.take_succ_cons, offsetsAux, List.length_cons, hk]
      · simp only [List.take_succ_cons, offsetsAux, code, diagonal]
        omega

theorem term_le {b : Book} {c : List ℕ} {x bits j : ℕ}
    (h : safe b.gap b.over c = true) (hc : Bytes c) (hx : x < b.over)
    (ha : Starts (b.gap + x) c) (hb : b.gap + x + (j + 1) * b.gap < 255)
    (hn : j + 1 ≤ c.length) :
    term b c x bits j ≤ b.term c x bits j := by
  unfold term Book.term
  dsimp only
  split
  · exact le_rfl
  · split
    · rename_i hit
      obtain ⟨hd, hk, he⟩ := diagonal_eq h ha hb hn
      have hv : valid b.over (x :: c.take (j + 1)) := by
        rw [valid, List.all_eq_true]
        intro v hv
        rw [decide_eq_true_eq]
        rcases List.mem_cons.mp hv with rfl | hv
        · exact hx
        · exact finite_of_safe h v (List.mem_of_mem_take hv)
      have hoff : offsetsOf b.gap (x :: c.take (j + 1)) =
          (b.charges.chargeAt b.stage
            ((bits >>> (b.termBits * j)) % (1 <<< b.termBits) - 1)).offsets := by
        refine (decode hd (hk.le.trans hit.2.1) ?_).symm
        have heq := hit.2.2
        rw [low_code c _ hc, ← he] at heq
        exact Nat.add_left_cancel heq
      rw [ite_eq_left ⟨hit.1, hv, hoff⟩]
      exact le_rfl
    · exact Nat.zero_le _

theorem terms_le {b : Book} {c : List ℕ} {x bits n : ℕ}
    (h : safe b.gap b.over c = true) (hc : Bytes c) (hx : x < b.over)
    (ha : Starts (b.gap + x) c) (hb : b.p * b.gap + b.over < 255)
    (hn : n ≤ min c.length (b.p - 1)) :
    terms b c x bits n ≤ b.terms c x bits n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [terms, Book.terms]
    apply Nat.add_le_add (ih (by omega))
    refine term_le h hc hx ha ?_ (by omega)
    have hmul := Nat.mul_le_mul_right b.gap (show n + 1 + 1 ≤ b.p by omega)
    rw [Nat.succ_mul] at hmul
    omega

theorem estimate_le {b : Book} {c : List ℕ} {x bits : ℕ}
    (h : safe b.gap b.over c = true) (hb : b.over < 255 ∧ b.p * b.gap + b.over < 255)
    (hx : x ≤ b.over) (ha : x < b.over → Starts (b.gap + x) c) :
    estimate b c x bits ≤ b.estimate c x bits := by
  have hc : Bytes c := fun z hz ↦ (finite_of_safe h z hz).trans hb.1
  have hd : Bytes (x :: c) := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hx.trans_lt hb.1
    · exact hc z hz
  unfold estimate Book.estimate
  dsimp only
  split
  · rename_i hit
    rw [ite_eq_left hit.1]
    apply Nat.add_le_add _ (future_le _ _ _ hd)
    apply Nat.add_le_add le_rfl
    rcases hit.2 with he | hfin
    · rw [he, terms, Book.terms]
    · exact terms_le h hc hfin (ha hfin) hb.2 hit.1
  · exact Nat.zero_le _

theorem edge_sound {b : Book} {c : List ℕ} {x target bits : ℕ}
    (h : safe b.gap b.over c = true) (hb : b.over < 255 ∧ b.p * b.gap + b.over < 255)
    (ok : edge b c x target bits = true) :
    b.edge c x target bits = true := by
  cases c with
  | nil =>
    by_cases hx : x ≤ b.over
    · have hle : target ≤ estimate b [] x bits := by simpa [edge, hx] using ok
      simpa [Book.edge, hx] using hle.trans (estimate_le h hb hx (fun _ ↦ trivial))
    · simp [Book.edge, hx]
  | cons y ys =>
    by_cases hl : (decide (x ≤ b.over) &&
      (y == b.over || x == b.over || decide (y ≤ b.gap + x))) = true
    · have hle : target ≤ estimate b (y :: ys) x bits := by
        simpa only [edge, ite_eq_left hl, decide_eq_true_eq] using ok
      simp only [Book.edge, ite_eq_left hl, decide_eq_true_eq]
      rw [Bool.and_eq_true, decide_eq_true_eq] at hl
      refine hle.trans (estimate_le h hb hl.1 ?_)
      intro hx
      have hy : y < b.over := finite_of_safe h y (by simp)
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hl
      rw [Starts]
      omega
    · simp only [Book.edge, ite_eq_right hl]

private theorem along_mono {f g : ℕ → ℕ → Bool} {stride : ℕ → ℕ} {xs : List ℕ} {w : ℕ}
    (h : ∀ x v, f x v = true → g x v = true) (ok : along stride f xs w = true) :
    along stride g xs w = true := by
  induction xs generalizing w with
  | nil => rfl
  | cons y ys ih =>
    rw [along, Bool.and_eq_true] at ok ⊢
    exact ⟨h _ _ ok.1, ih ok.2⟩

theorem row_sound {l : Layer} {b : Book} {i selector bits : ℕ}
    (ok : row l b i selector bits = true) : l.row b i selector bits = true := by
  unfold row at ok
  unfold Layer.row
  dsimp only at ok ⊢
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
  rcases ok with ⟨⟨⟨hb, h⟩, hf⟩, edges⟩
  rw [Bool.and_eq_true]
  refine ⟨hf, ?_⟩
  split at edges
  · rename_i he
    rw [ite_eq_left he, allBelow_iff]
    intro x hx
    exact edge_sound h hb (allBelow_iff.mp edges x hx)
  · rename_i he
    rw [ite_eq_right he, Bool.and_eq_true]
    rw [Bool.and_eq_true] at edges
    exact ⟨edges.1, along_mono (fun _ _ ↦ edge_sound h hb) edges.2⟩

/-- Every checked row has a witness for the general Bellman comparison. -/
theorem batch_ok {l : Layer} {b : Book} {t : Layer.Batch}
    (h : checkBatch l b t = true) : l.RangeOK b t.start t.size := by
  rw [checkBatch, allFrom_iff] at h
  intro i hi hu
  exact ⟨_, _, row_sound (h i hi hu)⟩

end Frontier.Benchmark.Generic.Check.Moves
