/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.BenchmarkCheckOffset
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prices of offset lists

Records are visited in depth-first order, so the masses of a prefix are on a stack.
Each record adds one level to its prefix and compares the gain over a window of
samples with the claimed increase of the price. The gain never decreases
at the other samples. All failures are added up: a batch is correct if the sum is zero.
-/

@[expose] public noncomputable section

namespace Frontier.Benchmark.Generic.Check.Charge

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

/-- Masses at consecutive positions, four to a block. -/
inductive Strip | nil | cons (a b c d : ℕ) (t : Strip)

/-- Four samples: masses `q` to `t`, moments `w` to `z` and weights `a` to `d`, then the
gain `u` of the block and the gain `o` at its prefix. -/
inductive Vec | nil | cons (q r s t w x y z a b c d u o : ℕ) (l : Vec)

/-- Prefixes of the current list: record, stage of the oldest mass, first block, samples. -/
inductive Stack | nil | push (P t f : ℕ) (v : Vec) (s : Stack)

/-- Remove the last `n` levels. -/
def Stack.drop (s : Stack) (n : ℕ) : Stack :=
  Nat.rec (motive := fun _ ↦ Stack) s (fun _ t ↦
    Stack.rec (motive := fun _ ↦ Stack) .nil (fun _ _ _ _ s _ ↦ s) t) n

/-- Skip `n` blocks. -/
def Vec.drop (s : Vec) (n : ℕ) : Vec :=
  Nat.rec (motive := fun _ ↦ Vec) s (fun _ t ↦
    Vec.rec (motive := fun _ ↦ Vec) .nil (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ l _ ↦ l) t) n

/-- No earlier levels. -/
def start (s : Strip) : Vec :=
  Strip.rec (motive := fun _ ↦ Vec) .nil (fun a b c d _ ih ↦ .cons 0 0 0 0 0 0 0 0 a b c d 0 0 ih) s

/-- Same formula as `Quadrature.split`. -/
def charge (c q z : ℕ) : ℕ := c *ₙ (z *ₙ z) /ₙ (q *ₙ (q +ₙ c))

/-- Add a level whose offset is `g` sixteenths. -/
def grow (g : ℕ) (v : Vec) : Strip → Vec :=
  Vec.rec (motive := fun _ ↦ Strip → Vec) (fun _ ↦ .nil)
    (fun q r s t w x y z a b c d u _ _ ih l ↦ Strip.rec (motive := fun _ ↦ Vec) .nil
      (fun a' b' c' d' l _ ↦ .cons (q +ₙ a') (r +ₙ b') (s +ₙ c') (t +ₙ d')
        (w +ₙ a' *ₙ g) (x +ₙ b' *ₙ g) (y +ₙ c' *ₙ g) (z +ₙ d' *ₙ g) a b c d
        (charge a (q +ₙ a') (w +ₙ a' *ₙ g) +ₙ charge b (r +ₙ b') (x +ₙ b' *ₙ g) +ₙ
          charge c (s +ₙ c') (y +ₙ c' *ₙ g) +ₙ charge d (t +ₙ d') (z +ₙ d' *ₙ g))
        u (ih l)) l) v

/-- Shortfall over `n` blocks: `r` and the old gains less `s` and the new gains. -/
def short (n : ℕ) : Vec → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ ↦ Vec → ℕ → ℕ → ℕ) (fun _ r s ↦ r -ₙ s)
    (fun _ ih v r s ↦ Vec.rec (motive := fun _ ↦ ℕ) (r -ₙ s)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ u o l _ ↦ ih l (r +ₙ o) (s +ₙ u)) v) n

/-- Failures of the shape of a record `C` that adds the digit `h` to the record `P`. -/
def grows (low P C t h : ℕ) : ℕ :=
  (((P &ₙ 255) -ₙ ((C &ₙ 255) +ₙ 10)) +ₙ (((C &ₙ 255) +ₙ 10) -ₙ (P &ₙ 255))) +ₙ
    ((1 -ₙ t) +ₙ ((1 -ₙ h) +ₙ ((low -ₙ (C &ₙ 255)) +ₙ (C &ₙ 246290604621824))))

/-- Evaluate the index before the table. -/
def seek (lo : ℕ → Strip) (k : ℕ) : Strip :=
  Nat.rec (motive := fun _ ↦ Strip) .nil (fun j _ ↦ lo j) (Nat.succ k)

/-- Check `n` records from `k` on. The witness `w` has 19 bits a record: levels to remove (4),
then the first block relative to the prefix, the start of the window and its length (5 each). -/
def cells (lo : ℕ → Strip) (tab : ℕ → ℕ) (low n : ℕ) : ℕ → ℕ → Stack → ℕ :=
  Nat.rec (motive := fun _ ↦ ℕ → ℕ → Stack → ℕ) (fun _ _ _ ↦ 0)
    (fun _ ih k w st ↦ given k k ↦ given (pick tab k) C ↦
    Stack.rec (motive := fun _ ↦ ℕ) 1 (fun P t f v s _ ↦
      given ((C >>>ₙ 48) -ₙ (P >>>ₙ 48) *ₙ 1024) h ↦ given (f +ₙ ((w >>>ₙ 4) &ₙ 31)) f' ↦
      (grows low P C t h +ₙ ((4 *ₙ f' +ₙ h) -ₙ 104)) +ₙ
        (fun v' : Vec ↦ short ((w >>>ₙ 14) &ₙ 31) (v'.drop ((w >>>ₙ 9) &ₙ 31))
          (125 *ₙ (((C &ₙ 281474976710655) +ₙ 10) -ₙ (P &ₙ 281474976710655))) 0 +ₙ
          ih (Nat.succ k) (w >>>ₙ 19) (.push C (t -ₙ 1) f' v' (.push P t f v s)))
        (grow (16 *ₙ (h -ₙ 1)) (v.drop ((w >>>ₙ 4) &ₙ 31))
          (seek lo ((t -ₙ 1) *ₙ 104 +ₙ (4 *ₙ f' +ₙ (h -ₙ 1))))))
      (st.drop (w &ₙ 15))) n

/-- Failures of a batch of `n` records from `k` on, starting at the empty list. -/
def prices (lo : ℕ → Strip) (tab : ℕ → ℕ) (low stage n k w : ℕ) : ℕ :=
  cells lo tab low n k w (.push 120 stage 0 (start (seek lo (stage *ₙ 104))) .nil)

/-- The strip lists the masses of stage `t` from position `y` on. It may end early. -/
def Strip.Reads (q : Quadrature) (t : ℕ) (s : Strip) : ℕ → Prop :=
  Strip.rec (motive := fun _ ↦ ℕ → Prop) (fun _ ↦ True)
    (fun a b c d _ ih y ↦ a = q.wing t y ∧ b = q.wing t (y + 1) ∧ c = q.wing t (y + 2) ∧
      d = q.wing t (y + 3) ∧ ih (y + 4)) s

/-- Entry `104 * t + y` lists the masses of stage `t` from position `y` on. -/
def Loaded (r : Row) (lo : ℕ → Strip) : Prop :=
  ∀ t < r.horizon, ∀ y < 104, (lo (t * 104 + y)).Reads r.q t y

/-- Compare a strip with 48-bit digits. -/
def Strip.test (s : Strip) : ℕ → Bool :=
  Strip.rec (motive := fun _ ↦ ℕ → Bool) (fun _ ↦ true)
    (fun a b c d _ ih z ↦ Nat.beq (z &ₙ 281474976710655) a &&
      Nat.beq ((z >>>ₙ 48) &ₙ 281474976710655) b && Nat.beq ((z >>>ₙ 96) &ₙ 281474976710655) c &&
      Nat.beq ((z >>>ₙ 144) &ₙ 281474976710655) d && ih (z >>>ₙ 192)) s

/-- All strips agree with the packed masses `bin` and these with the rule. -/
def load (r : Row) (lo : ℕ → Strip) (bin : ℕ → ℕ) : Bool :=
  allBelow (fun t ↦
    allBelow (fun y ↦
      Nat.beq ((bin t >>>ₙ (48 *ₙ y)) &ₙ 281474976710655) (r.q.wing t y)) (2 * r.q.W + 1) &&
    Nat.beq (bin t >>>ₙ (48 *ₙ (2 * r.q.W + 1))) 0 &&
    allBelow (fun y ↦ (lo (t * 104 + y)).test (bin t >>>ₙ (48 *ₙ y))) 104) r.horizon

private theorem and_mask (x : ℕ) : Nat.land x 281474976710655 = x % 2 ^ 48 :=
  Nat.and_two_pow_sub_one_eq_mod x 48

private theorem shift_add (z a b : ℕ) : (z >>> a) >>> b = z >>> (a + b) :=
  (Nat.shiftRight_add z a b).symm

/-- A strip that agrees with the digits of `z` lists the masses behind them. -/
private theorem Strip.reads_of_test {q : Quadrature} {t : ℕ} {z : ℕ}
    (hz : ∀ y, (z >>> (48 * y)) % 2 ^ 48 = q.wing t y) (s : Strip) :
    ∀ y, s.test (z >>> (48 * y)) = true → s.Reads q t y := by
  induction s with
  | nil => exact fun _ _ ↦ trivial
  | cons a b c d s ih =>
    intro y h
    change (Nat.beq (Nat.land (z >>> (48 * y)) 281474976710655) a &&
      Nat.beq (Nat.land ((z >>> (48 * y)) >>> 48) 281474976710655) b &&
      Nat.beq (Nat.land ((z >>> (48 * y)) >>> 96) 281474976710655) c &&
      Nat.beq (Nat.land ((z >>> (48 * y)) >>> 144) 281474976710655) d &&
      s.test ((z >>> (48 * y)) >>> 192)) = true at h
    simp only [Bool.and_eq_true, Nat.beq_eq, and_mask, shift_add] at h
    obtain ⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, hs⟩ := h
    refine ⟨ha ▸ hz y, ?_, ?_, ?_, ih _ hs⟩
    · rw [← hb, ← hz]; rfl
    · rw [← hc, ← hz]; rfl
    · rw [← hd, ← hz]; rfl

theorem load_sound {r : Row} {lo : ℕ → Strip} {bin : ℕ → ℕ} (h : load r lo bin = true) :
    Loaded r lo := by
  intro t ht y hy
  have h := allBelow_iff.mp h t ht
  simp only [Bool.and_eq_true, allBelow_iff, Nat.beq_eq, and_mask] at h
  obtain ⟨⟨hd, he⟩, hs⟩ := h
  refine Strip.reads_of_test (fun x ↦ ?_) _ y (hs y hy)
  by_cases hx : x < 2 * r.q.W + 1
  · exact hd x hx
  · have h0 : bin t >>> (48 * x) = 0 := by
      have : 48 * x = 48 * (2 * r.q.W + 1) + 48 * (x - (2 * r.q.W + 1)) := by omega
      rw [this, ← shift_add]
      change bin t >>> (48 * (2 * r.q.W + 1)) = 0 at he
      rw [he, Nat.zero_shiftRight]
    rw [h0, Quadrature.wing, ite_eq_right (by omega), Nat.zero_mod]

/-! ### Gains when the oldest level is added -/

private theorem mass_snoc (q : Quadrature) (g y : ℕ) (o : List ℕ) : ∀ i,
    q.mass i (o ++ [g]) y = q.mass i o y + q.wing (i - o.length - 1) (y + q.M * g) := by
  induction o with
  | nil => intro i; simp [Quadrature.mass]
  | cons a o ih =>
    intro i
    simp only [List.cons_append, Quadrature.mass, ih, List.length_cons]
    rw [show i - 1 - o.length - 1 = i - (o.length + 1) - 1 by omega]
    ring

private theorem moment_snoc (q : Quadrature) (g y : ℕ) (o : List ℕ) : ∀ i,
    q.moment i (o ++ [g]) y =
      q.moment i o y + 16 * g * q.wing (i - o.length - 1) (y + q.M * g) := by
  induction o with
  | nil => intro i; simp [Quadrature.moment]
  | cons a o ih =>
    intro i
    simp only [List.cons_append, Quadrature.moment, ih, List.length_cons]
    rw [show i - 1 - o.length - 1 = i - (o.length + 1) - 1 by omega]
    ring

private theorem moment_le (q : Quadrature) (g y : ℕ) (o : List ℕ) (h : ∀ x ∈ o, x ≤ g) : ∀ i,
    q.moment i o y ≤ 16 * g * q.mass i o y := by
  induction o with
  | nil => intro i; simp [Quadrature.moment]
  | cons a o ih =>
    intro i
    simp only [Quadrature.mass, Quadrature.moment, mul_add]
    have ha : a ≤ g := h a (by simp)
    gcongr
    exact ih (fun x hx ↦ h x (by simp [hx])) _

private theorem div_mono {a b c d : ℕ} (hb : 0 < b) (hd : 0 < d) (h : a * d ≤ c * b) :
    a / b ≤ c / d := by
  rw [Nat.le_div_iff_mul_le hd]
  refine Nat.le_of_mul_le_mul_right ?_ hb
  calc a / b * d * b = a / b * b * d := by ring
    _ ≤ a * d := Nat.mul_le_mul_right _ (Nat.div_mul_le_self a b)
    _ ≤ c * b := h

/-- More mass at a distance of at least the mean increases the loss. -/
private theorem split_mono {c P z a g : ℕ} (h : z ≤ g * P) :
    Quadrature.split c P z ≤ Quadrature.split c (P + a) (z + g * a) := by
  unfold Quadrature.split
  rcases Nat.eq_zero_or_pos P with rfl | hP
  · simp
  refine div_mono (by positivity) (by positivity) ?_
  have h1 : z * (P + a) ≤ (z + g * a) * P := by nlinarith [Nat.mul_le_mul_right a h]
  have h2 : z * (P + a + c) ≤ (z + g * a) * (P + c) := by
    nlinarith [Nat.mul_le_mul_right a h, Nat.zero_le (g * a * c)]
  calc c * (z * z) * ((P + a) * (P + a + c)) = c * ((z * (P + a)) * (z * (P + a + c))) := by ring
    _ ≤ c * (((z + g * a) * P) * ((z + g * a) * (P + c))) := by gcongr
    _ = _ := by ring

private theorem gain_mono (q : Quadrature) (i g y : ℕ) (o : List ℕ) (h : ∀ x ∈ o, x ≤ g) :
    q.gain i o y ≤ q.gain i (o ++ [g]) y := by
  rw [Quadrature.gain, Quadrature.gain, mass_snoc, moment_snoc]
  exact split_mono (moment_le q g y o h i)

private theorem gain_nil (q : Quadrature) (i y : ℕ) : q.gain i [] y = 0 := by
  simp [Quadrature.gain, Quadrature.split, Quadrature.mass]

private theorem gain_outside (q : Quadrature) (i y : ℕ) (o : List ℕ) (h : 2 * q.W + 1 ≤ y) :
    q.gain i o y = 0 := by
  simp [Quadrature.gain, Quadrature.split, Quadrature.wing, show ¬ y ≤ 2 * q.W by omega]

/-! ### Meaning of a vector -/

/-- Sum over the block of samples at `n`. -/
private def block (f : ℕ → ℕ) (n : ℕ) : ℕ := f n + f (n + 1) + f (n + 2) + f (n + 3)

/-- The vector lists the masses, moments, weights and charges of `o` from sample `n` on. -/
private def Vec.Holds (Q : Quadrature) (i : ℕ) (o : List ℕ) : Vec → ℕ → Prop
  | .nil, _ => True
  | .cons q r s t w x y z a b c d u _ l, n =>
    (q = Q.mass i o n ∧ r = Q.mass i o (n + 1) ∧ s = Q.mass i o (n + 2) ∧
      t = Q.mass i o (n + 3)) ∧
    (w = Q.moment i o n ∧ x = Q.moment i o (n + 1) ∧ y = Q.moment i o (n + 2) ∧
      z = Q.moment i o (n + 3)) ∧
    (a = Q.wing i n ∧ b = Q.wing i (n + 1) ∧ c = Q.wing i (n + 2) ∧ d = Q.wing i (n + 3)) ∧
    u = block (Q.gain i o) n ∧ l.Holds Q i o (n + 4)

/-- The charges of the vector and of its prefix are block sums of `f` and `g`. -/
private def Vec.Sums (f g : ℕ → ℕ) : Vec → ℕ → Prop
  | .nil, _ => True
  | .cons _ _ _ _ _ _ _ _ _ _ _ _ u o l, n => u = block f n ∧ o = block g n ∧ l.Sums f g (n + 4)

private theorem Vec.drop_succ (v : Vec) (m : ℕ) : v.drop (m + 1) =
    Vec.rec (motive := fun _ ↦ Vec) .nil (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ l _ ↦ l) (v.drop m) :=
  rfl

private theorem Vec.Holds.drop {Q : Quadrature} {i : ℕ} {o : List ℕ} {v : Vec} {n : ℕ}
    (h : v.Holds Q i o n) (m : ℕ) : (v.drop m).Holds Q i o (n + 4 * m) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [Vec.drop_succ]
    cases hv : v.drop m with
    | nil => trivial
    | cons q r s t w x y z a b c d u e l => rw [hv] at ih; exact ih.2.2.2.2

private theorem Vec.Sums.drop {f g : ℕ → ℕ} {v : Vec} {n : ℕ}
    (h : v.Sums f g n) (m : ℕ) : (v.drop m).Sums f g (n + 4 * m) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [Vec.drop_succ]
    cases hv : v.drop m with
    | nil => trivial
    | cons q r s t w x y z a b c d u e l => rw [hv] at ih; exact ih.2.2

private theorem start_holds {Q : Quadrature} {i : ℕ} (s : Strip) : ∀ n, s.Reads Q i n →
    (start s).Holds Q i [] n := by
  induction s with
  | nil => exact fun _ _ ↦ trivial
  | cons a b c d s ih =>
    rintro n ⟨ha, hb, hc, hd, hs⟩
    exact ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨ha, hb, hc, hd⟩,
      by simp [block, gain_nil], ih _ hs⟩

private theorem charge_eq (Q : Quadrature) (i y : ℕ) (o : List ℕ) :
    charge (Q.wing i y) (Q.mass i o y) (Q.moment i o y) = Q.gain i o y := rfl

private theorem grow_cons (g q r s t w x y z a b c d u o a' b' c' d' : ℕ) (v : Vec) (l : Strip) :
    grow g (.cons q r s t w x y z a b c d u o v) (.cons a' b' c' d' l) =
      .cons (q + a') (r + b') (s + c') (t + d') (w + a' * g) (x + b' * g) (y + c' * g)
        (z + d' * g) a b c d
        (charge a (q + a') (w + a' * g) + charge b (r + b') (x + b' * g) +
          charge c (s + c') (y + c' * g) + charge d (t + d') (z + d' * g)) u (grow g v l) := rfl

private theorem grow_holds {Q : Quadrature} {i g : ℕ} {o : List ℕ} (hM : Q.M = 1) (v : Vec) :
    ∀ (l : Strip) (n : ℕ), v.Holds Q i o n → l.Reads Q (i - o.length - 1) (n + g) →
      (grow (16 * g) v l).Holds Q i (o ++ [g]) n ∧
        (grow (16 * g) v l).Sums (Q.gain i (o ++ [g])) (Q.gain i o) n := by
  induction v with
  | nil => exact fun _ _ _ _ ↦ ⟨trivial, trivial⟩
  | cons q r s t w x y z a b c d u e v ih =>
    intro l n hv hl
    cases l with
    | nil => exact ⟨trivial, trivial⟩
    | cons a' b' c' d' l =>
      obtain ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl, hv⟩ := hv
      obtain ⟨ha, hb, hc, hd, hl⟩ := hl
      have hm (y k : ℕ) (hk : k = Q.wing (i - o.length - 1) (y + g)) :
          Q.mass i o y + k = Q.mass i (o ++ [g]) y := by rw [mass_snoc, hM, one_mul, hk]
      have hz (y k : ℕ) (hk : k = Q.wing (i - o.length - 1) (y + g)) :
          Q.moment i o y + k * (16 * g) = Q.moment i (o ++ [g]) y := by
        rw [moment_snoc, hM, one_mul, hk, Nat.mul_comm]
      rw [Nat.add_right_comm] at hb hc hd hl
      rw [grow_cons, hm n a' ha, hm _ b' hb, hm _ c' hc, hm _ d' hd,
        hz n a' ha, hz _ b' hb, hz _ c' hc, hz _ d' hd]
      simp only [charge_eq]
      obtain ⟨h1, h2⟩ := ih l (n + 4) hv hl
      exact ⟨⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl, h1⟩,
        rfl, rfl, h2⟩

/-! ### The window -/

private theorem sum_block (f : ℕ → ℕ) (n m : ℕ) : ∑ j ∈ Finset.range (4 * (m + 1)), f (n + j) =
    block f n + ∑ j ∈ Finset.range (4 * m), f (n + 4 + j) := by
  rw [show 4 * (m + 1) = 4 + 4 * m by ring, Finset.sum_range_add]
  simp [Finset.sum_range_succ, block, Nat.add_assoc]

private theorem short_le {f g : ℕ → ℕ} (n : ℕ) : ∀ (v : Vec) (y r s : ℕ), v.Sums f g y →
    short n v r s = 0 → ∃ m, r + ∑ j ∈ Finset.range (4 * m), g (y + j) ≤
      s + ∑ j ∈ Finset.range (4 * m), f (y + j) := by
  induction n with
  | zero =>
    intro v y r s _ h
    change r - s = 0 at h
    exact ⟨0, by simpa using Nat.le_of_sub_eq_zero h⟩
  | succ n ih =>
    intro v y r s hv h
    cases v with
    | nil =>
      change r - s = 0 at h
      exact ⟨0, by simpa using Nat.le_of_sub_eq_zero h⟩
    | cons _ _ _ _ _ _ _ _ _ _ _ _ u o l =>
      obtain ⟨rfl, rfl, hl⟩ := hv
      obtain ⟨m, hm⟩ := ih l (y + 4) _ _ hl h
      refine ⟨m + 1, ?_⟩
      rw [sum_block, sum_block]
      change r + block g y + _ ≤ s + block f y + _ at hm
      omega

/-- An increase over a window is one over all samples if no sample decreases. -/
private theorem sum_le_of_window {f g : ℕ → ℕ} {r y m K : ℕ} (hgf : ∀ x, g x ≤ f x)
    (hg : ∀ x, K ≤ x → g x = 0) (hf : ∀ x, K ≤ x → f x = 0)
    (h : r + ∑ j ∈ Finset.range m, g (y + j) ≤ ∑ j ∈ Finset.range m, f (y + j)) :
    r + ∑ x ∈ Finset.range K, g x ≤ ∑ x ∈ Finset.range K, f x := by
  have ext (e : ℕ → ℕ) (he : ∀ x, K ≤ x → e x = 0) : ∑ x ∈ Finset.range K, e x =
      ∑ x ∈ Finset.range y, e x + ∑ j ∈ Finset.range m, e (y + j) +
        ∑ j ∈ Finset.range K, e (y + m + j) := by
    rw [← Finset.sum_range_add, ← Finset.sum_range_add, Nat.add_comm (y + m) K,
      Finset.sum_range_add, Finset.sum_eq_zero (s := Finset.range (y + m)), Nat.add_zero]
    exact fun x _ ↦ he _ (by omega)
  rw [ext g hg, ext f hf]
  have h1 := Finset.sum_le_sum fun x (_ : x ∈ Finset.range y) ↦ hgf x
  have h2 := Finset.sum_le_sum fun x (_ : x ∈ Finset.range K) ↦ hgf (y + m + x)
  omega

/-! ### The stack -/

/-- A frame holds for every list of offsets with the key of its record. -/
private structure Frame (r : Row) (stage P t f : ℕ) (v : Vec) : Prop where
  stage_le : t ≤ stage
  length : P % 256 + 10 * (stage - t) = 120
  holds : ∀ o : List ℕ, o.Pairwise (· ≤ ·) → (∀ g ∈ o, g < 1023) → o.length = stage - t →
    P >>> 48 = code o → v.Holds r.q stage o (4 * f) ∧
      32000 * ((P >>> 8) % 2 ^ 40) ≤ ∑ y ∈ Finset.range (2 * r.q.W + 1), r.q.gain stage o y

private def Stack.Good (r : Row) (stage : ℕ) : Stack → Prop
  | .nil => True
  | .push P t f v s => Frame r stage P t f v ∧ s.Good r stage

private theorem Stack.drop_succ (s : Stack) (m : ℕ) : s.drop (m + 1) =
    Stack.rec (motive := fun _ ↦ Stack) .nil (fun _ _ _ _ s _ ↦ s) (s.drop m) := rfl

private theorem Stack.Good.drop {r : Row} {stage : ℕ} {s : Stack} (h : s.Good r stage) (m : ℕ) :
    (s.drop m).Good r stage := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [Stack.drop_succ]
    cases hs : s.drop m with
    | nil => trivial
    | push P t f v s => rw [hs] at ih; exact ih.2

private theorem code_snoc (o : List ℕ) (g : ℕ) : code (o ++ [g]) = 1024 * code o + (g + 1) := by
  simp [Offset.code]

/-- The record part of a step, with all numbers in place. -/
private def Step (lo : ℕ → Strip) (low C P t f f' h m n d : ℕ) (v : Vec) : Prop :=
  h = C >>> 48 - (P >>> 48) * 1024 ∧ f' = f + d ∧ grows low P C t h = 0 ∧ 4 * f' + h - 104 = 0 ∧
    short n ((grow (16 * (h - 1)) (v.drop d)
      (lo ((t - 1) * 104 + (4 * f' + (h - 1))))).drop m)
      (125 * ((C &&& 281474976710655) + 10 - (P &&& 281474976710655))) 0 = 0

private theorem grows_zero {low P C t h : ℕ} (H : grows low P C t h = 0) :
    P % 256 = C % 256 + 10 ∧ 1 ≤ t ∧ 1 ≤ h ∧ low ≤ C % 256 ∧ (C >>> 8) % 2 ^ 40 < 2 ^ 37 := by
  have e (x : ℕ) : x &&& 255 = x % 256 := Nat.and_two_pow_sub_one_eq_mod x 8
  change (((P &&& 255) - ((C &&& 255) + 10)) + (((C &&& 255) + 10) - (P &&& 255))) +
    ((1 - t) + ((1 - h) + ((low - (C &&& 255)) + (C &&& 246290604621824)))) = 0 at H
  rw [e, e] at H
  have hb : C &&& 246290604621824 = 0 := by omega
  have h7 : (C >>> 45) % 8 = 0 := by
    have := congrArg (· >>> 45) hb
    simp only [Nat.shiftRight_and_distrib, Nat.zero_shiftRight] at this
    rw [← this]
    exact (Nat.and_two_pow_sub_one_eq_mod (C >>> 45) 3).symm
  rw [Nat.shiftRight_eq_div_pow] at h7 ⊢
  omega

/-- The low 48 bits hold the length and the price. -/
private theorem low_digits (x : ℕ) :
    x &&& 281474976710655 = x % 256 + 256 * ((x >>> 8) % 2 ^ 40) := by
  rw [Nat.shiftRight_eq_div_pow, ← Nat.mod_mul]
  exact Nat.and_two_pow_sub_one_eq_mod x 48

private theorem Frame.step {r : Row} {lo : ℕ → Strip} {low stage C P t f f' h m n d : ℕ} {v : Vec}
    (hM : r.q.M = 1) (hlo : Loaded r lo) (hlow : 10 * (13 - r.p) ≤ low) (hs : stage < r.horizon)
    (F : Frame r stage P t f v) (S : Step lo low C P t f f' h m n d v) :
    Priced r stage C ∧ Frame r stage C (t - 1) f'
      (grow (16 * (h - 1)) (v.drop d) (lo ((t - 1) * 104 + (4 * f' + (h - 1))))) := by
  obtain ⟨hh, hf, hg, hw, hshort⟩ := S
  obtain ⟨hP, ht, h1, hl, hv⟩ := grows_zero hg
  have hst := F.stage_le
  have hlen := F.length
  have key : ∀ o : List ℕ, o.Pairwise (· ≤ ·) → (∀ g ∈ o, g < 1023) →
      o.length = stage - (t - 1) → C >>> 48 = code o →
      (grow (16 * (h - 1)) (v.drop d) (lo ((t - 1) * 104 + (4 * f' + (h - 1))))).Holds
        r.q stage o (4 * f') ∧
      32000 * ((C >>> 8) % 2 ^ 40) ≤
        ∑ y ∈ Finset.range (2 * r.q.W + 1), r.q.gain stage o y := by
    intro o ho hd hn hc
    obtain ⟨o, g, rfl⟩ : ∃ o' g, o = o' ++ [g] := by
      rcases List.eq_nil_or_concat o with rfl | ⟨o', g, rfl⟩
      · simp at hn; omega
      · exact ⟨o', g, by simp⟩
    have hg' : g < 1023 := hd g (by simp)
    rw [code_snoc] at hc
    have hgh : h - 1 = g := by omega
    have hk : P >>> 48 = code o := by omega
    have hn' : o.length = stage - t := by simp at hn; omega
    have ho' := List.pairwise_append.mp ho
    obtain ⟨H, hs'⟩ := F.holds o ho'.1 (fun x hx ↦ hd x (by simp [hx])) hn' hk
    have hd' := H.drop d
    rw [show 4 * f + 4 * d = 4 * f' by omega] at hd'
    have hr := hlo (t - 1) (by omega) (4 * f' + (h - 1)) (by omega)
    rw [show t - 1 = stage - o.length - 1 by omega] at hr
    rw [show t - 1 = stage - o.length - 1 by omega] at hshort ⊢
    rw [hgh] at hr hshort ⊢
    obtain ⟨G1, G2⟩ := grow_holds hM _ _ _ hd' hr
    refine ⟨G1, ?_⟩
    obtain ⟨k, hk'⟩ := short_le n _ _ _ _ (G2.drop m) hshort
    rw [Nat.zero_add] at hk'
    have hle := sum_le_of_window (K := 2 * r.q.W + 1)
      (fun x ↦ gain_mono r.q stage g x o (fun a ha ↦ ho'.2.2 a ha g (by simp)))
      (fun x hx ↦ gain_outside r.q stage x _ hx) (fun x hx ↦ gain_outside r.q stage x _ hx) hk'
    rw [low_digits, low_digits] at hle
    omega
  refine ⟨⟨by omega, hv, by omega, fun o ho hd hn hc ↦ ?_⟩, by omega, by omega, key⟩
  have := (key o ho hd (by omega) hc).2
  rw [Quadrature.score, hM, Nat.le_div_iff_mul_le (by norm_num)]
  omega

private theorem cells_succ (lo : ℕ → Strip) (tab : ℕ → ℕ) (low n k w : ℕ) (st : Stack) :
    cells lo tab low (n + 1) k w st = Stack.rec (motive := fun _ ↦ ℕ) 1 (fun P t f v s _ ↦
      let C := pick tab k
      let h := C >>> 48 - (P >>> 48) * 1024
      let f' := f + ((w >>> 4) &&& 31)
      let v' := grow (16 * (h - 1)) (v.drop ((w >>> 4) &&& 31))
        (lo ((t - 1) * 104 + (4 * f' + (h - 1))))
      (grows low P C t h + (4 * f' + h - 104)) +
        (short ((w >>> 14) &&& 31) (v'.drop ((w >>> 9) &&& 31))
          (125 * ((C &&& 281474976710655) + 10 - (P &&& 281474976710655))) 0 +
        cells lo tab low n (k + 1) (w >>> 19) (.push C (t - 1) f' v' (.push P t f v s))))
      (st.drop (w &&& 15)) := rfl

private theorem cells_sound {r : Row} {lo : ℕ → Strip} {tab : ℕ → ℕ} {low stage : ℕ}
    (hM : r.q.M = 1) (hlo : Loaded r lo) (hlow : 10 * (13 - r.p) ≤ low) (hs : stage < r.horizon)
    (n : ℕ) : ∀ (k w : ℕ) (st : Stack), st.Good r stage → cells lo tab low n k w st = 0 →
      ∀ j, k ≤ j → j < k + n → Priced r stage (pick tab j) := by
  induction n with
  | zero => intro k w st _ _ j h1 h2; omega
  | succ n ih =>
    intro k w st hst h j h1 h2
    have hd := hst.drop (w &&& 15)
    rw [cells_succ] at h
    cases hq : st.drop (w &&& 15) with
    | nil => rw [hq] at h; exact absurd h one_ne_zero
    | push P t f v s =>
      rw [hq] at h hd
      dsimp only at h
      obtain ⟨h', h''⟩ := Nat.add_eq_zero_iff.mp h
      obtain ⟨hg, hw⟩ := Nat.add_eq_zero_iff.mp h'
      obtain ⟨hr, hc⟩ := Nat.add_eq_zero_iff.mp h''
      obtain ⟨p, F⟩ := hd.1.step hM hlo hlow hs ⟨rfl, rfl, hg, hw, hr⟩
      rcases Nat.eq_or_lt_of_le h1 with rfl | h1
      · exact p
      · refine ih _ _ _ ?_ hc j h1 (by omega)
        exact ⟨F, hd⟩

/-- A batch with no failures proves its records. -/
theorem prices_sound {r : Row} {lo : ℕ → Strip} {tab : ℕ → ℕ} {low stage n k w : ℕ}
    (hM : r.q.M = 1) (hlo : Loaded r lo) (hlow : 10 * (13 - r.p) ≤ low) (hs : stage < r.horizon)
    (h : Nat.beq (prices lo tab low stage n k w) 0 = true) :
    ∀ j, k ≤ j → j < k + n → Priced r stage (pick tab j) := by
  refine cells_sound hM hlo hlow hs n k w _ ?_ (Nat.eq_of_beq_eq_true h)
  refine ⟨⟨le_rfl, by simp, ?_⟩, trivial⟩
  intro o _ _ ho _
  obtain rfl : o = [] := List.length_eq_zero_iff.mp (by omega)
  exact ⟨start_holds _ _ (hlo stage hs 0 (by norm_num)), by simp⟩

/-- The record for no offsets. -/
theorem priced_none {r : Row} {i : ℕ} (hp : 1 ≤ r.p) : Priced r i 120 :=
  ⟨by norm_num, by norm_num, by omega, fun _ _ _ _ _ ↦ by simp⟩

end Frontier.Benchmark.Generic.Check.Charge
