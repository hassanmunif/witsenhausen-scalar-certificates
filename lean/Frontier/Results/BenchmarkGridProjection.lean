/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.BenchmarkGrid
public import Frontier.Results.BenchmarkSampling

/-!
# Projection of a translated lattice row

The displacement alphabet retains all offsets in finite blocks and charges
only the first omitted displacement on overflow. A common translation of
all levels and source knots preserves control costs. On this same translated
grid, the Gaussian sampling bound funds all charged intervals together. The
prices of the intervals with a common last level telescope to the variance which
that level adds to the longest block without overflow.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Real

namespace Frontier.Benchmark.Generic.Grid

variable (G : Grid)

/-- The displacement is recorded exactly in the closed interval of radius `G.R`. -/
def symbol (k : ℕ → ℤ) (i : ℕ) : ℕ :=
  if -(G.R : ℤ) ≤ k i - G.K * (i : ℤ) ∧ k i - G.K * (i : ℤ) ≤ G.R then
    (k i - G.K * (i : ℤ) + G.R).toNat
  else G.over

/-- Earlier symbols in reverse order. -/
def history (k : ℕ → ℤ) (i : ℕ) : List ℕ := (List.range i).reverse.map (G.symbol k)

/-- The block from i to j, including both endpoints and beginning with the newest. -/
def suffix (k : ℕ → ℤ) (i j : ℕ) : List ℕ :=
  G.symbol k j :: (G.history k j).take (j - i)

variable {k : ℕ → ℤ} {i j : ℕ}

theorem symbol_le (k : ℕ → ℤ) (i : ℕ) : G.symbol k i ≤ G.over := by
  unfold symbol
  unfold over
  split <;> omega

theorem symbol_eq (h : G.symbol k i < G.over) :
    (G.symbol k i : ℤ) = k i - G.K * (i : ℤ) + G.R := by
  by_cases hv : -(G.R : ℤ) ≤ k i - G.K * (i : ℤ) ∧ k i - G.K * (i : ℤ) ≤ G.R
  · rw [symbol, ite_eq_left hv]
    omega
  · rw [symbol, ite_eq_right hv] at h
    omega

/-- A legal move follows every ordered pair of lattice positions. -/
theorem symbol_legal (hk : MonotoneOn k (Set.Iio G.n)) (hi : i + 1 < G.n) :
    G.symbol k (i + 1) ≤ G.over ∧
      (G.symbol k i = G.over ∨ G.symbol k (i + 1) = G.over ∨
        G.symbol k i ≤ G.K + G.symbol k (i + 1)) := by
  refine ⟨G.symbol_le _ _, ?_⟩
  have hm := hk (show i ∈ Set.Iio G.n from (Nat.lt_succ_self i).trans hi)
    (show i + 1 ∈ Set.Iio G.n from hi) (Nat.le_succ i)
  by_cases h₁ : G.symbol k i = G.over
  · exact Or.inl h₁
  by_cases h₂ : G.symbol k (i + 1) = G.over
  · exact Or.inr (Or.inl h₂)
  have he₁ := G.symbol_eq (lt_of_le_of_ne (G.symbol_le k i) h₁)
  have he₂ := G.symbol_eq (lt_of_le_of_ne (G.symbol_le k (i + 1)) h₂)
  rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one] at he₂
  omega

@[simp] theorem history_zero (k : ℕ → ℤ) : G.history k 0 = [] := by simp [history]

theorem history_succ (k : ℕ → ℤ) (i : ℕ) :
    G.history k (i + 1) = G.symbol k i :: G.history k i := by
  simp [history, List.range_succ, List.reverse_append]

@[simp] theorem history_length (k : ℕ → ℤ) (i : ℕ) : (G.history k i).length = i := by
  simp [history]

theorem suffix_length (k : ℕ → ℤ) (h : i < j) : (G.suffix k i j).length = j + 1 - i := by
  simp only [suffix, List.length_cons, List.length_take, history_length]
  omega

private theorem aux_length (base : ℕ) (xs : List ℕ) :
    (offsetsAux G.K base xs).length = xs.length := by
  induction xs generalizing base with
  | nil => rfl
  | cons x xs ih => simp only [offsetsAux, List.length_cons, ih]

private theorem aux_get (base : ℕ) (xs : List ℕ) (r : ℕ) (hr : r < xs.length) :
    (offsetsAux G.K base xs).getD r 0 = base + G.K * r - xs.getD r 0 := by
  induction xs generalizing base r with
  | nil => simp at hr
  | cons x xs ih =>
    cases r with
    | zero => simp [offsetsAux]
    | succ r =>
      have hr' : r < xs.length := by simpa using hr
      rw [offsetsAux, List.getD_cons_succ, List.getD_cons_succ, ih _ _ hr', Nat.mul_succ]
      omega

/-- Every stored offset in a finite suffix is the exact lattice difference. -/
theorem offsets_spec (hk : MonotoneOn k (Set.Iio G.n)) (hij : i < j) (hj : j < G.n)
    (hv : valid G.over (G.suffix k i j)) :
    let o := offsetsOf G.K (G.suffix k i j)
    o.length = j - i ∧ (o.getLastD 0 : ℤ) = k j - k i ∧
      ∀ r < o.length, (o.getD r 0 : ℤ) = k j - k (j - (r + 1)) := by
  let xs := (G.history k j).take (j - i)
  let o := offsetsAux G.K (G.K + G.symbol k j) xs
  have hxs : xs.length = j - i := by simp [xs]
  have ho : o.length = j - i := (G.aux_length _ xs).trans hxs
  simp only [valid, List.all_eq_true, decide_eq_true_eq] at hv
  have h₀ := G.symbol_eq (hv (G.symbol k j) (by simp [suffix]))
  have he (r : ℕ) (hr : r < o.length) :
      (o.getD r 0 : ℤ) = k j - k (j - (r + 1)) := by
    have hr' : r < j - i := by omega
    have hp : xs[r]? = some (G.symbol k (j - (r + 1))) := by
      unfold xs history
      rw [List.getElem?_take_of_lt hr', List.getElem?_map,
        List.getElem?_reverse' (l := List.range j) (i := r) (j := j - (r + 1))
          (by rw [List.length_range]; omega),
        List.getElem?_range (show j - (r + 1) < j by omega), Option.map_some]
    have h₁ := G.symbol_eq (hv (G.symbol k (j - (r + 1)))
      (List.mem_cons_of_mem _ (List.mem_of_getElem? hp)))
    have hm := hk (show j - (r + 1) ∈ Set.Iio G.n from (Nat.sub_le _ _).trans_lt hj)
      (show j ∈ Set.Iio G.n from hj) (Nat.sub_le _ _)
    have hget : xs.getD r 0 = G.symbol k (j - (r + 1)) := by
      rw [List.getD_eq_getElem?_getD, hp, Option.getD_some]
    unfold o
    rw [G.aux_get _ _ r (show r < xs.length by omega), hget]
    have hstep : (G.K : ℤ) * j =
        G.K * (↑(j - (r + 1) : ℕ) : ℤ) + ↑(G.K * r : ℕ) + G.K := by
      rw [Nat.cast_sub (show r + 1 ≤ j by omega), Nat.cast_add, Nat.cast_one, Nat.cast_mul]
      ring
    omega
  refine ⟨ho, ?_, he⟩
  change (o.getLastD 0 : ℤ) = k j - k i
  have hlast := he (o.length - 1) (by omega)
  rw [show j - (o.length - 1 + 1) = i by omega] at hlast
  rwa [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, ← List.getD_eq_getElem?_getD]

private theorem symbol_abs (k : ℕ → ℤ) (i : ℕ) :
    |(G.symbol k i : ℤ) - G.R| ≤ |k i - G.K * (i : ℤ)| := by
  unfold symbol
  split
  · apply le_of_eq
    exact congrArg abs (by omega)
  · have h₁ := le_abs_self (k i - G.K * (i : ℤ))
    have h₂ := neg_le_abs (k i - G.K * (i : ℤ))
    unfold over
    rw [abs_of_nonneg (by omega)]
    omega

/-- Clipping the absolute displacement to the first omitted index can only
reduce the scaled control cost, independently of the common translation. -/
theorem symbol_control_le (H : G.Spec) {a : ℕ} (ha : a < 2) (hi : i < G.n)
    (z : ℝ) (k : ℕ → ℤ) :
    (G.S * G.F / G.P) * G.control a i (G.symbol k i) ≤
      G.prior a i *
        (G.c * ((G.b * (G.x 0 + z) + (k i : ℝ) * G.h) - G.b * (G.x i + z)) ^ 2) := by
  have he : G.b * (G.x 0 + z) + (k i : ℝ) * G.h - G.b * (G.x i + z) =
      ((k i : ℝ) - G.K * (i : ℝ)) * G.h := by
    calc
      _ = (k i : ℝ) * G.h - i * (G.b * G.d) := by
        simp only [x, Nat.cast_zero]
        ring
      _ = _ := by
        rw [H.b_mul_d]
        ring
  have hgap : |(G.symbol k i : ℝ) - G.R| ≤ |(k i : ℝ) - G.K * (i : ℝ)| := by
    exact_mod_cast G.symbol_abs k i
  refine le_trans (H.control_le a i (G.symbol k i)) ?_
  rw [he, mul_pow, mul_pow]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (sq_le_sq.mpr hgap) (sq_nonneg _))
      H.c_nonneg) (H.prior_pos ha hi).le

variable {a : ℕ}

private theorem sum_head (f : ℕ → ℕ) {i n : ℕ} (hi : i < n) :
    ∑ j ∈ Ico i n, f j = f i + ∑ j ∈ Ico (i + 1) n, f j := by
  suffices hh : (∑ j ∈ range i, f j) + (∑ j ∈ Ico i n, f j) =
      (∑ j ∈ range i, f j) + (f i + ∑ j ∈ Ico (i + 1) n, f j) from Nat.add_left_cancel hh
  rw [sum_range_add_sum_Ico f hi.le, ← add_assoc, ← sum_range_succ, sum_range_add_sum_Ico f hi]

private theorem lattice_run_from (a : ℕ) (hk : MonotoneOn k (Set.Iio G.n))
    (i : ℕ) (hi : i ≤ G.n) :
    (G.row a).prices.chain.Run i (G.history k i)
      (∑ j ∈ Ico i G.n, (G.row a).prices.price j (G.history k j) (G.symbol k j)) := by
  by_cases he : i = G.n
  · subst i
    rw [Ico_self, sum_empty]
    exact .done _
  have lt : i < G.n := by omega
  rw [sum_head _ lt]
  refine .step (x := G.symbol k i) lt ?_ ?_
  · cases i with
    | zero =>
      rw [history_zero]
      exact ⟨G.symbol_le k 0, trivial⟩
    | succ i =>
      rw [history_succ]
      exact G.symbol_legal hk lt
  · rw [← history_succ]
    exact lattice_run_from a hk (i + 1) lt
termination_by G.n - i

/-- All feasible lattice paths give complete runs, including ones whose first
or last level is outside the displacement alphabet. -/
theorem lattice_run (a : ℕ) (hk : MonotoneOn k (Set.Iio G.n)) :
    (G.row a).prices.chain.Run 0 []
      (∑ j ∈ range G.n, (G.row a).prices.price j (G.history k j) (G.symbol k j)) := by
  simpa only [history_zero, Nat.Ico_zero_eq_range] using
    G.lattice_run_from a hk 0 (Nat.zero_le _)

private theorem price_le (a : ℕ) (k : ℕ → ℤ) (j : ℕ) :
    (G.row a).prices.price j (G.history k j) (G.symbol k j) ≤
      G.control a j (G.symbol k j) +
        ∑ i ∈ range j, (G.row a).prices.delta j (G.suffix k i j) := by
  rw [PriceData.price, history_length, ← sum_range_reflect
    (fun i ↦ (G.row a).prices.delta j (G.suffix k i j)) j]
  change G.control a j (G.symbol k j) + _ ≤ _
  apply Nat.add_le_add_left
  refine le_trans (b := ∑ r ∈ range j,
      (G.row a).prices.delta j (G.symbol k j :: (G.history k j).take (r + 1))) ?_ ?_
  · exact sum_le_sum_of_subset_of_nonneg (range_mono (min_le_left _ _))
      fun _ _ _ ↦ Nat.zero_le _
  · refine le_of_eq (sum_congr rfl fun r hr ↦ ?_)
    rw [mem_range] at hr
    rw [suffix, show j - (j - 1 - r) = r + 1 by omega]

/-- Offsets from the level `j` to all earlier levels, newest first. They are exact
as long as no symbol overflows. -/
def offsets (k : ℕ → ℤ) (j : ℕ) : List ℕ :=
  offsetsAux G.K (G.K + G.symbol k j) (G.history k j)

private theorem aux_take (base : ℕ) (xs : List ℕ) (m : ℕ) :
    offsetsAux G.K base (xs.take m) = (offsetsAux G.K base xs).take m := by
  induction xs generalizing base m with
  | nil => simp [offsetsAux]
  | cons x xs ih => cases m with
    | zero => simp [offsetsAux]
    | succ m => simp only [List.take_succ_cons, offsetsAux, ih]

theorem offsets_suffix (k : ℕ → ℤ) (i j : ℕ) :
    offsetsOf G.K (G.suffix k i j) = (G.offsets k j).take (j - i) :=
  G.aux_take _ _ _

private theorem valid_mono {l : ℕ} (hil : i ≤ l) (h : valid G.over (G.suffix k i j)) :
    valid G.over (G.suffix k l j) := by
  simp only [valid, List.all_eq_true, suffix, List.mem_cons] at h ⊢
  refine fun x hx ↦ h x (hx.imp_right fun hx ↦ ?_)
  rw [← min_eq_left (Nat.sub_le_sub_left hil j), ← List.take_take] at hx
  exact List.mem_of_mem_take hx

/-- First index of the longest block without overflow that ends at `j`. -/
def first (k : ℕ → ℤ) (j : ℕ) : ℕ :=
  Nat.find (p := fun i ↦ i = j ∨ valid G.over (G.suffix k i j)) ⟨j, Or.inl rfl⟩

theorem first_le (k : ℕ → ℤ) (j : ℕ) : G.first k j ≤ j := Nat.find_min' _ (Or.inl rfl)

private theorem valid_first (hij : G.first k j < j) :
    valid G.over (G.suffix k (G.first k j) j) :=
  (Nat.find_spec (p := fun i ↦ i = j ∨ valid G.over (G.suffix k i j)) ⟨j, Or.inl rfl⟩).resolve_left
    hij.ne

private theorem not_valid_of_lt (hi : i < G.first k j) : ¬ valid G.over (G.suffix k i j) :=
  fun h ↦ Nat.find_min _ hi (Or.inr h)

/-- Offsets of the longest block without overflow. -/
def block (k : ℕ → ℤ) (j : ℕ) : List ℕ := (G.offsets k j).take (j - G.first k j)

theorem block_spec (hk : MonotoneOn k (Set.Iio G.n)) (hj : j < G.n) :
    (G.block k j).length = j - G.first k j ∧ ∀ r < (G.block k j).length,
      ((G.block k j).getD r 0 : ℤ) = k j - k (j - (r + 1)) := by
  rcases (G.first_le k j).eq_or_lt with h | h
  · simp [block, h]
  · have hs := G.offsets_spec hk h hj (G.valid_first h)
    rw [offsets_suffix] at hs
    exact ⟨hs.1, hs.2.2⟩

private theorem block_sorted (hk : MonotoneOn k (Set.Iio G.n)) (hj : j < G.n) :
    (G.block k j).Pairwise (· ≤ ·) := by
  obtain ⟨_, hs⟩ := G.block_spec hk hj
  rw [List.pairwise_iff_getElem]
  intro u v hu hv huv
  have h₁ := hs u hu
  have h₂ := hs v hv
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, Option.getD_some] at h₁
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv, Option.getD_some] at h₂
  have hm := hk (show j - (v + 1) ∈ Set.Iio G.n from (Nat.sub_le _ _).trans_lt hj)
    (show j - (u + 1) ∈ Set.Iio G.n from (Nat.sub_le _ _).trans_lt hj) (by omega)
  omega

private theorem reverse_sum {α : Type*} [AddCommMonoid α] (f : ℕ → α) (i j : ℕ) :
    ∑ l ∈ Ico i j, f l = ∑ r ∈ range (j - i), f (j - (r + 1)) := by
  rw [sum_Ico_eq_sum_range, ← sum_range_reflect]
  refine sum_congr rfl fun r hr ↦ ?_
  rw [mem_range] at hr
  rw [show i + (j - i - 1 - r) = j - (r + 1) by omega]

/-- The prices of all intervals with last level `j` add up to a single price. -/
theorem sum_delta (a : ℕ) (hk : MonotoneOn k (Set.Iio G.n)) (hj : j < G.n) :
    ∑ i ∈ range j, (G.row a).prices.delta j (G.suffix k i j) =
      (G.row a).q.score j (G.block k j) := by
  have he (i : ℕ) : (G.row a).prices.delta j (G.suffix k i j) =
      if valid G.over (G.suffix k i j) then
        (G.row a).q.delta j ((G.offsets k j).take (j - i)) else 0 := by
    rw [← offsets_suffix]
    rfl
  rw [← sum_range_add_sum_Ico _ (G.first_le k j), sum_eq_zero fun i hi ↦ ?_, zero_add,
    ← Quadrature.sum_delta _ (G.block_sorted hk hj), (G.block_spec hk hj).1, reverse_sum]
  · refine sum_congr rfl fun r hr ↦ ?_
    rw [mem_range] at hr
    have hf := G.first_le k j
    rw [he, ite_eq_left (G.valid_mono (by omega) (G.valid_first (by omega))), block,
      List.take_take, min_eq_left (by omega), show j - (j - (r + 1)) = r + 1 by omega]
  · rw [he, ite_eq_right (G.not_valid_of_lt (mem_range.mp hi))]

/-- Observation indices in the window of the level `j`, measured on the common
translated observation lattice in signed integer units. -/
def sampleIndex (k : ℕ → ℤ) (j y : ℕ) : ℤ := k j * G.M + y - G.W

theorem sampleIndex_injective (k : ℕ → ℤ) (j : ℕ) :
    Function.Injective (G.sampleIndex k j) := by
  intro u v huv
  unfold sampleIndex at huv
  omega

/-- Lower mass of the level `l` at an observation index, zero outside its window. -/
def level (a : ℕ) (k : ℕ → ℤ) (z : ℤ) (l : ℕ) : ℕ :=
  if |z - k l * G.M| ≤ G.W then G.massLo a l (z - k l * G.M).natAbs else 0

private theorem wing_eq (a : ℕ) {z : ℤ} {l y : ℕ} (h : z - k l * G.M = (y : ℤ) - G.W) :
    (G.row a).q.wing l y = G.level a k z l := by
  have hi : (G.row a).q.index y 0 = (z - k l * G.M).natAbs := by
    change G.W - (y - G.M * 0) + (y - G.M * 0 - G.W) = _
    omega
  rw [Quadrature.wing, hi, level]
  change (if y ≤ 2 * G.W then G.massLo a l _ else 0) = _
  congr 1
  rw [h, abs_le, eq_iff_iff]
  omega

noncomputable section

/-- Location of a lattice level in physical units at an arbitrary origin. -/
def signal (r : ℝ) (k : ℕ → ℤ) (i : ℕ) : ℝ := r + (k i : ℝ) * G.h

private theorem signal_mono (H : G.Spec) (r : ℝ) (hk : MonotoneOn k (Set.Iio G.n)) :
    MonotoneOn (G.signal r k) (Set.Iio G.n) := by
  intro i hi j hj hij
  exact add_le_add_right (mul_le_mul_of_nonneg_right
    (by exact_mod_cast hk hi hj hij) H.h_pos.le) _

/-- A positive, even effective noise kernel and the sampling inequality
it satisfies on every finite observation lattice. At each observation any lower bound
on the loss of the levels inside the window is permitted. -/
structure DecoderBounds : Prop where
  pos : ∀ x, 0 < G.noise x
  neg : ∀ x, G.noise (-x) = G.noise x
  windows : ∀ {n : ℕ} {w s : ℕ → ℝ} {g : ℝ → ℝ} {A B : ℝ},
    (∀ i < n, 0 < w i) → Measurable g → 0 ≤ A → (∀ y, |g y| ≤ A * |y| + B) →
    0 < G.h / G.M → ∀ r : ℝ, ∀ Z : Finset ℤ, ∀ C : ℤ → ℝ,
    (∀ z ∈ Z, ∀ u, C z ≤ ∑ i ∈ range n with |r + z * (G.h / G.M) - s i| ≤ G.W * (G.h / G.M),
      w i * G.noise (r + z * (G.h / G.M) - s i) * (s i - u) ^ 2) →
    G.F * (G.h / G.M) * (∑ z ∈ Z, C z) ≤ ∑ i ∈ range n, w i * gaussianCondRisk g (s i)

/-- The elementary two-sided estimate with a uniform attenuation. -/
theorem gaussian_decoder (H : G.Spec) (h : G.rule = none) : G.DecoderBounds where
  pos x := by
    rw [noise, h]
    exact gaussianPDFReal_pos _ _ _ one_ne_zero
  neg x := by simp [noise, h, gaussianPDFReal]
  windows := by
    intro n w s g A B hw hg hA hb he r Z C hC
    simp only [noise, h] at hC
    simp only [F, h]
    exact sampling_bound hw hg hA hb he H.mesh_le r Z C hC

/-- The lower masses are dominated by the exact weights inside each window. -/
private theorem level_loss (H : G.Spec) (HD : G.DecoderBounds) (ha : a < 2) (r : ℝ)
    (k : ℕ → ℤ) (z : ℤ) (u : ℝ) :
    ∑ l ∈ range G.n, (G.level a k z l : ℝ) / G.P * (G.signal r k l - u) ^ 2 ≤
      ∑ l ∈ range G.n with |r + z * (G.h / G.M) - G.signal r k l| ≤ G.W * (G.h / G.M),
        G.prior a l * G.noise (r + z * (G.h / G.M) - G.signal r k l) *
          (G.signal r k l - u) ^ 2 := by
  have hm : 0 < (G.M : ℝ) := by exact_mod_cast H.M_pos
  have he : 0 < G.h / G.M := div_pos H.h_pos hm
  rw [sum_filter]
  refine sum_le_sum fun l hl ↦ ?_
  have hd : |r + z * (G.h / G.M) - G.signal r k l| =
      ((z - k l * G.M).natAbs : ℝ) * (G.h / G.M) := by
    rw [Nat.cast_natAbs, Int.cast_abs, ← abs_of_pos he, ← abs_mul, abs_of_pos he, signal]
    congr 1
    push_cast
    field_simp
    ring
  have hn := Int.abs_eq_natAbs (z - k l * G.M)
  have hi : |r + z * (G.h / G.M) - G.signal r k l| ≤ G.W * (G.h / G.M) ↔
      |z - k l * G.M| ≤ G.W := by
    rw [hd, mul_le_mul_iff_of_pos_right he, Nat.cast_le]
    omega
  by_cases h : |z - k l * G.M| ≤ G.W
  · rw [ite_eq_left (hi.mpr h), level, ite_eq_left h]
    exact mul_le_mul_of_nonneg_right
      (H.mass_abs_spec ha (mem_range.mp hl) (by omega) HD.neg hd).1 (sq_nonneg _)
  · rw [ite_eq_right (mt hi.mp h), level, ite_eq_right h, Nat.cast_zero, zero_div, zero_mul]

/-- At one observation the integer price, rescaled to physical units, never exceeds
the variance that the level `j` adds to its block at the lower masses. -/
private theorem gain_le (H : G.Spec) (a : ℕ) (r : ℝ) (hk : MonotoneOn k (Set.Iio G.n))
    (hj : j < G.n) (y : ℕ) :
    G.h ^ 2 / (256 * G.P) * (G.row a).q.gain j (G.block k j) y ≤
      recent (fun l ↦ (G.level a k (G.sampleIndex k j y) l : ℝ) / G.P) (G.signal r k)
        (G.first k j) j := by
  obtain ⟨hl, ho⟩ := G.block_spec hk hj
  let z := G.sampleIndex k j y
  let o := G.block k j
  let c := (G.row a).q.wing j y
  let m := (G.row a).q.mass j o y
  let t := (G.row a).q.moment j o y
  have hp : 0 < (G.P : ℝ) := by exact_mod_cast H.P_pos
  have hw (u : ℕ) (hu : u < o.length) :
      (G.row a).q.wing (j - (u + 1)) (y + G.M * o.getD u 0) =
        G.level a k z (j - (u + 1)) := by
    refine G.wing_eq a ?_
    dsimp only [z, sampleIndex]
    push_cast
    rw [ho u hu]
    ring
  have hc : (G.level a k z j : ℝ) = c := by
    rw [← G.wing_eq a (l := j) (y := y) (by dsimp only [z, sampleIndex]; ring)]
  have hm : ∑ l ∈ Ico (G.first k j) j, (G.level a k z l : ℝ) / G.P = m / G.P := by
    rw [reverse_sum, ← hl, ← sum_div, ← Nat.cast_sum]
    congr 2
    exact (sum_congr rfl fun u hu ↦ (hw u (mem_range.mp hu)).symm).trans
      ((G.row a).q.mass_eq j o y).symm
  have ht : ∑ l ∈ Ico (G.first k j) j, (G.level a k z l : ℝ) / G.P *
      (G.signal r k j - G.signal r k l) = G.h * t / (16 * G.P) := by
    have he : t = ∑ u ∈ range o.length, 16 * o.getD u 0 * G.level a k z (j - (u + 1)) :=
      ((G.row a).q.moment_eq j o y).trans
        (sum_congr rfl fun u hu ↦ congrArg _ (hw u (mem_range.mp hu)))
    rw [reverse_sum, ← hl, he, Nat.cast_sum, mul_sum, sum_div]
    refine sum_congr rfl fun u hu ↦ ?_
    have hd : (o.getD u 0 : ℝ) = (k j : ℝ) - k (j - (u + 1)) := by
      exact_mod_cast ho u (mem_range.mp hu)
    push_cast
    rw [hd, signal, signal]
    field_simp
    ring
  have hg : ((G.row a).q.gain j o y : ℝ) ≤ c * (t * t) / (m * (m + c)) := by
    have := Nat.cast_div_le (α := ℝ) (m := c * (t * t)) (n := m * (m + c))
    push_cast at this
    exact this
  refine (mul_le_mul_of_nonneg_left hg (by positivity)).trans_eq ?_
  unfold recent
  rw [hm, ht]
  change _ = (G.level a k z j : ℝ) / G.P * _ / (_ * (_ + (G.level a k z j : ℝ) / G.P))
  rw [hc]
  rcases (Nat.cast_nonneg (α := ℝ) m).eq_or_lt with h | h
  · simp [← h]
  have hs : 0 < (m : ℝ) + c := by positivity
  field_simp
  ring

private theorem score_scale (H : G.Spec) (a j : ℕ) (o : List ℕ) :
    G.S * G.F / G.P * (G.row a).q.score j o ≤ G.F * (G.h / G.M) *
      ∑ y ∈ range (2 * G.W + 1), G.h ^ 2 / (256 * G.P) * (G.row a).q.gain j o y := by
  let u := ∑ y ∈ range (2 * G.W + 1), (G.row a).q.gain j o y
  have hm := H.M_pos
  have hp := H.P_pos
  have hn : ((G.row a).q.score j o : ℝ) ≤ (u : ℝ) / ↑(32000 * G.M : ℕ) := Nat.cast_div_le
  have hF := H.F_pos
  have hS := H.S_pos
  refine le_trans (mul_le_mul_of_nonneg_left hn (by positivity)) ?_
  rw [← mul_sum, ← Nat.cast_sum]
  change _ ≤ G.F * (G.h / G.M) * (G.h ^ 2 / (256 * G.P) * u)
  rw [S, Nat.cast_mul, Nat.cast_ofNat]
  exact le_of_eq (by ring)

/-- The decoder risk pays for every charged interval of the integer price,
at any common lattice origin. -/
theorem lattice_decoder (H : G.Spec) (HD : G.DecoderBounds) (ha : a < 2) (r : ℝ)
    (hk : MonotoneOn k (Set.Iio G.n)) {g : ℝ → ℝ} {A B : ℝ}
    (hg : Measurable g) (hA : 0 ≤ A) (hb : ∀ y, |g y| ≤ A * |y| + B) :
    G.S * G.F / G.P *
        (∑ j ∈ range G.n, ∑ i ∈ range j, ((G.row a).prices.delta j (G.suffix k i j) : ℝ)) ≤
      ∑ i ∈ range G.n, G.prior a i * gaussianCondRisk g (G.signal r k i) := by
  have he : 0 < G.h / G.M := div_pos H.h_pos (by exact_mod_cast H.M_pos)
  let v := fun (z : ℤ) l ↦ (G.level a k z l : ℝ) / G.P
  have hv (z : ℤ) (l : ℕ) : 0 ≤ v z l := by positivity
  let Z := (range G.n).biUnion fun j ↦ (range (2 * G.W + 1)).image (G.sampleIndex k j)
  let C := fun z ↦ ∑ j ∈ range G.n, recent (v z) (G.signal r k) (G.first k j) j
  refine le_trans ?_ (HD.windows (fun i hi ↦ H.prior_pos ha hi) hg hA hb he r Z C
    fun z _ u ↦ (sum_recent_le (fun l _ ↦ hv z l) (G.signal_mono H r hk) (G.first_le k) u).trans
      (G.level_loss H HD ha r k z u))
  rw [sum_comm (s := Z), mul_sum, mul_sum]
  refine sum_le_sum fun j hj ↦ ?_
  rw [← Nat.cast_sum, G.sum_delta a hk (mem_range.mp hj)]
  refine (G.score_scale H a j _).trans (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg H.F_pos.le he.le))
  calc
    _ ≤ ∑ y ∈ range (2 * G.W + 1),
        recent (v (G.sampleIndex k j y)) (G.signal r k) (G.first k j) j :=
      sum_le_sum fun y _ ↦ G.gain_le H a r hk (mem_range.mp hj) y
    _ = ∑ z ∈ (range (2 * G.W + 1)).image (G.sampleIndex k j),
        recent (v z) (G.signal r k) (G.first k j) j :=
      (sum_image (f := fun z ↦ recent (v z) (G.signal r k) (G.first k j) j)
        (G.sampleIndex_injective k j).injOn).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (subset_biUnion_of_mem (fun j ↦ (range (2 * G.W + 1)).image (G.sampleIndex k j)) hj)
      fun z _ _ ↦ recent_nonneg (fun l _ ↦ hv z l) _

/-- Comparison on every ordered lattice row, prior to applying the integer
certificate. -/
theorem lattice_cost (H : G.Spec) (HD : G.DecoderBounds) (ha : a < 2) (z : ℝ)
    (hk : MonotoneOn k (Set.Iio G.n))
    {g : ℝ → ℝ} {A B : ℝ} (hg : Measurable g) (hA : 0 ≤ A) (hb : ∀ y, |g y| ≤ A * |y| + B) :
    G.S * G.F / G.P * (↑(∑ j ∈ range G.n,
      (G.row a).prices.price j (G.history k j) (G.symbol k j)) : ℝ) ≤
      ∑ i ∈ range G.n, G.prior a i *
        (G.c * (G.signal (G.b * (G.x 0 + z)) k i - G.b * (G.x i + z)) ^ 2 +
          gaussianCondRisk g (G.signal (G.b * (G.x 0 + z)) k i)) := by
  have hp : 0 ≤ G.S * G.F / G.P :=
    div_nonneg (mul_nonneg H.S_pos.le H.F_pos.le) (Nat.cast_nonneg _)
  have hh := sum_le_sum (s := range G.n) (fun j _ ↦ G.price_le a k j)
  refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh) hp) ?_
  simp only [Nat.cast_sum, Nat.cast_add]
  conv_rhs => enter [2, i]; rw [mul_add]
  rw [sum_add_distrib, sum_add_distrib, mul_add, mul_sum]
  exact add_le_add (sum_le_sum fun i hi ↦ G.symbol_control_le H ha (mem_range.mp hi) z k)
    (G.lattice_decoder H HD ha (G.b * (G.x 0 + z)) hk hg hA hb)

/-- An integer lower bound on all complete runs gives a real lower bound
uniformly over translations, ordered lattice levels and admissible decoders. -/
theorem row_bound (H : G.Spec) (HD : G.DecoderBounds) (ha : a < 2)
    (hint : ∀ v, (G.row a).prices.chain.Run 0 [] v → G.T a ≤ v)
    (z : ℝ) (k : ℕ → ℤ) (hk : MonotoneOn k (Set.Iio G.n))
    (g : ℝ → ℝ) (A B : ℝ) (hg : Measurable g) (hA : 0 ≤ A)
    (hl : ∀ y, |g y| ≤ A * |y| + B) :
    G.S * G.F / G.P * G.T a ≤ ∑ i ∈ range G.n, G.prior a i *
      (G.c * ((G.b * (G.x 0 + z) + (k i : ℝ) * G.h) - G.b * (G.x i + z)) ^ 2 +
        gaussianCondRisk g (G.b * (G.x 0 + z) + (k i : ℝ) * G.h)) := by
  have hp : 0 ≤ G.S * G.F / G.P :=
    div_nonneg (mul_nonneg H.S_pos.le H.F_pos.le) (Nat.cast_nonneg _)
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hint _ (G.lattice_run a hk))) hp).trans
    (G.lattice_cost H HD ha z hk hg hA hl)

end

end Frontier.Benchmark.Generic.Grid
