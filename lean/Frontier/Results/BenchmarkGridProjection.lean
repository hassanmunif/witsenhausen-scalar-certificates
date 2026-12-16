/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.BenchmarkGrid
public import Frontier.Results.BenchmarkChargeBound
public import Frontier.Results.BenchmarkSampling

/-!
# Projection of a translated lattice row

The displacement alphabet retains all offsets in finite blocks and charges
only the first omitted displacement on overflow. A common translation of
all levels and source knots preserves control costs. On this same translated
grid, the Gaussian sampling bound funds all charged intervals together.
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

/-- Observation indices for a finite block, measured on the common translated
observation lattice in signed integer units. -/
def sampleIndex (k : ℕ → ℤ) (i _j y : ℕ) : ℤ := k i * G.M + y - G.W

theorem sampleIndex_injective (k : ℕ → ℤ) (i j : ℕ) :
    Function.Injective (G.sampleIndex k i j) := by
  intro u v huv
  unfold sampleIndex at huv
  omega

/-- The window is empty if the block contains an overflow symbol. -/
def sampleWindow (k : ℕ → ℤ) (i j : ℕ) : Finset ℕ :=
  if valid G.over (G.suffix k i j) then
    Ico (G.M * Quadrature.span (offsetsOf G.K (G.suffix k i j))) (2 * G.W + 1)
  else ∅

noncomputable section

/-- Location of a lattice level in physical units at an arbitrary origin. -/
def signal (r : ℝ) (k : ℕ → ℤ) (i : ℕ) : ℝ := r + (k i : ℝ) * G.h

/-- Physical location of a retained observation. -/
def samplePoint (r : ℝ) (k : ℕ → ℤ) (i j y : ℕ) : ℝ :=
  r + (G.sampleIndex k i j y : ℝ) * (G.h / G.M)

/-- Rescale the directed integer estimate at a sample. -/
def sampleCost (a : ℕ) (k : ℕ → ℤ) (i j y : ℕ) : ℝ :=
  G.h ^ 2 / G.P * (G.row a).q.sample j (offsetsOf G.K (G.suffix k i j)) y

private theorem signal_mono (H : G.Spec) (r : ℝ) (hk : MonotoneOn k (Set.Iio G.n)) :
    MonotoneOn (G.signal r k) (Set.Iio G.n) := by
  intro i hi j hj hij
  exact add_le_add_right (mul_le_mul_of_nonneg_right
    (by exact_mod_cast hk hi hj hij) H.h_pos.le) _

private theorem signal_sub (r : ℝ) {l : ℕ} (hl : (l : ℤ) = k j - k i) :
    G.signal r k j - G.signal r k i = l * G.h := by
  have he : (l : ℝ) = (k j : ℝ) - k i := by exact_mod_cast hl
  rw [he, signal, signal]
  ring

private theorem sample_sub (H : G.Spec) (r : ℝ) (k : ℕ → ℤ) (i j y : ℕ) :
    G.samplePoint r k i j y - G.signal r k i = ((y : ℝ) - G.W) * (G.h / G.M) := by
  have hm := H.M_pos
  unfold samplePoint signal sampleIndex
  push_cast
  field_simp
  ring

private theorem sample_distance (H : G.Spec) {r : ℝ} {l y z : ℕ}
    (hz : G.signal r k l - G.signal r k i = z * G.h) (hy : G.M * z ≤ y) :
    |G.samplePoint r k i j y - G.signal r k l| =
      (Inputs.gap G.W (y - G.M * z) : ℝ) * (G.h / G.M) := by
  rw [← H.sample_abs hy, ← G.sample_sub H r k i j y, ← hz, sub_sub_sub_cancel_right]

/-- A positive, even effective noise kernel and the sampling inequality
it satisfies on every finite observation lattice. -/
structure DecoderBounds : Prop where
  pos : ∀ x, 0 < G.noise x
  neg : ∀ x, G.noise (-x) = G.noise x
  windows : ∀ {n : ℕ} {w s : ℕ → ℝ} {g : ℝ → ℝ} {A B : ℝ},
    (∀ i < n, 0 < w i) → MonotoneOn s (Set.Iio n) →
    Measurable g → 0 ≤ A → (∀ y, |g y| ≤ A * |y| + B) →
    0 < G.h / G.M → ∀ r : ℝ, ∀ U : ℕ → ℕ → Finset ℕ,
    ∀ idx : ℕ → ℕ → ℕ → ℤ, ∀ f : ℕ → ℕ → ℕ → ℝ,
    (∀ i j, Function.Injective (idx i j)) →
    (∀ j < n, ∀ i < j, ∀ t ∈ U i j,
      (∀ k, i ≤ k → k ≤ j → |r + idx i j t * (G.h / G.M) - s k| ≤ G.W * (G.h / G.M)) ∧
        f i j t ≤ increment
          (fun k ↦ w k * G.noise (r + idx i j t * (G.h / G.M) - s k)) s i j) →
    G.F * (G.h / G.M) * (∑ j ∈ range n, ∑ i ∈ range j, ∑ t ∈ U i j, f i j t) ≤
      ∑ i ∈ range n, w i * gaussianCondRisk g (s i)

/-- The elementary two-sided estimate with a uniform attenuation. -/
theorem gaussian_decoder (H : G.Spec) (h : G.rule = none) : G.DecoderBounds where
  pos x := by
    rw [noise, h]
    exact gaussianPDFReal_pos _ _ _ one_ne_zero
  neg x := by simp [noise, h, gaussianPDFReal]
  windows := by
    intro n w s g A B hw hs hg hA hb he r U idx f hinj hf
    simp only [noise, h] at hf
    simp only [F, h]
    exact sampling_windows hw hs hg hA hb he H.mesh_le r U idx f hinj hf

private theorem exact_sample (H : G.Spec) (HD : G.DecoderBounds) (ha : a < 2) (r : ℝ)
    (hk : MonotoneOn k (Set.Iio G.n))
    (hj : j < G.n) (hij : i < j) {y : ℕ} (hy : y ∈ G.sampleWindow k i j) :
    (∀ l, i ≤ l → l ≤ j →
      |G.samplePoint r k i j y - G.signal r k l| ≤ G.W * (G.h / G.M)) ∧
      G.sampleCost a k i j y ≤
        increment (fun l ↦ G.prior a l * G.noise (G.samplePoint r k i j y - G.signal r k l))
          (G.signal r k) i j := by
  let o := offsetsOf G.K (G.suffix k i j)
  have hv : valid G.over (G.suffix k i j) := by
    by_contra hv
    simp [sampleWindow, hv] at hy
  rw [sampleWindow, ite_eq_left hv, mem_Ico] at hy
  obtain ⟨hl, hw, hback⟩ := G.offsets_spec hk hij hj hv
  have hwid : G.signal r k j - G.signal r k i = Quadrature.span o * G.h := G.signal_sub r hw
  have hs := G.signal_mono H r hk
  have hd {l z : ℕ} (hlj : l ≤ j) (hz : G.signal r k l - G.signal r k i = z * G.h) :
      |G.samplePoint r k i j y - G.signal r k l| =
        (Inputs.gap G.W (y - G.M * z) : ℝ) * (G.h / G.M) := by
    have hle : (z : ℝ) * G.h ≤ (Quadrature.span o : ℝ) * G.h := by
      rw [← hz, ← hwid]
      gcongr
      exact hs (hlj.trans_lt hj) hj hlj
    have hz' : z ≤ Quadrature.span o := by exact_mod_cast le_of_mul_le_mul_right hle H.h_pos
    exact G.sample_distance H hz ((Nat.mul_le_mul_left G.M hz').trans hy.1)
  have hidx (z : ℕ) : Inputs.gap G.W (y - G.M * z) ≤ G.W := sample_index_le (by omega)
  constructor
  · intro l hil hlj
    have hki : k i ≤ k l := hk (hij.trans hj) (hlj.trans_lt hj) hil
    let z := (k l - k i).toNat
    have hz : (z : ℤ) = k l - k i := Int.toNat_of_nonneg (sub_nonneg.mpr hki)
    rw [hd hlj (G.signal_sub r hz)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hidx z)
      (div_nonneg H.h_pos.le (Nat.cast_nonneg _))
  · let w := fun l ↦ G.prior a l * G.noise (G.samplePoint r k i j y - G.signal r k l)
    have hw' (l : ℕ) (hl' : l < G.n) : 0 < w l :=
      mul_pos (H.prior_pos ha hl') (HD.pos _)
    have hc : Quadrature.Window (G.row a).q w (G.signal r k) G.P G.h i j y o := by
      refine ⟨hl, hij, hwid, fun u hu ↦ G.signal_sub r (hback u hu), ?_⟩
      intro l _ hlj z hz
      have hln := hlj.trans_lt hj
      exact ⟨H.mass_lower ha hln (hidx z), H.mass_abs_spec ha hln (hidx z) HD.neg (hd hlj hz)⟩
    exact hc.sample_le hw' hs hj H.h_pos (by exact_mod_cast H.P_pos)

private theorem delta_scale (H : G.Spec) (a j : ℕ) (o : List ℕ) :
    G.S * G.F / G.P * (G.row a).q.delta j o ≤ G.F * (G.h / G.M) *
      ∑ y ∈ Ico (G.M * Quadrature.span o) (2 * G.W + 1),
        G.h ^ 2 / G.P * (G.row a).q.sample j o y := by
  let u := ∑ y ∈ Ico (G.M * Quadrature.span o) (2 * G.W + 1), (G.row a).q.sample j o y
  have hm := H.M_pos
  have hp := H.P_pos
  have hn : (↑((G.row a).q.delta j o) : ℝ) ≤ (u : ℝ) / ↑(125 * G.M : ℕ) := by
    rw [le_div_iff₀ (by positivity : 0 < (↑(125 * G.M : ℕ) : ℝ)), Quadrature.delta_eq]
    change (↑(u / (125 * G.M) : ℕ) : ℝ) * _ ≤ _
    exact_mod_cast Nat.div_mul_le_self u (125 * G.M)
  have hF := H.F_pos
  have hS := H.S_pos
  refine le_trans (mul_le_mul_of_nonneg_left hn (by positivity)) ?_
  rw [← mul_sum, ← Nat.cast_sum]
  change _ ≤ G.F * (G.h / G.M) * (G.h ^ 2 / G.P * u)
  rw [S, Nat.cast_mul, Nat.cast_ofNat]
  exact le_of_eq (by ring)

private theorem block_scale (H : G.Spec) (a : ℕ) (k : ℕ → ℤ) (i j : ℕ) :
    G.S * G.F / G.P * (G.row a).prices.delta j (G.suffix k i j) ≤ G.F * (G.h / G.M) *
      ∑ y ∈ G.sampleWindow k i j, G.sampleCost a k i j y := by
  change G.S * G.F / G.P *
    (↑(if valid G.over (G.suffix k i j) then
      (G.row a).q.delta j (offsetsOf G.K (G.suffix k i j)) else 0) : ℝ) ≤ _
  by_cases hv : valid G.over (G.suffix k i j)
  · rw [ite_eq_left hv, sampleWindow, ite_eq_left hv]
    exact G.delta_scale H a j (offsetsOf G.K (G.suffix k i j))
  · simp [sampleWindow, hv]

/-- The decoder risk pays for every charged interval of the integer price,
at any common lattice origin. -/
theorem lattice_decoder (H : G.Spec) (HD : G.DecoderBounds) (ha : a < 2) (r : ℝ)
    (hk : MonotoneOn k (Set.Iio G.n)) {g : ℝ → ℝ} {A B : ℝ}
    (hg : Measurable g) (hA : 0 ≤ A) (hb : ∀ y, |g y| ≤ A * |y| + B) :
    G.S * G.F / G.P *
        (∑ j ∈ range G.n, ∑ i ∈ range j, ((G.row a).prices.delta j (G.suffix k i j) : ℝ)) ≤
      ∑ i ∈ range G.n, G.prior a i * gaussianCondRisk g (G.signal r k i) := by
  have hp (i : ℕ) (hi : i < G.n) : 0 < G.prior a i := H.prior_pos ha hi
  have he : 0 < G.h / G.M := div_pos H.h_pos (by exact_mod_cast H.M_pos)
  refine le_trans ?_ (HD.windows hp (G.signal_mono H r hk) hg hA hb he r
    (G.sampleWindow k) (G.sampleIndex k) (G.sampleCost a k)
    (G.sampleIndex_injective k) fun j hj i hij _ hy ↦ G.exact_sample H HD ha r hk hj hij hy)
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun j _ ↦ ?_
  rw [mul_sum, mul_sum]
  exact sum_le_sum fun i _ ↦ G.block_scale H _ _ _ _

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
