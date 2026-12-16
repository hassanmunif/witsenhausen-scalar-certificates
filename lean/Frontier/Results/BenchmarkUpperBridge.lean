/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.BenchmarkUpperFormula
import control_lean.Witsenhausen.UpperBounds
import control_lean.Witsenhausen.Variational

/-!
# An upper bound from an odd step encoder and an odd affine-by-parts decoder

A finite partition of the positive half-line extends by odd reflection.
The last piece extends to infinity. Exact Gaussian moments give the
two finite expressions for the chosen policy, including all tails.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Witsenhausen Finset

namespace Frontier.Benchmark.Upper

noncomputable section

variable {n m i : ℕ} {x y : ℕ → ℝ} {z : ℝ}

private theorem cell_measurable (n : ℕ) (x : ℕ → ℝ) (i : ℕ) : MeasurableSet (cell n x i) := by
  unfold cell
  split_ifs
  · exact measurableSet_Ioc
  · exact measurableSet_Ioi

private theorem cell_spec (hx : MonotoneOn x (Set.Iio n)) (_hi : i < n) :
    z ∈ cell n x i ↔ x i < z ∧ ∀ j < n, i < j → z ≤ x j := by
  unfold cell
  by_cases h : i + 1 < n
  · rw [ite_eq_left h, Set.mem_Ioc]
    exact ⟨fun hp ↦ ⟨hp.1, fun j hj hij ↦ hp.2.trans (hx h hj hij)⟩,
      fun hp ↦ ⟨hp.1, hp.2 _ h (Nat.lt_succ_self i)⟩⟩
  · rw [ite_eq_right h, Set.mem_Ioi]
    exact ⟨fun hp ↦ ⟨hp, fun _ hj hij ↦ by omega⟩, fun hp ↦ hp.1⟩

private theorem cell_union (hn : 0 < n) (hx : MonotoneOn x (Set.Iio n)) :
    (⋃ i ∈ range n, cell n x i) = Set.Ioi (x 0) := by
  ext z
  constructor
  · intro hz
    obtain ⟨i, hi, h⟩ := Set.mem_iUnion₂.mp hz
    have hi' := mem_range.mp hi
    exact (hx hn hi' (Nat.zero_le i)).trans_lt ((cell_spec hx hi').mp h).1
  · intro hz
    let p := (range n).filter fun i ↦ x i < z
    have hp : p.Nonempty := ⟨0, mem_filter.mpr ⟨mem_range.mpr hn, hz⟩⟩
    let i := p.max' hp
    obtain ⟨hi, hix⟩ := mem_filter.mp (p.max'_mem hp)
    refine Set.mem_iUnion₂.mpr ⟨i, hi, (cell_spec hx (mem_range.mp hi)).mpr ⟨hix, ?_⟩⟩
    intro j hj hij
    by_contra! h
    exact hij.not_ge (p.le_max' j (mem_filter.mpr ⟨mem_range.mpr hj, h⟩))

private theorem cell_disjoint (hx : MonotoneOn x (Set.Iio n)) :
    Set.PairwiseDisjoint (↑(range n)) (cell n x) := by
  intro i hi j hj hne
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  refine Set.disjoint_left.mpr fun z hz hz' ↦ ?_
  have h := (cell_spec hx hi').mp hz
  have h' := (cell_spec hx hj').mp hz'
  rcases lt_or_gt_of_ne hne with e | e
  · exact h'.1.not_ge (h.2 _ hj' e)
  · exact h.1.not_ge (h'.2 _ hi' e)

private theorem cell_sum {μ : Measure ℝ} {f : ℝ → ℝ} (hf : Integrable f μ)
    (hn : 0 < n) (hx : MonotoneOn x (Set.Iio n)) :
    (∫ z in Set.Ioi (x 0), f z ∂μ) = ∑ i ∈ range n, ∫ z in cell n x i, f z ∂μ := by
  rw [← cell_union hn hx]
  exact integral_biUnion_finset (range n) (fun i _ ↦ cell_measurable n x i)
    (cell_disjoint hx) (fun _ _ ↦ hf.integrableOn)

/-- On positive arguments, use the function on the unique occupied cell. -/
def positive (n : ℕ) (x : ℕ → ℝ) (F : ℕ → ℝ → ℝ) (z : ℝ) : ℝ :=
  ∑ i ∈ range n, (cell n x i).indicator (F i) z

/-- Odd extension of a function specified on the positive half-line. -/
def oddPiece (n : ℕ) (x : ℕ → ℝ) (F : ℕ → ℝ → ℝ) (z : ℝ) : ℝ :=
  positive n x F z - positive n x F (-z)

private theorem oddPiece_neg (n : ℕ) (x : ℕ → ℝ) (F : ℕ → ℝ → ℝ) (z : ℝ) :
    oddPiece n x F (-z) = -oddPiece n x F z := by
  simp only [oddPiece, neg_neg, neg_sub]

private theorem oddPiece_measurable (n : ℕ) (x : ℕ → ℝ) {F : ℕ → ℝ → ℝ}
    (hF : ∀ i, Measurable (F i)) : Measurable (oddPiece n x F) := by
  have h (t : Finset ℕ) :
      Measurable fun z ↦ ∑ i ∈ t, (cell n x i).indicator (F i) z := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      simp only [sum_insert hi]
      exact ((hF i).indicator (cell_measurable n x i)).add ih
  have hp : Measurable (positive n x F) := h _
  exact hp.sub (hp.comp measurable_neg)

private theorem oddPiece_eq (hx : MonotoneOn x (Set.Iio n)) (h0 : x 0 = 0)
    (F : ℕ → ℝ → ℝ) (hi : i < n) (hz : z ∈ cell n x i) :
    oddPiece n x F z = F i z := by
  have hpos : 0 < z := by
    rw [← h0]
    exact (hx (Nat.zero_lt_of_lt hi) hi (Nat.zero_le i)).trans_lt ((cell_spec hx hi).mp hz).1
  have hp : positive n x F z = F i z := by
    rw [positive, sum_eq_single_of_mem i (mem_range.mpr hi), Set.indicator_of_mem hz]
    intro j hj hji
    refine Set.indicator_of_notMem ?_ _
    exact fun h ↦ Set.disjoint_left.mp
      (cell_disjoint hx hj (mem_range.mpr hi) hji) h hz
  have hm : positive n x F (-z) = 0 := by
    refine sum_eq_zero fun j hj ↦ Set.indicator_of_notMem ?_ _
    intro h
    have hh := (hx (Nat.zero_lt_of_lt hi) (mem_range.mp hj) (Nat.zero_le j)).trans_lt
      ((cell_spec hx (mem_range.mp hj)).mp h).1
    linarith
  rw [oddPiece, hp, hm, sub_zero]

private theorem oddPiece_cases (hn : 0 < n) (hx : MonotoneOn x (Set.Iio n))
    (h0 : x 0 = 0) (F : ℕ → ℝ → ℝ) (z : ℝ) :
    oddPiece n x F z = 0 ∨
    (∃ i < n, oddPiece n x F z = F i z) ∨ (∃ i < n, oddPiece n x F z = -F i (-z)) := by
  have hp (w : ℝ) (hw : 0 < w) : ∃ i < n, oddPiece n x F w = F i w := by
    have hu : w ∈ ⋃ i ∈ range n, cell n x i := by
      rw [cell_union hn hx, h0]
      exact hw
    obtain ⟨i, hi, h⟩ := Set.mem_iUnion₂.mp hu
    exact ⟨i, mem_range.mp hi, oddPiece_eq hx h0 F (mem_range.mp hi) h⟩
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · obtain ⟨i, hi, he⟩ := hp (-z) (neg_pos.mpr hz)
    exact Or.inr (Or.inr ⟨i, hi, by rw [← he, oddPiece_neg, neg_neg]⟩)
  · left
    simp [oddPiece]
  · exact Or.inr (Or.inl (hp _ hz))

/-- Signal sent by the first controller. Its action is this value minus the source. -/
def signal (n : ℕ) (x s : ℕ → ℝ) : ℝ → ℝ := oddPiece n x (fun i _ ↦ s i)

/-- Value of one affine piece at the observation. -/
def line (y u v : ℕ → ℝ) (i : ℕ) (z : ℝ) : ℝ := v i * z + (u i - v i * y i)

/-- Odd second controller with affine pieces on the positive half-line. -/
def decoder (m : ℕ) (y u v : ℕ → ℝ) : ℝ → ℝ := oddPiece m y (line y u v)

private theorem signal_bound (hn : 0 < n) (hx : MonotoneOn x (Set.Iio n))
    (h0 : x 0 = 0) (s : ℕ → ℝ) (H : ℝ → ℝ) :
    ∃ B, ∀ z, |H (signal n x s z)| ≤ B := by
  let f (i : ℕ) := |H (s i)| + |H (-s i)|
  have hf (i : ℕ) (_ : i ∈ range n) : 0 ≤ f i := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have he (i : ℕ) (hi : i < n) : f i ≤ |H 0| + ∑ j ∈ range n, f j :=
    (single_le_sum hf (mem_range.mpr hi)).trans (le_add_of_nonneg_left (abs_nonneg _))
  refine ⟨|H 0| + ∑ j ∈ range n, f j, fun z ↦ ?_⟩
  unfold signal
  rcases oddPiece_cases hn hx h0 (fun i _ ↦ s i) z with h | ⟨i, hi, h⟩ | ⟨i, hi, h⟩
  · rw [h]
    exact le_add_of_nonneg_right (sum_nonneg hf)
  · rw [h]
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans (he i hi)
  · rw [h]
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans (he i hi)

private theorem decoder_bound (hm : 0 < m) (hy : MonotoneOn y (Set.Iio m))
    (h0 : y 0 = 0) (u v : ℕ → ℝ) :
    ∃ A B, 0 ≤ A ∧ ∀ z, |decoder m y u v z| ≤ A * |z| + B := by
  let A := ∑ i ∈ range m, |v i|
  let B := ∑ i ∈ range m, |u i - v i * y i|
  have hA : 0 ≤ A := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hB : 0 ≤ B := sum_nonneg fun _ _ ↦ abs_nonneg _
  have he (i : ℕ) (hi : i < m) (z : ℝ) : |line y u v i z| ≤ A * |z| + B := by
    have ha : |v i| ≤ A :=
      single_le_sum (f := fun l ↦ |v l|) (fun _ _ ↦ abs_nonneg _) (mem_range.mpr hi)
    have hb : |u i - v i * y i| ≤ B :=
      single_le_sum (f := fun l ↦ |u l - v l * y l|) (fun _ _ ↦ abs_nonneg _) (mem_range.mpr hi)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right ha (abs_nonneg _)) hb
  refine ⟨A, B, hA, fun z ↦ ?_⟩
  unfold decoder
  rcases oddPiece_cases hm hy h0 (line y u v) z with h | ⟨i, hi, h⟩ | ⟨i, hi, h⟩
  · rw [h, abs_zero]
    exact add_nonneg (mul_nonneg hA (abs_nonneg _)) hB
  · rw [h]
    exact he i hi z
  · rw [h, abs_neg]
    simpa only [abs_neg] using he i hi (-z)

private def halfRisk (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ z in Set.Ioi (-s), (s - g (s + z)) ^ 2 ∂gaussianReal 0 1

private theorem risk_split {g : ℝ → ℝ} (hg : Measurable g)
    (ho : ∀ t, g (-t) = -g t) {A B : ℝ} (hA : 0 ≤ A) (hl : ∀ t, |g t| ≤ A * |t| + B)
    (s : ℝ) : gaussianCondRisk g s = halfRisk g s + halfRisk g (-s) := by
  let μ := gaussianReal 0 1
  let L (z : ℝ) := (s - g (s + z)) ^ 2
  have hint : Integrable L μ := integrable_sq_sub_comp_add_of_linear_bound hg hA hl s
  have hcmp : (∫ z in (Set.Ioi (-s))ᶜ, L z ∂μ) = halfRisk g (-s) := by
    have hnull : μ {-s} = 0 := by
      have : NullSingletonClass μ := nullSingletonClass_gaussianReal one_ne_zero
      exact measure_singleton _
    have hae : Set.Iio (-s) =ᵐ[μ] Set.Iic (-s) := by
      have hdiff : Set.Iic (-s) \ Set.Iio (-s) = {-s} := by
        ext t
        simp
      have hsub : Set.Iio (-s) ⊆ Set.Iic (-s) := Set.Iio_subset_Iic_self
      rw [MeasureTheory.ae_eq_set]
      refine ⟨by simp [Set.sdiff_eq_empty.mpr hsub], ?_⟩
      rw [hdiff, hnull]
    have hmap : μ.map (fun z : ℝ ↦ -z) = μ := by simp [μ, gaussianReal_map_neg]
    have hm : AEStronglyMeasurable ((Set.Iio (-s)).indicator L)
        (μ.map (fun z : ℝ ↦ -z)) := by
      rw [hmap]
      exact (hint.indicator measurableSet_Iio).aestronglyMeasurable
    rw [Set.compl_Ioi, Measure.restrict_congr_set hae.symm, ← integral_indicator measurableSet_Iio]
    conv_lhs => rw [← hmap]
    rw [integral_map (by fun_prop) hm, halfRisk, neg_neg, ← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards with z
    have he : L (-z) = (-s - g (-s + z)) ^ 2 := by
      unfold L
      rw [show -s + z = -(s + -z) by ring, ho]
      ring
    simp only [Set.indicator, Set.mem_Iio, Set.mem_Ioi, neg_lt_neg_iff, he]
  change (∫ z, L z ∂μ) = _
  rw [← integral_add_compl (s := Set.Ioi (-s)) measurableSet_Ioi hint, hcmp]
  rfl

private theorem halfRisk_eq (hm : 0 < m) (hy : MonotoneOn y (Set.Iio m))
    (h0 : y 0 = 0) (u v : ℕ → ℝ) (s : ℝ) :
    halfRisk (decoder m y u v) s = ∑ j ∈ range m, piece m y u v s j := by
  obtain ⟨A, B, hA, hl⟩ := decoder_bound hm hy h0 u v
  have hg : Measurable (decoder m y u v) :=
    oddPiece_measurable m y (fun i ↦ by unfold line; fun_prop)
  have hi := integrable_sq_sub_comp_add_of_linear_bound hg hA hl s
  have hc : MonotoneOn (fun i ↦ y i - s) (Set.Iio m) :=
    fun _ ha _ hb hab ↦ sub_le_sub (hy ha hb hab) le_rfl
  have he := cell_sum hi hm hc
  simp only [h0, zero_sub] at he
  rw [halfRisk, he]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj' := mem_range.mp hj
  rw [piece_eq hy hj']
  refine setIntegral_congr_fun (cell_measurable _ _ _) fun z hz ↦ ?_
  have hz' : s + z ∈ cell m y j := by
    unfold cell at hz ⊢
    by_cases h : j + 1 < m
    · simp only [ite_eq_left h, Set.mem_Ioc] at hz ⊢
      constructor <;> linarith
    · simp only [ite_eq_right h, Set.mem_Ioi] at hz ⊢
      linarith
  rw [decoder, oddPiece_eq hy h0 _ hj' hz']
  unfold line
  ring

private theorem risk_eq (hm : 0 < m) (hy : MonotoneOn y (Set.Iio m))
    (h0 : y 0 = 0) (u v : ℕ → ℝ) (s : ℝ) :
    gaussianCondRisk (decoder m y u v) s =
      ∑ j ∈ range m, (piece m y u v s j + piece m y u v (-s) j) := by
  obtain ⟨A, B, hA, hl⟩ := decoder_bound hm hy h0 u v
  have hg : Measurable (decoder m y u v) :=
    oddPiece_measurable m y (fun i ↦ by unfold line; fun_prop)
  rw [risk_split hg (oddPiece_neg _ _ _) hA hl, halfRisk_eq hm hy h0, halfRisk_eq hm hy h0,
    sum_add_distrib]

private theorem control_eq (hx : MonotoneOn x (Set.Iio n)) (hi : i < n) (s : ℕ → ℝ) :
    (∫ z in cell n x i, (s i - z) ^ 2 ∂stateMeasure 5) =
      (∫ z in cell n x i, z ^ 2 ∂stateMeasure 5) + control n x s i := by
  have he : (fun z : ℝ ↦ (s i - z) ^ 2) = fun z ↦ ((-1 : ℝ) * z + s i) ^ 2 := by
    ext z
    ring
  rw [he]
  have hp : (0 : ℝ) < 5 := by norm_num
  by_cases h : i + 1 < n
  · have h' := hx (Set.mem_Iio.mpr hi) (Set.mem_Iio.mpr h) (Nat.le_succ i)
    simp only [control, mass, cell, ite_eq_left h, cdf_eq, stateMeasure,
      integral_Ioc_affine_sq_gaussianReal_zero hp h', integral_Ioc_sq_gaussianReal_zero hp h']
    ring
  · simp only [control, mass, cell, ite_eq_right h, cdf_eq, stateMeasure,
      integral_Ioi_affine_sq_gaussianReal_zero hp, integral_Ioi_sq_gaussianReal_zero hp]
    ring

private theorem signal_energy (hn : 0 < n) (hx : MonotoneOn x (Set.Iio n)) (h0 : x 0 = 0)
    (s : ℕ → ℝ) (hi : Integrable (fun z ↦ (signal n x s z - z) ^ 2) (stateMeasure 5)) :
    (∫ z in Set.Ioi (0 : ℝ), (signal n x s z - z) ^ 2 ∂stateMeasure 5) =
      25 / 2 + ∑ i ∈ range n, control n x s i := by
  have hs : Integrable (fun z : ℝ ↦ z ^ 2) (stateMeasure 5) :=
    (memLp_id_stateMeasure 5 2).integrable_sq
  have hv : (∫ z in Set.Ioi (0 : ℝ), z ^ 2 ∂stateMeasure 5) = 25 / 2 := by
    rw [stateMeasure, integral_Ioi_sq_gaussianReal_zero (by norm_num : (0 : ℝ) < 5)]
    norm_num [stdNormalTail_zero]
  have hf := cell_sum hi hn hx
  have ht := cell_sum hs hn hx
  rw [h0] at hf ht
  rw [hf, ← hv, ht, ← sum_add_distrib]
  refine sum_congr rfl fun i him ↦ ?_
  have hi' := mem_range.mp him
  rw [← control_eq hx hi']
  refine setIntegral_congr_fun (cell_measurable _ _ _) fun z hz ↦ ?_
  rw [signal, oddPiece_eq hx h0 _ hi' hz]

private theorem signal_risk (hn : 0 < n) (hx : MonotoneOn x (Set.Iio n)) (h0 : x 0 = 0)
    (s : ℕ → ℝ) (g : ℝ → ℝ)
    (hi : Integrable (fun z ↦ gaussianCondRisk g (signal n x s z)) (stateMeasure 5)) :
    (∫ z in Set.Ioi (0 : ℝ), gaussianCondRisk g (signal n x s z) ∂stateMeasure 5) =
      ∑ i ∈ range n, mass n x i * gaussianCondRisk g (s i) := by
  have hf := cell_sum hi hn hx
  rw [h0] at hf
  rw [hf]
  refine sum_congr rfl fun i him ↦ ?_
  have hi' := mem_range.mp him
  rw [mass_eq hx hi', ← integral_mul_const]
  refine setIntegral_congr_fun (cell_measurable _ _ _) fun z hz ↦ ?_
  rw [signal, oddPiece_eq hx h0 _ hi' hz, one_mul]

private theorem policy_cost {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (ho : ∀ z, f (-z) = -f z) (hp : ∀ z, g (-z) = -g z)
    {A B : ℝ} (hA : 0 ≤ A) (hl : ∀ z, |g z| ≤ A * |z| + B)
    (hi : Integrable (fun z ↦ (f z - z) ^ 2) (stateMeasure 5))
    (hr : Integrable (fun z ↦ gaussianCondRisk g (f z)) (stateMeasure 5)) :
    witsenhausenECost (1 / 5) 5 f g ≠ ⊤ ∧
      witsenhausenCost (1 / 5) 5 f g = 2 * ((1 / 5 : ℝ) ^ 2 *
      (∫ z in Set.Ioi (0 : ℝ), (f z - z) ^ 2 ∂stateMeasure 5) +
      (∫ z in Set.Ioi (0 : ℝ), gaussianCondRisk g (f z) ∂stateMeasure 5)) := by
  have hint : Integrable (fun z ↦ stage1PointwiseCost (1 / 5) g z (f z)) (stateMeasure 5) :=
    (hi.const_mul ((1 / 5 : ℝ) ^ 2)).add hr
  have hfin : witsenhausenECost (1 / 5) 5 f g ≠ ⊤ := by
    rw [witsenhausenECost_eq_lintegral_stage1PointwiseCost _ _ hf hg hA (ae_of_all _ hl),
      ← ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun z ↦ stage1PointwiseCost_nonneg _ _ _ _)]
    exact ENNReal.ofReal_ne_top
  have he (z : ℝ) : stage1PointwiseCost (1 / 5) g (-z) (f (-z)) =
      stage1PointwiseCost (1 / 5) g z (f z) := by
    unfold stage1PointwiseCost
    rw [ho, gaussianCondRisk_neg_of_odd hg hp]
    ring
  refine ⟨hfin, ?_⟩
  rw [witsenhausenCost_eq_integral_stage1PointwiseCost _ _ hf hg hA (ae_of_all _ hl),
    integral_even_stateMeasure (by norm_num : (5 : ℝ) ≠ 0) hint he]
  unfold stage1PointwiseCost
  rw [integral_add (hi.integrableOn.const_mul _) hr.integrableOn, integral_const_mul]

/-- Every step source and affine-by-parts decoder on the positive half-line
give measurable policies by odd reflection. The last slope may be nonzero.
No normalization of the finite sums or truncation of either tail is needed. -/
theorem policy_formula (hn : 0 < n) (hm : 0 < m) (hx0 : x 0 = 0) (hy0 : y 0 = 0)
    (hx : MonotoneOn x (Set.Iio n)) (hy : MonotoneOn y (Set.Iio m))
    (s u v : ℕ → ℝ) :
    Measurable (signal n x s) ∧ Measurable (decoder m y u v) ∧
      witsenhausenECost (1 / 5) 5 (signal n x s) (decoder m y u v) ≠ ⊤ ∧
      witsenhausenCost (1 / 5) 5 (signal n x s) (decoder m y u v) =
        1 + 2 / 25 * (∑ i ∈ range n, control n x s i) +
        2 * ∑ i ∈ range n, mass n x i *
          ∑ j ∈ range m, (piece m y u v (s i) j + piece m y u v (-s i) j) := by
  have hf : Measurable (signal n x s) :=
    oddPiece_measurable n x (fun _ ↦ measurable_const)
  have hg : Measurable (decoder m y u v) :=
    oddPiece_measurable m y (fun i ↦ by unfold line; fun_prop)
  obtain ⟨A, B, hA, hl⟩ := decoder_bound hm hy hy0 u v
  obtain ⟨K, hK⟩ := signal_bound hn hx hx0 s id
  have hi : Integrable (fun z ↦ (signal n x s z - z) ^ 2) (stateMeasure 5) :=
    ((memLp_two_of_abs_le _ hf hK).sub (memLp_id_stateMeasure 5 2)).integrable_sq
  have hc : Continuous (gaussianCondRisk (decoder m y u v)) :=
    ((analyticOnNhd_gaussianCondRisk_of_linear_bound hg hA hl).contDiff (n := ⊤)).continuous
  obtain ⟨L, hL⟩ := signal_bound hn hx hx0 s (gaussianCondRisk (decoder m y u v))
  have hr : Integrable (fun z ↦ gaussianCondRisk (decoder m y u v) (signal n x s z))
      (stateMeasure 5) :=
    (memLp_two_of_abs_le _ (hc.measurable.comp hf) hL).integrable (by norm_num)
  obtain ⟨hfin, he⟩ := policy_cost hf hg (oddPiece_neg _ _ _) (oddPiece_neg _ _ _) hA hl hi hr
  refine ⟨hf, hg, hfin, he.trans ?_⟩
  rw [signal_energy hn hx hx0 s hi, signal_risk hn hx hx0 s _ hr]
  simp_rw [risk_eq hm hy hy0]
  ring

/-- The infimum is bounded by the cost of the explicit competitor. -/
theorem optimalCost_le (hn : 0 < n) (hm : 0 < m) (hx0 : x 0 = 0) (hy0 : y 0 = 0)
    (hx : MonotoneOn x (Set.Iio n)) (hy : MonotoneOn y (Set.Iio m))
    (s u v : ℕ → ℝ) :
    optimalCost (1 / 5) 5 ≤ 1 + 2 / 25 * (∑ i ∈ range n, control n x s i) +
      2 * ∑ i ∈ range n, mass n x i *
        ∑ j ∈ range m, (piece m y u v (s i) j + piece m y u v (-s i) j) := by
  obtain ⟨hf, hg, hfin, he⟩ := policy_formula hn hm hx0 hy0 hx hy s u v
  exact (Witsenhausen.optimalCost_le _ _ hf hg hfin).trans_eq he

end

end Frontier.Benchmark.Upper
