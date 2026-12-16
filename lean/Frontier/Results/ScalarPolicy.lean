/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.BenchmarkAffineTable
import control_lean.Witsenhausen.UpperBounds
import control_lean.Witsenhausen.Variational

/-!
# An upper bound from an odd step encoder and an odd affine-by-parts decoder

A finite partition of the positive half-line extends by odd reflection.
The last piece extends to infinity. Exact Gaussian moments give the
two finite expressions for the chosen policy, including all tails.
This generalizes the benchmark UpperBridge to arbitrary k and positive σ.
The private partition lemmas are adapted from that file under Apache 2.0.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Witsenhausen Finset
open Frontier.Benchmark.Upper

namespace Paper5.Feasible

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

/-- Probability of the source cell at standard deviation σ. -/
def prob (σ : ℝ) (n : ℕ) (x : ℕ → ℝ) (i : ℕ) : ℝ :=
  (if i + 1 < n then cdf (x (i + 1) / σ) else 1) - cdf (x i / σ)

/-- Integral of the change in squared control cost from transmitting zero. -/
def correction (σ : ℝ) (n : ℕ) (x s : ℕ → ℝ) (i : ℕ) : ℝ :=
  (s i) ^ 2 * prob σ n x i - 2 * σ * s i * (gaussianPDFReal 0 1 (x i / σ) -
    if i + 1 < n then gaussianPDFReal 0 1 (x (i + 1) / σ) else 0)

variable {σ : ℝ}

private theorem prob_eq (hp : 0 < σ) (hx : MonotoneOn x (Set.Iio n)) (hi : i < n) :
    prob σ n x i = ∫ _ in cell n x i, (1 : ℝ) ∂stateMeasure σ := by
  unfold prob cell stateMeasure
  by_cases h : i + 1 < n
  · have h' := hx (Set.mem_Iio.mpr hi) (Set.mem_Iio.mpr h) (Nat.le_succ i)
    rw [ite_eq_left h, ite_eq_left h, cdf_eq, cdf_eq,
      integral_Ioc_one_gaussianReal_zero hp h']
    ring
  · rw [ite_eq_right h, ite_eq_right h, cdf_eq,
      integral_Ioi_one_gaussianReal_zero hp]
    ring

private theorem control_eq (hp : 0 < σ) (hx : MonotoneOn x (Set.Iio n)) (hi : i < n) (s : ℕ → ℝ) :
    (∫ z in cell n x i, (s i - z) ^ 2 ∂stateMeasure σ) =
      (∫ z in cell n x i, z ^ 2 ∂stateMeasure σ) + correction σ n x s i := by
  have he : (fun z : ℝ ↦ (s i - z) ^ 2) = fun z ↦ ((-1 : ℝ) * z + s i) ^ 2 := by
    ext z
    ring
  rw [he]
  by_cases h : i + 1 < n
  · have h' := hx (Set.mem_Iio.mpr hi) (Set.mem_Iio.mpr h) (Nat.le_succ i)
    simp only [correction, prob, cell, ite_eq_left h, cdf_eq, stateMeasure,
      integral_Ioc_affine_sq_gaussianReal_zero hp h', integral_Ioc_sq_gaussianReal_zero hp h']
    ring
  · simp only [correction, prob, cell, ite_eq_right h, cdf_eq, stateMeasure,
      integral_Ioi_affine_sq_gaussianReal_zero hp, integral_Ioi_sq_gaussianReal_zero hp]
    ring

private theorem signal_energy (hp : 0 < σ) (hn : 0 < n) (hx : MonotoneOn x (Set.Iio n))
    (h0 : x 0 = 0) (s : ℕ → ℝ)
    (hi : Integrable (fun z ↦ (signal n x s z - z) ^ 2) (stateMeasure σ)) :
    (∫ z in Set.Ioi (0 : ℝ), (signal n x s z - z) ^ 2 ∂stateMeasure σ) =
      σ ^ 2 / 2 + ∑ i ∈ range n, correction σ n x s i := by
  have hs : Integrable (fun z : ℝ ↦ z ^ 2) (stateMeasure σ) :=
    (memLp_id_stateMeasure σ 2).integrable_sq
  have hv : (∫ z in Set.Ioi (0 : ℝ), z ^ 2 ∂stateMeasure σ) = σ ^ 2 / 2 := by
    rw [stateMeasure, integral_Ioi_sq_gaussianReal_zero hp]
    norm_num [stdNormalTail_zero]
    ring
  have hf := cell_sum hi hn hx
  have ht := cell_sum hs hn hx
  rw [h0] at hf ht
  rw [hf, ← hv, ht, ← sum_add_distrib]
  refine sum_congr rfl fun i him ↦ ?_
  have hi' := mem_range.mp him
  rw [← control_eq hp hx hi']
  refine setIntegral_congr_fun (cell_measurable _ _ _) fun z hz ↦ ?_
  rw [signal, oddPiece_eq hx h0 _ hi' hz]

private theorem signal_risk (hp : 0 < σ) (hn : 0 < n) (hx : MonotoneOn x (Set.Iio n)) (h0 : x 0 = 0)
    (s : ℕ → ℝ) (g : ℝ → ℝ)
    (hi : Integrable (fun z ↦ gaussianCondRisk g (signal n x s z)) (stateMeasure σ)) :
    (∫ z in Set.Ioi (0 : ℝ), gaussianCondRisk g (signal n x s z) ∂stateMeasure σ) =
      ∑ i ∈ range n, prob σ n x i * gaussianCondRisk g (s i) := by
  have hf := cell_sum hi hn hx
  rw [h0] at hf
  rw [hf]
  refine sum_congr rfl fun i him ↦ ?_
  have hi' := mem_range.mp him
  rw [prob_eq hp hx hi', ← integral_mul_const]
  refine setIntegral_congr_fun (cell_measurable _ _ _) fun z hz ↦ ?_
  rw [signal, oddPiece_eq hx h0 _ hi' hz, one_mul]

private theorem policy_cost (k : ℝ) (hσ : 0 < σ) {f g : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (ho : ∀ z, f (-z) = -f z) (hp : ∀ z, g (-z) = -g z)
    {A B : ℝ} (hA : 0 ≤ A) (hl : ∀ z, |g z| ≤ A * |z| + B)
    (hi : Integrable (fun z ↦ (f z - z) ^ 2) (stateMeasure σ))
    (hr : Integrable (fun z ↦ gaussianCondRisk g (f z)) (stateMeasure σ)) :
    witsenhausenECost k σ f g ≠ ⊤ ∧
      witsenhausenCost k σ f g = 2 * (k ^ 2 *
      (∫ z in Set.Ioi (0 : ℝ), (f z - z) ^ 2 ∂stateMeasure σ) +
      (∫ z in Set.Ioi (0 : ℝ), gaussianCondRisk g (f z) ∂stateMeasure σ)) := by
  have hint : Integrable (fun z ↦ stage1PointwiseCost k g z (f z)) (stateMeasure σ) :=
    (hi.const_mul (k ^ 2)).add hr
  have hfin : witsenhausenECost k σ f g ≠ ⊤ := by
    rw [witsenhausenECost_eq_lintegral_stage1PointwiseCost _ _ hf hg hA (ae_of_all _ hl),
      ← ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun z ↦ stage1PointwiseCost_nonneg _ _ _ _)]
    exact ENNReal.ofReal_ne_top
  have he (z : ℝ) : stage1PointwiseCost k g (-z) (f (-z)) =
      stage1PointwiseCost k g z (f z) := by
    unfold stage1PointwiseCost
    rw [ho, gaussianCondRisk_neg_of_odd hg hp]
    ring
  refine ⟨hfin, ?_⟩
  rw [witsenhausenCost_eq_integral_stage1PointwiseCost _ _ hf hg hA (ae_of_all _ hl),
    integral_even_stateMeasure hσ.ne' hint he]
  unfold stage1PointwiseCost
  rw [integral_add (hi.integrableOn.const_mul _) hr.integrableOn, integral_const_mul]

/-- Every step source and affine-by-parts decoder on the positive half-line
give measurable policies by odd reflection. The last slope may be nonzero.
No normalization of the finite sums or truncation of either tail is needed. -/
theorem policy_formula (k : ℝ) (hσ : 0 < σ) (hn : 0 < n) (hm : 0 < m)
    (hx0 : x 0 = 0) (hy0 : y 0 = 0)
    (hx : MonotoneOn x (Set.Iio n)) (hy : MonotoneOn y (Set.Iio m))
    (s u v : ℕ → ℝ) :
    Measurable (signal n x s) ∧ Measurable (decoder m y u v) ∧
      witsenhausenECost k σ (signal n x s) (decoder m y u v) ≠ ⊤ ∧
      witsenhausenCost k σ (signal n x s) (decoder m y u v) =
        k ^ 2 * (σ ^ 2 + 2 * ∑ i ∈ range n, correction σ n x s i) +
        2 * ∑ i ∈ range n, prob σ n x i *
          ∑ j ∈ range m, (piece m y u v (s i) j + piece m y u v (-s i) j) := by
  have hf : Measurable (signal n x s) :=
    oddPiece_measurable n x (fun _ ↦ measurable_const)
  have hg : Measurable (decoder m y u v) :=
    oddPiece_measurable m y (fun i ↦ by unfold line; fun_prop)
  obtain ⟨A, B, hA, hl⟩ := decoder_bound hm hy hy0 u v
  obtain ⟨K, hK⟩ := signal_bound hn hx hx0 s id
  have hi : Integrable (fun z ↦ (signal n x s z - z) ^ 2) (stateMeasure σ) :=
    ((memLp_two_of_abs_le _ hf hK).sub (memLp_id_stateMeasure σ 2)).integrable_sq
  have hc : Continuous (gaussianCondRisk (decoder m y u v)) :=
    ((analyticOnNhd_gaussianCondRisk_of_linear_bound hg hA hl).contDiff (n := ⊤)).continuous
  obtain ⟨L, hL⟩ := signal_bound hn hx hx0 s (gaussianCondRisk (decoder m y u v))
  have hr : Integrable (fun z ↦ gaussianCondRisk (decoder m y u v) (signal n x s z))
      (stateMeasure σ) :=
    (memLp_two_of_abs_le _ (hc.measurable.comp hf) hL).integrable (by norm_num)
  obtain ⟨hfin, he⟩ := policy_cost k hσ hf hg (oddPiece_neg _ _ _) (oddPiece_neg _ _ _) hA hl hi hr
  refine ⟨hf, hg, hfin, he.trans ?_⟩
  rw [signal_energy hσ hn hx hx0 s hi, signal_risk hσ hn hx hx0 s _ hr]
  simp_rw [risk_eq hm hy hy0]
  ring

open Frontier.Benchmark.Affine

/-- Physical source cuts for standardized integer cuts and standard deviation `σ`. -/
def scaledSource (d : Policy) (σ : ℝ) (i : ℕ) : ℝ := ((d.x i : ℝ) / D) * σ

/-- Changing the state variance rescales the bins and leaves every signal fixed. -/
def scaledEncoder (d : Policy) (σ : ℝ) : ℝ → ℝ :=
  signal d.n (scaledSource d σ) d.level

@[simp]
theorem scaledEncoder_five (d : Policy) : scaledEncoder d 5 = d.encoder := rfl

private theorem scaledSource_std (d : Policy) (hσ : 0 < σ) (i : ℕ) :
    scaledSource d σ i / σ = d.source i / 5 := by
  rw [scaledSource, mul_div_cancel_right₀ _ hσ.ne', Policy.source_std]

private theorem prob_mass (d : Policy) (hσ : 0 < σ) (i : ℕ) :
    prob σ d.n (scaledSource d σ) i = mass d.n d.source i := by
  simp only [prob, mass, scaledSource_std d hσ]

/-- Upper numerator of the contribution of the squared signal on a positive cell. -/
def squareTerm (d : Policy) (i : ℕ) : ℤ :=
  d.s i * d.s i * amount (table (d.x i)) (d.edgeX table i)

/-- Directed numerator of the cross term, with the factor `σ` kept outside.
The signs of the two density coefficients are opposite for each nonzero signal. -/
def crossTerm (d : Policy) (i : ℕ) : ℤ :=
  (table (d.x i)).times (-2 * D * d.s i) + (d.edgeX table i).times (2 * D * d.s i)

/-- The first-stage sum records the constant and linear coefficients in `σ`. -/
def controlTotal (d : Policy) : ℤ × ℤ :=
  (Policy.total (squareTerm d) d.n, Policy.total (crossTerm d) d.n)

/-- The second-stage sum is independent of the source scale. -/
def decoderTotal (d : Policy) : ℤ := Policy.total (d.risk table) d.n

/-- Upper cost for first-stage coefficients `a,b` and second-stage numerator `q`. -/
def ceiling (k σ : ℝ) (a b q : ℤ) : ℝ :=
  k ^ 2 * (σ ^ 2 + 2 * (((a : ℝ) + σ * b) / ((P : ℝ) * D ^ 2))) +
    2 * ((q : ℝ) / ((P : ℝ) * C * D) ^ 2)

private theorem scaled_correction_le (d : Policy) (hσ : 0 < σ) (i : ℕ) :
    (P : ℝ) * D ^ 2 * correction σ d.n (scaledSource d σ) d.level i ≤
      (squareTerm d i : ℝ) + σ * crossTerm d i := by
  have hs := mul_le_mul_of_nonneg_left (Policy.mass_ge (d := d) accurate i)
    (sq_nonneg (d.s i : ℝ))
  have hl := (accurate (d.x i)).times_ge (-2 * D * d.s i)
  have hr := (Policy.edgeX_spec (d := d) accurate i).times_ge (2 * D * d.s i)
  have he := add_le_add hs (mul_le_mul_of_nonneg_left (add_le_add hl hr) hσ.le)
  simp only [correction, prob_mass d hσ, scaledSource_std d hσ, Policy.source_std i,
    squareTerm, crossTerm]
  push_cast at he ⊢
  convert he using 1
  · norm_num [D, Policy.level]
    split_ifs <;> ring
  · ring

variable {a b q : ℤ}

/-- A finite certificate at every positive source scale. The table covers signed arguments
and exact infinite endpoints. The only policy hypotheses are the cut order, the two zero
cuts, nonempty partitions and the stated values of the integer totals. -/
theorem policy_upper_of_sums (d : Policy) (k : ℝ) (hσ : 0 < σ) (hv : d.Valid)
    (hc : controlTotal d = (a, b)) (hr : decoderTotal d = q) :
    Measurable (scaledEncoder d σ) ∧ Measurable d.decoder ∧
      witsenhausenECost k σ (scaledEncoder d σ) d.decoder ≠ ⊤ ∧
      witsenhausenCost k σ (scaledEncoder d σ) d.decoder ≤ ceiling k σ a b q ∧
      optimalCost k σ ≤ ceiling k σ a b q := by
  have hx : scaledSource d σ 0 = 0 := by simp [scaledSource, hv.x]
  have hy : d.obs 0 = 0 := by simp [Policy.obs, hv.y]
  have hmx : MonotoneOn (scaledSource d σ) (Set.Iio d.n) := by
    intro i hi j hj hij
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by exact_mod_cast hv.mx hi hj hij)
        (by norm_num [D])) hσ.le
  obtain ⟨hf, hg, hfin, hu⟩ :=
    policy_formula k hσ hv.n hv.m hx hy hmx hv.obs_mono d.level d.left d.slope
  have hs := sum_le_sum (s := range d.n) fun i _ ↦ scaled_correction_le d hσ i
  have ht := sum_le_sum (s := range d.n) fun _ hi ↦
    Policy.risk_ge hv accurate (mem_range.mp hi)
  have ha : Policy.total (squareTerm d) d.n = a := congrArg Prod.fst hc
  have hb : Policy.total (crossTerm d) d.n = b := congrArg Prod.snd hc
  unfold decoderTotal at hr
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← Int.cast_sum, ← Int.cast_sum,
    ← Policy.total_eq, ← Policy.total_eq, ha, hb] at hs
  rw [← mul_sum, ← Int.cast_sum, ← Policy.total_eq, hr] at ht
  have h₁ := (le_div_iff₀' (by norm_num [P, D] : 0 < (P : ℝ) * D ^ 2)).mpr hs
  have h₂ := (le_div_iff₀' (by norm_num [P, C, D] : 0 < ((P : ℝ) * C * D) ^ 2)).mpr ht
  have hbnd : witsenhausenCost k σ (scaledEncoder d σ) d.decoder ≤ ceiling k σ a b q := by
    simp_rw [prob_mass d hσ] at hu
    refine le_trans (le_of_eq hu) ?_
    exact add_le_add (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₁ (by norm_num))) (sq_nonneg k))
      (mul_le_mul_of_nonneg_left h₂ (by norm_num))
  exact ⟨hf, hg, hfin, hbnd, (Witsenhausen.optimalCost_le _ _ hf hg hfin).trans hbnd⟩

/-- The same finite bound in the extended nonnegative reals. -/
theorem policy_extended_of_sums (d : Policy) (k : ℝ) (hσ : 0 < σ) (hv : d.Valid)
    (hc : controlTotal d = (a, b)) (hr : decoderTotal d = q) :
    witsenhausenECost k σ (scaledEncoder d σ) d.decoder ≤ ENNReal.ofReal (ceiling k σ a b q) := by
  obtain ⟨_, _, hfin, hu, _⟩ := policy_upper_of_sums d k hσ hv hc hr
  have he := ENNReal.ofReal_le_ofReal hu
  rw [witsenhausenCost, ENNReal.ofReal_toReal hfin] at he
  exact he

private theorem times_five (l : Bounds) (u : ℤ) : l.times (5 * u) = 5 * l.times u := by
  have h : (5 : ℤ) * u < 0 ↔ u < 0 := by omega
  simp only [Bounds.times, h, mul_assoc]

private theorem first_eq (d : Policy) (i : ℕ) :
    d.first table i = squareTerm d i + 5 * crossTerm d i := by
  unfold Policy.first Frontier.Benchmark.Affine.correction squareTerm crossTerm
  rw [show -10 * D * d.s i = 5 * (-2 * D * d.s i) by ring,
    show 10 * D * d.s i = 5 * (2 * D * d.s i) by ring, times_five, times_five]
  ring

/-- At the benchmark scale the two first-stage coefficients give exactly the old numerator. -/
theorem controlTotal_five (d : Policy) :
    Policy.total (d.first table) d.n = (controlTotal d).1 + 5 * (controlTotal d).2 := by
  simp only [controlTotal, Policy.total_eq, first_eq, sum_add_distrib, mul_sum]

/-- Reuse both benchmark sums directly, without evaluating the coefficients separately. -/
theorem policy_upper_five (d : Policy) (k : ℝ) (hv : d.Valid)
    (hc : Policy.total (d.first table) d.n = a) (hr : Policy.total (d.risk table) d.n = q) :
    let U := k ^ 2 * (5 ^ 2 + 2 * ((a : ℝ) / ((P : ℝ) * D ^ 2))) +
      2 * ((q : ℝ) / ((P : ℝ) * C * D) ^ 2)
    Measurable d.encoder ∧ Measurable d.decoder ∧
      witsenhausenECost k 5 d.encoder d.decoder ≠ ⊤ ∧
      witsenhausenCost k 5 d.encoder d.decoder ≤ U ∧ optimalCost k 5 ≤ U := by
  have h := policy_upper_of_sums d k (by norm_num : (0 : ℝ) < 5) hv
    (a := (controlTotal d).1) (b := (controlTotal d).2) rfl hr
  have ht := controlTotal_five d
  rw [hc] at ht
  have he : ((controlTotal d).1 : ℝ) + 5 * (controlTotal d).2 = a := by
    exact_mod_cast ht.symm
  simpa only [scaledEncoder_five, ceiling, he] using h

end

end Paper5.Feasible
