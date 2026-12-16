/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import control_lean.Witsenhausen.Model

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import control_lean.Witsenhausen.Counterexample
import control_lean.Witsenhausen.SharpLowerBounds

/-!
# Witsenhausen's Counterexample: Formally Certified Sharp Upper Bounds

This file proves conceptual, 100% closed-form 1D upper bounds on the optimal Witsenhausen cost
`optimalCost (1 / 5) 5`, tightening the certified Lean benchmark upper bound from `< 9 / 16`
(`0.5625`, Witsenhausen's 2-level counterexample) first to `< 184 / 1000` (`0.184`) and then to
`≤ 847 / 5000 < 17 / 100` (`0.1694 < 0.17`, within `1.5%` of the best known numerical optimum
`≈ 0.1669`) with zero numerical quadrature tables.

## Mathematical Strategy

1. **Odd-Symmetry Cost Folding (`witsenhausenCost_odd_eq_two_mul_Ioi`):**
   Whenever `f, g` are measurable, bounded, and strictly odd (`f (-x) = -f x`, `g (-y) = -g y`),
   symmetry of `(X₀, V) ↦ (-X₀, -V)` folds the total cost onto `x > 0`:
   `J(k, σ, f, g) = 2 * (k² ∫_{x > 0} (f(x) - x)² dμ_σ + ∫_{x > 0} ψ_g(f(x)) dμ_σ)`.

2. **Clean 5-Level Pure Step + Voronoi Certificate (`< 184 / 1000`):**
   Pairing `oddFiveLevelPolicy t₁ t₂ c₁ c₂` with its Voronoi decoder
   `oddFiveLevelPolicy (c₁ / 2) ((c₁ + c₂) / 2) c₁ c₂` yields an exact closed-form Stage 1 cost
   and an elementary 1D `stdNormalTail` Stage 2 bound. At `t₁ = 17 / 5`, `t₂ = 21 / 2`,
   `c₁ = 27 / 4`, `c₂ = 14`, this certifies `optimalCost (1 / 5) 5 < 184 / 1000`.

3. **Sharp 5-Piece Sloped-Step + 2-Ramp Piecewise-Affine Certificate (`≤ 847 / 5000 < 17 / 100`):**
   Adding a small slope `a = 9 / 250` on the inner branches of `f` (`oddFivePieceSlopedPolicy`,
   keeping the outer branch flat so `f` is bounded) and replacing the hard Voronoi jumps of `g`
   by narrow linear transition ramps (`oddTwoRampPolicy`) drops the true cost to `≈ 0.1682`
   (numerically `0.168154`).
   To certify `≤ 847 / 5000 < 17 / 100` in pure closed-form 1D without 2D quadrature, we apply the
   **Antitone–Monotone Kernel Decoupling** theorem (`sq_sub_mul_gaussianPDFReal_le_decoupled_right`
   and `_left` from `Probability/GaussianMMSE.lean`), which separates `(x, y)` on every non-matched
   piece via:
   - exact 1D truncated Gaussian moments for Stage 1 and matched Stage 2,
   - Gaussian kernel convexity on `|y - u| ≥ 1` (`φ(y - u) ≤ secant(φ)`),
   - rational anchors `u₀` chosen on the favorable side of the branch mean so the linear cross term
     is nonpositive and drops out,
   - cancellation-free quartic-Taylor ramp upper bounds (`rampExpPolyQ`) and rational Mills-ratio
     upper bounds (`stdNormalTail_le_mills_c3`).
   At `t₁ = 10 / 3, t₂ = 10, a = 9 / 250, b₁ = 317 / 50, b₂ = 67 / 5, d₁ = 131 / 20` with ramps
   on `[3, 19 / 5]` and `[10, 54 / 5]`, this certifies
   `optimalCost (1 / 5) 5 ≤ 847 / 5000 < 17 / 100`.

## Main Results

- `Witsenhausen.witsenhausenCost_odd_eq_two_mul_Ioi`: odd-symmetry folding onto `Set.Ioi 0`.
- `Witsenhausen.oddFiveLevelPolicy`, `Witsenhausen.witsenhausenCost_oddFiveLevelVoronoi_le`:
  general 5-level step + Voronoi closed-form 1D upper bound.
- `Witsenhausen.witsenhausenCost_fiveLevelVoronoi_benchmark_lt`,
  `Witsenhausen.optimalCost_benchmark_lt_fiveLevelVoronoi`:
  certified `< 184 / 1000` benchmark upper bound.
- `Witsenhausen.oddFivePieceSlopedPolicy`, `Witsenhausen.oddTwoRampPolicy`,
  `Witsenhausen.setIntegral_Ioc_tail_le_right`, `Witsenhausen.setIntegral_Ioc_tail_le_left`:
  5-piece sloped-step + 2-ramp policies and general 1D decoupled branch tail bounds.
- `Witsenhausen.witsenhausenCost_slopedRamp_benchmark_le`,
  `Witsenhausen.witsenhausenCost_slopedRamp_benchmark_lt`,
  `Witsenhausen.optimalCost_benchmark_le_sharp`,
  `Witsenhausen.optimalCost_benchmark_lt_sharp`:
  certified `≤ 847 / 5000 < 17 / 100` benchmark upper bounds.
- `Witsenhausen.witsenhausen_benchmark_tight_bracket`:
  `1036 / 10000 ≤ optimalCost (1 / 5) 5 < 17 / 100` and `9 / 16 ≤ optimalAffineCost (1 / 5) 5`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Real

namespace Witsenhausen

/-! ### Part 1: Bounded Policies & Odd-Symmetry Cost Folding -/

/-- A measurable uniformly bounded function belongs to `L²` of any probability measure. -/
lemma memLp_two_of_abs_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {h : α → ℝ} (hm : Measurable h) {C : ℝ} (hC : ∀ x, |h x| ≤ C) :
    MemLp h 2 μ :=
  (memLp_top_of_bound hm.aestronglyMeasurable C
    (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hC x)).mono_exponent le_top

lemma witsenhausenECost_ne_top_of_bounded (k σ : ℝ) {f g : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    {Mf Mg : ℝ} (hMf : ∀ x, |f x| ≤ Mf) (hMg : ∀ y, |g y| ≤ Mg) :
    witsenhausenECost k σ f g ≠ ⊤ := by
  have hf_L2 : MemLp f 2 (stateMeasure σ) := memLp_two_of_abs_le _ hf hMf
  have hg_L2 : MemLp (fun p ↦ g (observation f p)) 2 (jointMeasure σ) :=
    memLp_two_of_abs_le _ (hg.comp ((hf.comp measurable_fst).add measurable_snd))
      fun p ↦ hMg (observation f p)
  exact (witsenhausenECost_lt_top k σ hf hf_L2 hg_L2).ne

lemma gaussianCondRisk_neg_of_odd {g : ℝ → ℝ} (hg : Measurable g)
    (hg_odd : ∀ y, g (-y) = -g y) (u : ℝ) :
    gaussianCondRisk g (-u) = gaussianCondRisk g u := by
  unfold gaussianCondRisk
  have hmap : (gaussianReal 0 1).map (fun v : ℝ ↦ -v) = gaussianReal 0 1 := by
    simp [gaussianReal_map_neg]
  have hmeas : AEStronglyMeasurable (fun v : ℝ ↦ (-u - g (-u + v)) ^ 2)
      ((gaussianReal 0 1).map (fun v : ℝ ↦ -v)) :=
    ((measurable_const.sub (hg.comp (measurable_const.add measurable_id))).pow_const
      2).aestronglyMeasurable
  conv_lhs => rw [← hmap]
  rw [integral_map (by fun_prop) hmeas]
  congr 1; ext v
  have hneg : -u + -v = -(u + v) := by ring
  rw [hneg, hg_odd]
  ring

/-- Even integral folding for `stateMeasure σ` (`σ ≠ 0`): if `h(-x) = h(x)` and `h` is integrable,
then `∫ x, h x ∂(stateMeasure σ) = 2 * ∫ x in Set.Ioi 0, h x ∂(stateMeasure σ)`. -/
lemma integral_even_stateMeasure {σ : ℝ} (hσ : σ ≠ 0) {h : ℝ → ℝ}
    (hint : Integrable h (stateMeasure σ)) (heven : ∀ x, h (-x) = h x) :
    ∫ x, h x ∂(stateMeasure σ) = 2 * ∫ x in Set.Ioi (0 : ℝ), h x ∂(stateMeasure σ) := by
  have hv : (NNReal.mk (σ ^ 2) (sq_nonneg σ)) ≠ 0 := by
    intro h0
    have : σ ^ 2 = 0 := congr_arg NNReal.toReal h0
    exact hσ (sq_eq_zero_iff.mp this)
  have hnull : stateMeasure σ {0} = 0 := by
    have : NullSingletonClass (stateMeasure σ) := nullSingletonClass_gaussianReal hv
    exact measure_singleton 0
  have hneg_int : ∫ x in (Set.Ioi (0 : ℝ))ᶜ, h x ∂(stateMeasure σ) =
      ∫ x in Set.Ioi (0 : ℝ), h x ∂(stateMeasure σ) := by
    rw [Set.compl_Ioi]
    have hae : Set.Iio (0 : ℝ) =ᵐ[stateMeasure σ] Set.Iic 0 := by
      have hdiff : (Set.Iic (0 : ℝ) \ Set.Iio 0) = {0} := by
        ext x; simp
      have hsub : Set.Iio (0 : ℝ) ⊆ Set.Iic 0 := Set.Iio_subset_Iic_self
      rw [MeasureTheory.ae_eq_set]
      refine ⟨by simp [Set.sdiff_eq_empty.mpr hsub], ?_⟩
      rw [hdiff, hnull]
    rw [Measure.restrict_congr_set hae.symm, ← integral_indicator measurableSet_Iio]
    have hmap : (stateMeasure σ).map (fun x : ℝ ↦ -x) = stateMeasure σ := by
      simp [stateMeasure, gaussianReal_map_neg]
    have hmeas : AEStronglyMeasurable ((Set.Iio (0 : ℝ)).indicator h)
        ((stateMeasure σ).map (fun x : ℝ ↦ -x)) := by
      rw [hmap]
      exact (hint.indicator measurableSet_Iio).aestronglyMeasurable
    conv_lhs => rw [← hmap]
    rw [integral_map (by fun_prop) hmeas]
    have hrew : (fun x : ℝ ↦ (Set.Iio (0 : ℝ)).indicator h (-x)) =
        (Set.Ioi (0 : ℝ)).indicator h := by
      ext x
      by_cases hx : 0 < x
      · have hneg : -x < 0 := by linarith
        simp [Set.indicator, hx, hneg, heven]
      · have hneg : ¬ (-x < 0) := by linarith
        simp [Set.indicator, hx, hneg]
    rw [hrew, integral_indicator measurableSet_Ioi]
  rw [← integral_add_compl measurableSet_Ioi hint, hneg_int, two_mul]

/-- **Odd-Symmetry Cost Folding:** For any `σ ≠ 0` and any bounded measurable strictly odd policy
pair `(f, g)`, the total Witsenhausen cost equals twice the Stage 1 + Stage 2 integral over `x > 0`.
-/
theorem witsenhausenCost_odd_eq_two_mul_Ioi (k : ℝ) {σ : ℝ} (hσ : σ ≠ 0) {f g : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    {Mf Mg : ℝ} (hMf : ∀ x, |f x| ≤ Mf) (hMg : ∀ y, |g y| ≤ Mg)
    (hf_odd : ∀ x, f (-x) = -f x) (hg_odd : ∀ y, g (-y) = -g y) :
    witsenhausenCost k σ f g =
      2 * (k ^ 2 * ∫ x in Set.Ioi (0 : ℝ), (f x - x) ^ 2 ∂(stateMeasure σ) +
        ∫ x in Set.Ioi (0 : ℝ), gaussianCondRisk g (f x) ∂(stateMeasure σ)) := by
  have hf_L2 : MemLp f 2 (stateMeasure σ) := memLp_two_of_abs_le _ hf hMf
  have hg_L2 : MemLp (fun p ↦ g (observation f p)) 2 (jointMeasure σ) :=
    memLp_two_of_abs_le _ (hg.comp ((hf.comp measurable_fst).add measurable_snd))
      fun p ↦ hMg (observation f p)
  rw [witsenhausenCost_eq_add_of_memLp k σ hf hf_L2 hg_L2,
    stage1Cost_eq_integral k σ hf, stage2Cost_eq_integral σ hf hg]
  have hint1 : Integrable (fun x : ℝ ↦ (f x - x) ^ 2) (stateMeasure σ) :=
    (hf_L2.sub (memLp_id_stateMeasure σ 2)).integrable_sq
  have h1 : ∫ x, (f x - x) ^ 2 ∂(stateMeasure σ) =
      2 * ∫ x in Set.Ioi (0 : ℝ), (f x - x) ^ 2 ∂(stateMeasure σ) :=
    integral_even_stateMeasure hσ hint1 fun x ↦ by rw [hf_odd x]; ring
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦ (f p.1 - g (observation f p)) ^ 2)
      (jointMeasure σ) :=
    ((hf_L2.comp_fst noiseMeasure).sub hg_L2).integrable_sq
  have hs2 : ∫ p, (f p.1 - g (observation f p)) ^ 2 ∂(jointMeasure σ) =
      ∫ x, gaussianCondRisk g (f x) ∂(stateMeasure σ) := by
    rw [jointMeasure, integral_prod _ hint_prod]
    rfl
  have hint2 : Integrable (fun x : ℝ ↦ gaussianCondRisk g (f x)) (stateMeasure σ) :=
    hint_prod.integral_prod_left
  have h2 : ∫ x, gaussianCondRisk g (f x) ∂(stateMeasure σ) =
      2 * ∫ x in Set.Ioi (0 : ℝ), gaussianCondRisk g (f x) ∂(stateMeasure σ) :=
    integral_even_stateMeasure hσ hint2 fun x ↦ by
      rw [hf_odd x, gaussianCondRisk_neg_of_odd hg hg_odd]
  rw [h1, hs2, h2]
  ring

/-! ### Part 2: General 5-Level Pure Step + Voronoi 1D Closed-Form Upper Bound -/

/-- Strictly odd 5-level step policy taking values `0` on `[-t₁, t₁]`, `±c₁` on `(t₁, t₂]`
(and mirror), and `±c₂` on `(t₂, ∞)` (and mirror). -/
noncomputable def oddFiveLevelPolicy (t₁ t₂ c₁ c₂ x : ℝ) : ℝ :=
  if t₂ < x then c₂
  else if t₁ < x then c₁
  else if -t₁ ≤ x then 0
  else if -t₂ ≤ x then -c₁
  else -c₂

@[fun_prop]
lemma measurable_oddFiveLevelPolicy (t₁ t₂ c₁ c₂ : ℝ) :
    Measurable (oddFiveLevelPolicy t₁ t₂ c₁ c₂) := by
  unfold oddFiveLevelPolicy
  refine Measurable.ite measurableSet_Ioi measurable_const ?_
  refine Measurable.ite measurableSet_Ioi measurable_const ?_
  refine Measurable.ite measurableSet_Ici measurable_const ?_
  exact Measurable.ite measurableSet_Ici measurable_const measurable_const

lemma oddFiveLevelPolicy_neg {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ < t₂) (c₁ c₂ x : ℝ) :
    oddFiveLevelPolicy t₁ t₂ c₁ c₂ (-x) = -oddFiveLevelPolicy t₁ t₂ c₁ c₂ x := by
  unfold oddFiveLevelPolicy
  by_cases h1 : t₂ < x
  · have ha : ¬ t₂ < -x := by linarith
    have hb : ¬ t₁ < -x := by linarith
    have hc : ¬ -t₁ ≤ -x := by linarith
    have hd : ¬ -t₂ ≤ -x := by linarith
    simp [h1, ha, hb, hc, hd]
  · by_cases h2 : t₁ < x
    · have ha : ¬ t₂ < -x := by linarith
      have hb : ¬ t₁ < -x := by linarith
      have hc : ¬ -t₁ ≤ -x := by linarith
      have hd : -t₂ ≤ -x := by linarith
      simp [h1, h2, ha, hb, hc, hd]
    · by_cases h3 : -t₁ ≤ x
      · have ha : ¬ t₂ < -x := by linarith
        have hb : ¬ t₁ < -x := by linarith
        have hc : -t₁ ≤ -x := by linarith
        simp [h1, h2, h3, ha, hb, hc]
      · by_cases h4 : -t₂ ≤ x
        · have ha : ¬ t₂ < -x := by linarith
          have hb : t₁ < -x := by linarith
          simp [h1, h2, h3, h4, ha, hb]
        · have ha : t₂ < -x := by linarith
          simp [h1, h2, h3, h4, ha]

lemma abs_oddFiveLevelPolicy_le {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₁₂ : c₁ ≤ c₂) (t₁ t₂ x : ℝ) :
    |oddFiveLevelPolicy t₁ t₂ c₁ c₂ x| ≤ c₂ := by
  unfold oddFiveLevelPolicy
  split_ifs <;> simp [abs_of_nonneg hc₁, abs_of_nonneg (hc₁.trans hc₁₂), hc₁₂, hc₁.trans hc₁₂]

/-- Helper splitting an integral over `Set.Ioi 0` into `(0, t₁]`, `(t₁, t₂]`, and `(t₂, ∞)`. -/
private lemma setIntegral_Ioi_zero_split {μ : Measure ℝ} {h : ℝ → ℝ}
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (hint : IntegrableOn h (Set.Ioi 0) μ) :
    ∫ x in Set.Ioi (0 : ℝ), h x ∂μ =
      (∫ x in Set.Ioc 0 t₁, h x ∂μ) + (∫ x in Set.Ioc t₁ t₂, h x ∂μ) +
        ∫ x in Set.Ioi t₂, h x ∂μ := by
  have hsub1 : Set.Ioc (0 : ℝ) t₁ ⊆ Set.Ioi 0 := Set.Ioc_subset_Ioi_self
  have hsub2 : Set.Ioi t₁ ⊆ Set.Ioi 0 := Set.Ioi_subset_Ioi ht₁
  have hsub3 : Set.Ioc t₁ t₂ ⊆ Set.Ioi t₁ := Set.Ioc_subset_Ioi_self
  have hsub4 : Set.Ioi t₂ ⊆ Set.Ioi t₁ := Set.Ioi_subset_Ioi ht₁₂
  have hu1 : Set.Ioi (0 : ℝ) = Set.Ioc 0 t₁ ∪ Set.Ioi t₁ := (Set.Ioc_union_Ioi_eq_Ioi ht₁).symm
  have hu2 : Set.Ioi t₁ = Set.Ioc t₁ t₂ ∪ Set.Ioi t₂ := (Set.Ioc_union_Ioi_eq_Ioi ht₁₂).symm
  rw [hu1, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hint.mono_set hsub1) (hint.mono_set hsub2)]
  rw [hu2, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hint.mono_set (hsub3.trans hsub2)) (hint.mono_set (hsub4.trans hsub2))]
  ring

/-- Exact closed-form half-line Stage 1 integral for `oddFiveLevelPolicy t₁ t₂ c₁ c₂`. -/
theorem stage1_Ioi_oddFiveLevelPolicy {σ t₁ t₂ : ℝ} (hσ : 0 < σ)
    (ht₁ : 0 < t₁) (ht₁₂ : t₁ < t₂) (c₁ c₂ : ℝ) :
    ∫ x in Set.Ioi (0 : ℝ), (oddFiveLevelPolicy t₁ t₂ c₁ c₂ x - x) ^ 2 ∂(stateMeasure σ) =
      σ ^ 2 / 2 +
        c₁ ^ 2 * stdNormalTail (t₁ / σ) +
        (c₂ ^ 2 - c₁ ^ 2) * stdNormalTail (t₂ / σ) -
        2 * c₁ * σ * gaussianPDFReal 0 1 (t₁ / σ) -
        2 * (c₂ - c₁) * σ * gaussianPDFReal 0 1 (t₂ / σ) := by
  have hint : IntegrableOn (fun x : ℝ ↦ (oddFiveLevelPolicy t₁ t₂ c₁ c₂ x - x) ^ 2)
      (Set.Ioi 0) (stateMeasure σ) := by
    have hM : ∀ x, |oddFiveLevelPolicy t₁ t₂ c₁ c₂ x| ≤ max |c₁| |c₂| := fun x ↦ by
      unfold oddFiveLevelPolicy
      split_ifs <;> simp [abs_nonneg]
    have hf_L2 : MemLp (oddFiveLevelPolicy t₁ t₂ c₁ c₂) 2 (stateMeasure σ) :=
      memLp_two_of_abs_le _ (measurable_oddFiveLevelPolicy t₁ t₂ c₁ c₂) hM
    exact (hf_L2.sub (memLp_id_stateMeasure σ 2)).integrable_sq.integrableOn
  rw [setIntegral_Ioi_zero_split ht₁.le ht₁₂.le hint]
  have h0 : ∫ x in Set.Ioc (0 : ℝ) t₁,
      (oddFiveLevelPolicy t₁ t₂ c₁ c₂ x - x) ^ 2 ∂(stateMeasure σ) =
      ∫ x in Set.Ioc (0 : ℝ) t₁, ((-1 : ℝ) * x + 0) ^ 2 ∂(stateMeasure σ) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    have h1 : ¬ t₂ < x := by linarith [hx.2]
    have h2 : ¬ t₁ < x := by linarith [hx.2]
    have h3 : -t₁ ≤ x := by linarith [hx.1]
    simp [oddFiveLevelPolicy, h1, h2, h3]
  have h1 : ∫ x in Set.Ioc t₁ t₂,
      (oddFiveLevelPolicy t₁ t₂ c₁ c₂ x - x) ^ 2 ∂(stateMeasure σ) =
      ∫ x in Set.Ioc t₁ t₂, ((-1 : ℝ) * x + c₁) ^ 2 ∂(stateMeasure σ) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    have ha : ¬ t₂ < x := by linarith [hx.2]
    have hb : t₁ < x := hx.1
    simp only [oddFiveLevelPolicy, ha, hb, ↓reduceIte]
    ring
  have h2 : ∫ x in Set.Ioi t₂,
      (oddFiveLevelPolicy t₁ t₂ c₁ c₂ x - x) ^ 2 ∂(stateMeasure σ) =
      ∫ x in Set.Ioi t₂, ((-1 : ℝ) * x + c₂) ^ 2 ∂(stateMeasure σ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have ha : t₂ < x := hx
    simp only [oddFiveLevelPolicy, ha, ↓reduceIte]
    ring
  rw [h0, h1, h2, stateMeasure,
    integral_Ioc_affine_sq_gaussianReal_zero hσ ht₁.le (-1) 0,
    integral_Ioc_affine_sq_gaussianReal_zero hσ ht₁₂.le (-1) c₁,
    integral_Ioi_affine_sq_gaussianReal_zero hσ t₂ (-1) c₂]
  simp only [zero_div, stdNormalTail_zero]
  ring

/-- Helper bounding a set integral of `(g y - u)² φ(y - u)` when `|g y - u| ≤ B` on `S`. -/
private lemma setIntegral_sq_sub_mul_phi_le {g : ℝ → ℝ} (hg : Measurable g)
    {S : Set ℝ} (hS : MeasurableSet S) (u B : ℝ) (hB : ∀ y ∈ S, |g y - u| ≤ B) :
    ∫ y in S, (g y - u) ^ 2 * gaussianPDFReal 0 1 (y - u) ≤
      B ^ 2 * ∫ y in S, gaussianPDFReal 0 1 (y - u) := by
  have hint_rhs : IntegrableOn (fun y : ℝ ↦ B ^ 2 * gaussianPDFReal 0 1 (y - u)) S volume :=
    ((integrable_gaussianPDFReal_zero_one_sub u).const_mul (B ^ 2)).integrableOn
  have hpt : ∀ y ∈ S, (g y - u) ^ 2 * gaussianPDFReal 0 1 (y - u) ≤
      B ^ 2 * gaussianPDFReal 0 1 (y - u) := fun y hy ↦ by
    have hsq : (g y - u) ^ 2 ≤ B ^ 2 := by
      have habs := hB y hy
      rw [← sq_abs (g y - u)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    exact mul_le_mul_of_nonneg_right hsq (gaussianPDFReal_nonneg 0 1 (y - u))
  have hint_lhs : IntegrableOn (fun y : ℝ ↦ (g y - u) ^ 2 * gaussianPDFReal 0 1 (y - u)) S volume :=
    hint_rhs.mono'
      (((hg.sub measurable_const).pow_const 2).mul
        (continuous_gaussianPDFReal_zero_one.measurable.comp
          (measurable_id.sub measurable_const))).aestronglyMeasurable
      ((ae_restrict_mem hS).mono fun y hy ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (gaussianPDFReal_nonneg ..))]
        exact hpt y hy)
  calc
    ∫ y in S, (g y - u) ^ 2 * gaussianPDFReal 0 1 (y - u)
      ≤ ∫ y in S, B ^ 2 * gaussianPDFReal 0 1 (y - u) :=
        setIntegral_mono_on hint_lhs hint_rhs hS hpt
    _ = B ^ 2 * ∫ y in S, gaussianPDFReal 0 1 (y - u) := integral_const_mul _ _

/-- Helper: integrability of `(g y - u₀)² φ(y - u)` on `ℝ` when `g` is uniformly bounded. -/
private lemma integrable_sq_sub_mul_phi_of_bounded {g : ℝ → ℝ} (hg : Measurable g)
    {M : ℝ} (hM : ∀ y, |g y| ≤ M) (u₀ u : ℝ) :
    Integrable (fun y : ℝ ↦ (g y - u₀) ^ 2 * gaussianPDFReal 0 1 (y - u)) volume := by
  refine ((integrable_gaussianPDFReal_zero_one_sub u).const_mul ((M + |u₀|) ^ 2)).mono' ?_ ?_
  · exact (((hg.sub measurable_const).pow_const 2).mul
      (continuous_gaussianPDFReal_zero_one.measurable.comp
        (measurable_id.sub measurable_const))).aestronglyMeasurable
  · refine ae_of_all _ fun y ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (gaussianPDFReal_nonneg ..))]
    have hbd : |g y - u₀| ≤ M + |u₀| := (abs_sub _ _).trans (add_le_add (hM y) le_rfl)
    have hsq : (g y - u₀) ^ 2 ≤ (M + |u₀|) ^ 2 := by
      rw [← sq_abs (g y - u₀)]
      exact pow_le_pow_left₀ (abs_nonneg _) hbd 2
    exact mul_le_mul_of_nonneg_right hsq (gaussianPDFReal_nonneg ..)

/-- Closed-form 1D upper bound on `gaussianCondRisk (oddFiveLevelPolicy s₁ s₂ c₁ c₂)` at the three
nonnegative levels `0, c₁, c₂`. -/
lemma gaussianCondRisk_oddFiveLevelPolicy_zero_le {s₁ s₂ c₁ c₂ : ℝ}
    (hs₁ : 0 < s₁) (hs₁₂ : s₁ < s₂) (hc₁ : 0 ≤ c₁) (hc₁₂ : c₁ ≤ c₂) :
    gaussianCondRisk (oddFiveLevelPolicy s₁ s₂ c₁ c₂) 0 ≤
      2 * c₁ ^ 2 * stdNormalTail s₁ + 2 * c₂ ^ 2 * stdNormalTail s₂ := by
  set g := oddFiveLevelPolicy s₁ s₂ c₁ c₂
  have hg : Measurable g := measurable_oddFiveLevelPolicy s₁ s₂ c₁ c₂
  rw [gaussianCondRisk_eq_integral_shift]
  have hint := integrable_sq_sub_mul_phi_of_bounded hg
    (abs_oddFiveLevelPolicy_le hc₁ hc₁₂ s₁ s₂) 0 0
  -- Split ℝ into (-∞, -s₂), [-s₂, -s₁), [-s₁, s₁], (s₁, s₂], (s₂, ∞)
  have hsplit : ∫ y, (g y - 0) ^ 2 * gaussianPDFReal 0 1 (y - 0) =
      (∫ y in Set.Iic (-s₂), (g y - 0) ^ 2 * gaussianPDFReal 0 1 (y - 0)) +
      (∫ y in Set.Ioc (-s₂) (-s₁), (g y - 0) ^ 2 * gaussianPDFReal 0 1 (y - 0)) +
      (∫ y in Set.Ioc (-s₁) s₁, (g y - 0) ^ 2 * gaussianPDFReal 0 1 (y - 0)) +
      (∫ y in Set.Ioc s₁ s₂, (g y - 0) ^ 2 * gaussianPDFReal 0 1 (y - 0)) +
      (∫ y in Set.Ioi s₂, (g y - 0) ^ 2 * gaussianPDFReal 0 1 (y - 0)) := by
    have hu1 : (Set.Iic (-s₂))ᶜ = Set.Ioi (-s₂) := Set.compl_Iic
    rw [← integral_add_compl measurableSet_Iic hint, hu1]
    have hu2 : Set.Ioi (-s₂) = Set.Ioc (-s₂) (-s₁) ∪ Set.Ioi (-s₁) :=
      (Set.Ioc_union_Ioi_eq_Ioi (by linarith)).symm
    have hu3 : Set.Ioi (-s₁) = Set.Ioc (-s₁) s₁ ∪ Set.Ioi s₁ :=
      (Set.Ioc_union_Ioi_eq_Ioi (by linarith)).symm
    have hu4 : Set.Ioi s₁ = Set.Ioc s₁ s₂ ∪ Set.Ioi s₂ :=
      (Set.Ioc_union_Ioi_eq_Ioi hs₁₂.le).symm
    rw [hu2, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      hint.integrableOn hint.integrableOn]
    rw [hu3, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      hint.integrableOn hint.integrableOn]
    rw [hu4, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      hint.integrableOn hint.integrableOn]
    ring
  rw [hsplit]
  have hA : ∫ y in Set.Iic (-s₂), (g y - 0) ^ 2 * gaussianPDFReal 0 1 (y - 0) ≤
      c₂ ^ 2 * stdNormalTail s₂ := by
    have h := setIntegral_sq_sub_mul_phi_le hg (S := Set.Iic (-s₂)) measurableSet_Iic 0 c₂
      fun y _ ↦ by simpa using abs_oddFiveLevelPolicy_le hc₁ hc₁₂ s₁ s₂ y
    rw [integral_Iic_gaussianPDFReal_zero_one_sub] at h
    simpa using h
  have hB : ∫ y in Set.Ioc (-s₂) (-s₁), (g y - 0) ^ 2 * gaussianPDFReal 0 1 (y - 0) ≤
      c₁ ^ 2 * stdNormalTail s₁ := by
    have h := setIntegral_sq_sub_mul_phi_le hg (S := Set.Ioc (-s₂) (-s₁)) measurableSet_Ioc 0 c₁
      fun y hy ↦ by
        have ha : ¬ s₂ < y := by linarith [hy.2]
        have hb : ¬ s₁ < y := by linarith [hy.2]
        have hd : -s₂ ≤ y := hy.1.le
        by_cases hc : -s₁ ≤ y
        · simp [g, oddFiveLevelPolicy, ha, hb, hc, hc₁]
        · simp [g, oddFiveLevelPolicy, ha, hb, hc, hd, abs_of_nonneg hc₁]
    have ht := integral_Ioc_gaussianPDFReal_zero_one_sub_le_left (a := -s₂) (b := -s₁)
      (by linarith) 0
    have hmul := mul_le_mul_of_nonneg_left ht (sq_nonneg c₁)
    simpa using h.trans hmul
  have hC : ∫ y in Set.Ioc (-s₁) s₁, (g y - 0) ^ 2 * gaussianPDFReal 0 1 (y - 0) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
    have ha : ¬ s₂ < y := by linarith [hy.2]
    have hb : ¬ s₁ < y := by linarith [hy.2]
    have hc : -s₁ ≤ y := hy.1.le
    simp [g, oddFiveLevelPolicy, ha, hb, hc]
  have hD : ∫ y in Set.Ioc s₁ s₂, (g y - 0) ^ 2 * gaussianPDFReal 0 1 (y - 0) ≤
      c₁ ^ 2 * stdNormalTail s₁ := by
    have h := setIntegral_sq_sub_mul_phi_le hg (S := Set.Ioc s₁ s₂) measurableSet_Ioc 0 c₁
      fun y hy ↦ by
        have ha : ¬ s₂ < y := by linarith [hy.2]
        have hb : s₁ < y := hy.1
        simp [g, oddFiveLevelPolicy, ha, hb, abs_of_nonneg hc₁]
    have ht := integral_Ioc_gaussianPDFReal_zero_one_sub_le_right (a := s₁) (b := s₂) hs₁₂.le 0
    have hmul := mul_le_mul_of_nonneg_left ht (sq_nonneg c₁)
    simpa using h.trans hmul
  have hE : ∫ y in Set.Ioi s₂, (g y - 0) ^ 2 * gaussianPDFReal 0 1 (y - 0) ≤
      c₂ ^ 2 * stdNormalTail s₂ := by
    have h := setIntegral_sq_sub_mul_phi_le hg (S := Set.Ioi s₂) measurableSet_Ioi 0 c₂
      fun y _ ↦ by simpa using abs_oddFiveLevelPolicy_le hc₁ hc₁₂ s₁ s₂ y
    rw [integral_Ioi_gaussianPDFReal_zero_one_sub] at h
    simpa using h
  linarith

lemma gaussianCondRisk_oddFiveLevelPolicy_c1_le {s₁ s₂ c₁ c₂ : ℝ}
    (hs₁ : 0 < s₁) (hs₁₂ : s₁ < s₂) (hc₁ : 0 ≤ c₁) (hc₁₂ : c₁ ≤ c₂) :
    gaussianCondRisk (oddFiveLevelPolicy s₁ s₂ c₁ c₂) c₁ ≤
      c₁ ^ 2 * stdNormalTail (c₁ - s₁) +
        (c₂ - c₁) ^ 2 * stdNormalTail (s₂ - c₁) +
        (c₁ + c₂) ^ 2 * stdNormalTail (c₁ + s₁) := by
  set g := oddFiveLevelPolicy s₁ s₂ c₁ c₂
  have hg : Measurable g := measurable_oddFiveLevelPolicy s₁ s₂ c₁ c₂
  rw [gaussianCondRisk_eq_integral_shift]
  have hint := integrable_sq_sub_mul_phi_of_bounded hg
    (abs_oddFiveLevelPolicy_le hc₁ hc₁₂ s₁ s₂) c₁ c₁
  -- Split ℝ into (-∞, -s₁], (-s₁, s₁], (s₁, s₂], (s₂, ∞)
  have hsplit : ∫ y, (g y - c₁) ^ 2 * gaussianPDFReal 0 1 (y - c₁) =
      (∫ y in Set.Iic (-s₁), (g y - c₁) ^ 2 * gaussianPDFReal 0 1 (y - c₁)) +
      (∫ y in Set.Ioc (-s₁) s₁, (g y - c₁) ^ 2 * gaussianPDFReal 0 1 (y - c₁)) +
      (∫ y in Set.Ioc s₁ s₂, (g y - c₁) ^ 2 * gaussianPDFReal 0 1 (y - c₁)) +
      (∫ y in Set.Ioi s₂, (g y - c₁) ^ 2 * gaussianPDFReal 0 1 (y - c₁)) := by
    have hu1 : (Set.Iic (-s₁))ᶜ = Set.Ioi (-s₁) := Set.compl_Iic
    rw [← integral_add_compl measurableSet_Iic hint, hu1]
    have hu2 : Set.Ioi (-s₁) = Set.Ioc (-s₁) s₁ ∪ Set.Ioi s₁ :=
      (Set.Ioc_union_Ioi_eq_Ioi (by linarith)).symm
    have hu3 : Set.Ioi s₁ = Set.Ioc s₁ s₂ ∪ Set.Ioi s₂ :=
      (Set.Ioc_union_Ioi_eq_Ioi hs₁₂.le).symm
    rw [hu2, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      hint.integrableOn hint.integrableOn]
    rw [hu3, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      hint.integrableOn hint.integrableOn]
    ring
  rw [hsplit]
  have hA : ∫ y in Set.Iic (-s₁), (g y - c₁) ^ 2 * gaussianPDFReal 0 1 (y - c₁) ≤
      (c₁ + c₂) ^ 2 * stdNormalTail (c₁ + s₁) := by
    have h := setIntegral_sq_sub_mul_phi_le hg (S := Set.Iic (-s₁)) measurableSet_Iic c₁ (c₁ + c₂)
      fun y _ ↦ by
        have h1 := abs_oddFiveLevelPolicy_le hc₁ hc₁₂ s₁ s₂ y
        rw [abs_le] at h1 ⊢; constructor <;> linarith
    rw [integral_Iic_gaussianPDFReal_zero_one_sub, sub_neg_eq_add] at h
    exact h
  have hB : ∫ y in Set.Ioc (-s₁) s₁, (g y - c₁) ^ 2 * gaussianPDFReal 0 1 (y - c₁) ≤
      c₁ ^ 2 * stdNormalTail (c₁ - s₁) := by
    have h := setIntegral_sq_sub_mul_phi_le hg (S := Set.Ioc (-s₁) s₁) measurableSet_Ioc c₁ c₁
      fun y hy ↦ by
        have ha : ¬ s₂ < y := by linarith [hy.2]
        have hb : ¬ s₁ < y := by linarith [hy.2]
        have hc : -s₁ ≤ y := hy.1.le
        simp [g, oddFiveLevelPolicy, ha, hb, hc, abs_of_nonneg hc₁]
    have ht := integral_Ioc_gaussianPDFReal_zero_one_sub_le_left (a := -s₁) (b := s₁)
      (by linarith) c₁
    exact h.trans (mul_le_mul_of_nonneg_left ht (sq_nonneg c₁))
  have hC : ∫ y in Set.Ioc s₁ s₂, (g y - c₁) ^ 2 * gaussianPDFReal 0 1 (y - c₁) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
    have ha : ¬ s₂ < y := by linarith [hy.2]
    have hb : s₁ < y := hy.1
    simp [g, oddFiveLevelPolicy, ha, hb]
  have hD : ∫ y in Set.Ioi s₂, (g y - c₁) ^ 2 * gaussianPDFReal 0 1 (y - c₁) ≤
      (c₂ - c₁) ^ 2 * stdNormalTail (s₂ - c₁) := by
    have h := setIntegral_sq_sub_mul_phi_le hg (S := Set.Ioi s₂) measurableSet_Ioi c₁ (c₂ - c₁)
      fun y hy ↦ by
        have ha : s₂ < y := hy
        simp [g, oddFiveLevelPolicy, ha, abs_of_nonneg (sub_nonneg.mpr hc₁₂)]
    rw [integral_Ioi_gaussianPDFReal_zero_one_sub] at h
    exact h
  linarith

lemma gaussianCondRisk_oddFiveLevelPolicy_c2_le {s₁ s₂ c₁ c₂ : ℝ}
    (hs₁₂ : s₁ < s₂) (hc₁ : 0 ≤ c₁) (hc₁₂ : c₁ ≤ c₂) :
    gaussianCondRisk (oddFiveLevelPolicy s₁ s₂ c₁ c₂) c₂ ≤
      (c₂ - c₁) ^ 2 * stdNormalTail (c₂ - s₂) +
        (2 * c₂) ^ 2 * stdNormalTail (c₂ - s₁) := by
  set g := oddFiveLevelPolicy s₁ s₂ c₁ c₂
  have hg : Measurable g := measurable_oddFiveLevelPolicy s₁ s₂ c₁ c₂
  rw [gaussianCondRisk_eq_integral_shift]
  have hint := integrable_sq_sub_mul_phi_of_bounded hg
    (abs_oddFiveLevelPolicy_le hc₁ hc₁₂ s₁ s₂) c₂ c₂
  have hsplit : ∫ y, (g y - c₂) ^ 2 * gaussianPDFReal 0 1 (y - c₂) =
      (∫ y in Set.Iic s₁, (g y - c₂) ^ 2 * gaussianPDFReal 0 1 (y - c₂)) +
      (∫ y in Set.Ioc s₁ s₂, (g y - c₂) ^ 2 * gaussianPDFReal 0 1 (y - c₂)) +
      (∫ y in Set.Ioi s₂, (g y - c₂) ^ 2 * gaussianPDFReal 0 1 (y - c₂)) := by
    have hu1 : (Set.Iic s₁)ᶜ = Set.Ioi s₁ := Set.compl_Iic
    rw [← integral_add_compl measurableSet_Iic hint, hu1]
    have hu2 : Set.Ioi s₁ = Set.Ioc s₁ s₂ ∪ Set.Ioi s₂ :=
      (Set.Ioc_union_Ioi_eq_Ioi hs₁₂.le).symm
    rw [hu2, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      hint.integrableOn hint.integrableOn]
    ring
  rw [hsplit]
  have hA : ∫ y in Set.Iic s₁, (g y - c₂) ^ 2 * gaussianPDFReal 0 1 (y - c₂) ≤
      (2 * c₂) ^ 2 * stdNormalTail (c₂ - s₁) := by
    have h := setIntegral_sq_sub_mul_phi_le hg (S := Set.Iic s₁) measurableSet_Iic c₂ (2 * c₂)
      fun y _ ↦ by
        have h1 := abs_oddFiveLevelPolicy_le hc₁ hc₁₂ s₁ s₂ y
        rw [abs_le] at h1 ⊢; constructor <;> linarith
    rw [integral_Iic_gaussianPDFReal_zero_one_sub] at h
    exact h
  have hB : ∫ y in Set.Ioc s₁ s₂, (g y - c₂) ^ 2 * gaussianPDFReal 0 1 (y - c₂) ≤
      (c₂ - c₁) ^ 2 * stdNormalTail (c₂ - s₂) := by
    have h := setIntegral_sq_sub_mul_phi_le hg (S := Set.Ioc s₁ s₂) measurableSet_Ioc c₂ (c₂ - c₁)
      fun y hy ↦ by
        have ha : ¬ s₂ < y := by linarith [hy.2]
        have hb : s₁ < y := hy.1
        simp only [g, oddFiveLevelPolicy, ha, hb, ↓reduceIte]
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hc₁₂)]
    have ht := integral_Ioc_gaussianPDFReal_zero_one_sub_le_left (a := s₁) (b := s₂) hs₁₂.le c₂
    exact h.trans (mul_le_mul_of_nonneg_left ht (sq_nonneg (c₂ - c₁)))
  have hC : ∫ y in Set.Ioi s₂, (g y - c₂) ^ 2 * gaussianPDFReal 0 1 (y - c₂) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
    have ha : s₂ < y := hy
    simp [g, oddFiveLevelPolicy, ha]
  linarith

/-- **General 5-Level Pure Step + Voronoi 1D Closed-Form Upper Bound:** for any `σ > 0`,
`0 < t₁ < t₂`, and `0 < c₁ < c₂`, pairing `oddFiveLevelPolicy t₁ t₂ c₁ c₂` with its Voronoi decoder
`oddFiveLevelPolicy (c₁ / 2) ((c₁ + c₂) / 2) c₁ c₂` admits a completely closed-form 1D upper bound
in `stdNormalTail` and `gaussianPDFReal 0 1`. -/
theorem witsenhausenCost_oddFiveLevelVoronoi_le (k : ℝ) {σ t₁ t₂ c₁ c₂ : ℝ}
    (hσ : 0 < σ) (ht₁ : 0 < t₁) (ht₁₂ : t₁ < t₂) (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂) :
    witsenhausenCost k σ (oddFiveLevelPolicy t₁ t₂ c₁ c₂)
        (oddFiveLevelPolicy (c₁ / 2) ((c₁ + c₂) / 2) c₁ c₂) ≤
      2 * (k ^ 2 * (σ ^ 2 / 2 +
          c₁ ^ 2 * stdNormalTail (t₁ / σ) +
          (c₂ ^ 2 - c₁ ^ 2) * stdNormalTail (t₂ / σ) -
          2 * c₁ * σ * gaussianPDFReal 0 1 (t₁ / σ) -
          2 * (c₂ - c₁) * σ * gaussianPDFReal 0 1 (t₂ / σ)) +
        ((1 / 2 - stdNormalTail (t₁ / σ)) *
            (2 * c₁ ^ 2 * stdNormalTail (c₁ / 2) +
              2 * c₂ ^ 2 * stdNormalTail ((c₁ + c₂) / 2)) +
          (stdNormalTail (t₁ / σ) - stdNormalTail (t₂ / σ)) *
            (c₁ ^ 2 * stdNormalTail (c₁ / 2) +
              (c₂ - c₁) ^ 2 * stdNormalTail ((c₂ - c₁) / 2) +
              (c₁ + c₂) ^ 2 * stdNormalTail (3 * c₁ / 2)) +
          stdNormalTail (t₂ / σ) *
            ((c₂ - c₁) ^ 2 * stdNormalTail ((c₂ - c₁) / 2) +
              (2 * c₂) ^ 2 * stdNormalTail (c₂ - c₁ / 2)))) := by
  set f := oddFiveLevelPolicy t₁ t₂ c₁ c₂
  set s₁ : ℝ := c₁ / 2
  set s₂ : ℝ := (c₁ + c₂) / 2
  set g := oddFiveLevelPolicy s₁ s₂ c₁ c₂
  have hs₁ : 0 < s₁ := by dsimp only [s₁]; linarith
  have hs₁₂ : s₁ < s₂ := by dsimp only [s₁, s₂]; linarith
  have hf : Measurable f := measurable_oddFiveLevelPolicy t₁ t₂ c₁ c₂
  have hg : Measurable g := measurable_oddFiveLevelPolicy s₁ s₂ c₁ c₂
  rw [witsenhausenCost_odd_eq_two_mul_Ioi k hσ.ne' hf hg
    (abs_oddFiveLevelPolicy_le hc₁.le hc₁₂.le t₁ t₂)
    (abs_oddFiveLevelPolicy_le hc₁.le hc₁₂.le s₁ s₂)
    (oddFiveLevelPolicy_neg ht₁ ht₁₂ c₁ c₂)
    (oddFiveLevelPolicy_neg hs₁ hs₁₂ c₁ c₂)]
  rw [stage1_Ioi_oddFiveLevelPolicy hσ ht₁ ht₁₂ c₁ c₂]
  have hint_s2 : IntegrableOn (fun x : ℝ ↦ gaussianCondRisk g (f x))
      (Set.Ioi 0) (stateMeasure σ) := by
    have hf_L2 : MemLp f 2 (stateMeasure σ) :=
      memLp_two_of_abs_le _ hf (abs_oddFiveLevelPolicy_le hc₁.le hc₁₂.le t₁ t₂)
    have hg_L2 : MemLp (fun p ↦ g (observation f p)) 2 (jointMeasure σ) :=
      memLp_two_of_abs_le _ (hg.comp ((hf.comp measurable_fst).add measurable_snd))
        fun p ↦ abs_oddFiveLevelPolicy_le hc₁.le hc₁₂.le s₁ s₂ _
    have hp : Integrable (fun p : ℝ × ℝ ↦ (f p.1 - g (observation f p)) ^ 2) (jointMeasure σ) :=
      ((hf_L2.comp_fst noiseMeasure).sub hg_L2).integrable_sq
    exact hp.integral_prod_left.integrableOn
  rw [setIntegral_Ioi_zero_split ht₁.le ht₁₂.le hint_s2]
  have hI0 : ∫ x in Set.Ioc (0 : ℝ) t₁, gaussianCondRisk g (f x) ∂(stateMeasure σ) =
      (1 / 2 - stdNormalTail (t₁ / σ)) * gaussianCondRisk g 0 := by
    have hcongr : ∫ x in Set.Ioc (0 : ℝ) t₁, gaussianCondRisk g (f x) ∂(stateMeasure σ) =
        ∫ _ in Set.Ioc (0 : ℝ) t₁, gaussianCondRisk g 0 * (1 : ℝ) ∂(stateMeasure σ) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
      have h1 : ¬ t₂ < x := by linarith [hx.2]
      have h2 : ¬ t₁ < x := by linarith [hx.2]
      have h3 : -t₁ ≤ x := by linarith [hx.1]
      simp [f, oddFiveLevelPolicy, h1, h2, h3]
    rw [hcongr, integral_const_mul, stateMeasure, integral_Ioc_one_gaussianReal_zero hσ ht₁.le,
      zero_div, stdNormalTail_zero, mul_comm]
  have hI1 : ∫ x in Set.Ioc t₁ t₂, gaussianCondRisk g (f x) ∂(stateMeasure σ) =
      (stdNormalTail (t₁ / σ) - stdNormalTail (t₂ / σ)) * gaussianCondRisk g c₁ := by
    have hcongr : ∫ x in Set.Ioc t₁ t₂, gaussianCondRisk g (f x) ∂(stateMeasure σ) =
        ∫ _ in Set.Ioc t₁ t₂, gaussianCondRisk g c₁ * (1 : ℝ) ∂(stateMeasure σ) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
      have h1 : ¬ t₂ < x := by linarith [hx.2]
      have h2 : t₁ < x := hx.1
      simp [f, oddFiveLevelPolicy, h1, h2]
    rw [hcongr, integral_const_mul, stateMeasure, integral_Ioc_one_gaussianReal_zero hσ ht₁₂.le,
      mul_comm]
  have hI2 : ∫ x in Set.Ioi t₂, gaussianCondRisk g (f x) ∂(stateMeasure σ) =
      stdNormalTail (t₂ / σ) * gaussianCondRisk g c₂ := by
    have hcongr : ∫ x in Set.Ioi t₂, gaussianCondRisk g (f x) ∂(stateMeasure σ) =
        ∫ _ in Set.Ioi t₂, gaussianCondRisk g c₂ * (1 : ℝ) ∂(stateMeasure σ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      have hx' : t₂ < x := hx
      simp [f, oddFiveLevelPolicy, hx']
    rw [hcongr, integral_const_mul, stateMeasure, integral_Ioi_one_gaussianReal_zero hσ t₂,
      mul_comm]
  rw [hI0, hI1, hI2]
  have hp0 : 0 ≤ 1 / 2 - stdNormalTail (t₁ / σ) := by
    have := stdNormalTail_antitone (show (0 : ℝ) ≤ t₁ / σ by positivity)
    rw [stdNormalTail_zero] at this
    linarith
  have hp1 : 0 ≤ stdNormalTail (t₁ / σ) - stdNormalTail (t₂ / σ) := by
    have := stdNormalTail_antitone (div_le_div_of_nonneg_right ht₁₂.le hσ.le)
    linarith
  have hp2 : 0 ≤ stdNormalTail (t₂ / σ) := stdNormalTail_nonneg _
  have hr0 := gaussianCondRisk_oddFiveLevelPolicy_zero_le hs₁ hs₁₂ hc₁.le hc₁₂.le
  have hr1 := gaussianCondRisk_oddFiveLevelPolicy_c1_le hs₁ hs₁₂ hc₁.le hc₁₂.le
  have hr2 := gaussianCondRisk_oddFiveLevelPolicy_c2_le hs₁₂ hc₁.le hc₁₂.le
  have hgap1 : c₁ - s₁ = c₁ / 2 := by dsimp only [s₁]; ring
  have hgap2 : s₂ - c₁ = (c₂ - c₁) / 2 := by dsimp only [s₂]; ring
  have hgap3 : c₁ + s₁ = 3 * c₁ / 2 := by dsimp only [s₁]; ring
  have hgap4 : c₂ - s₂ = (c₂ - c₁) / 2 := by dsimp only [s₂]; ring
  rw [hgap1, hgap2, hgap3] at hr1
  rw [hgap4] at hr2
  have hm0 := mul_le_mul_of_nonneg_left hr0 hp0
  have hm1 := mul_le_mul_of_nonneg_left hr1 hp1
  have hm2 := mul_le_mul_of_nonneg_left hr2 hp2
  dsimp only [s₁, s₂] at hm0 hm1 hm2
  linarith

/-! ### Part 3: 5-Piece Sloped-Step + 2-Ramp Policy & 1D Decoupling Theorems -/

/-- Strictly odd 5-piece sloped-step Stage 1 policy (bounded, flat on `|x| > t₂`):
- `a₀ * x` on `[-t₁, t₁]`,
- `a₁ * x + b₁` on `(t₁, t₂]` (and `a₁ * x - b₁` on `[-t₂, -t₁)`),
- `b₂` on `(t₂, ∞)` (and `-b₂` on `(-∞, -t₂)`). -/
noncomputable def oddFivePieceSlopedPolicy (t₁ t₂ a₀ a₁ b₁ b₂ x : ℝ) : ℝ :=
  if t₂ < x then b₂
  else if t₁ < x then a₁ * x + b₁
  else if -t₁ ≤ x then a₀ * x
  else if -t₂ ≤ x then a₁ * x - b₁
  else -b₂

@[fun_prop]
lemma measurable_oddFivePieceSlopedPolicy (t₁ t₂ a₀ a₁ b₁ b₂ : ℝ) :
    Measurable (oddFivePieceSlopedPolicy t₁ t₂ a₀ a₁ b₁ b₂) := by
  unfold oddFivePieceSlopedPolicy
  refine Measurable.ite measurableSet_Ioi measurable_const ?_
  refine Measurable.ite measurableSet_Ioi (by fun_prop) ?_
  refine Measurable.ite measurableSet_Ici (by fun_prop) ?_
  exact Measurable.ite measurableSet_Ici (by fun_prop) measurable_const

lemma oddFivePieceSlopedPolicy_neg {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ < t₂)
    (a₀ a₁ b₁ b₂ x : ℝ) :
    oddFivePieceSlopedPolicy t₁ t₂ a₀ a₁ b₁ b₂ (-x) =
      -oddFivePieceSlopedPolicy t₁ t₂ a₀ a₁ b₁ b₂ x := by
  unfold oddFivePieceSlopedPolicy
  by_cases h1 : t₂ < x
  · have ha : ¬ t₂ < -x := by linarith
    have hb : ¬ t₁ < -x := by linarith
    have hc : ¬ -t₁ ≤ -x := by linarith
    have hd : ¬ -t₂ ≤ -x := by linarith
    simp [h1, ha, hb, hc, hd]
  · by_cases h2 : t₁ < x
    · have ha : ¬ t₂ < -x := by linarith
      have hb : ¬ t₁ < -x := by linarith
      have hc : ¬ -t₁ ≤ -x := by linarith
      have hd : -t₂ ≤ -x := by linarith
      simp only [h1, h2, ha, hb, hc, hd, ↓reduceIte]
      ring
    · by_cases h3 : -t₁ ≤ x
      · have ha : ¬ t₂ < -x := by linarith
        have hb : ¬ t₁ < -x := by linarith
        have hc : -t₁ ≤ -x := by linarith
        simp only [h1, h2, h3, ha, hb, hc, ↓reduceIte]
        ring
      · by_cases h4 : -t₂ ≤ x
        · have ha : ¬ t₂ < -x := by linarith
          have hb : t₁ < -x := by linarith
          simp only [h1, h2, h3, h4, ha, hb, ↓reduceIte]
          ring
        · have ha : t₂ < -x := by linarith
          simp [h1, h2, h3, h4, ha]

lemma abs_oddFivePieceSlopedPolicy_le {t₁ t₂ a₀ a₁ b₁ b₂ : ℝ}
    (ht₁ : 0 < t₁) (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁)
    (h0 : a₀ * t₁ ≤ b₂) (h1 : a₁ * t₂ + b₁ ≤ b₂) (x : ℝ) :
    |oddFivePieceSlopedPolicy t₁ t₂ a₀ a₁ b₁ b₂ x| ≤ b₂ := by
  have hb₂ : 0 ≤ b₂ := (mul_nonneg ha₀ ht₁.le).trans h0
  unfold oddFivePieceSlopedPolicy
  by_cases hx1 : t₂ < x
  · simp [hx1, abs_of_nonneg hb₂]
  · by_cases hx2 : t₁ < x
    · simp only [hx1, hx2, ↓reduceIte]
      rw [abs_of_nonneg (by nlinarith)]
      nlinarith
    · by_cases hx3 : -t₁ ≤ x
      · simp only [hx1, hx2, hx3, ↓reduceIte]
        rw [abs_mul, abs_of_nonneg ha₀]
        have habs : |x| ≤ t₁ := abs_le.mpr ⟨hx3, not_lt.mp hx2⟩
        exact (mul_le_mul_of_nonneg_left habs ha₀).trans h0
      · by_cases hx4 : -t₂ ≤ x
        · simp only [hx1, hx2, hx3, hx4, ↓reduceIte]
          rw [abs_le]
          constructor <;> nlinarith
        · simp [hx1, hx2, hx3, hx4, abs_of_nonneg hb₂]

/-- Strictly odd piecewise-affine 2-ramp Stage 2 policy:
- `0` on `[-y₁L, y₁L]`,
- linear ramp from `g₁L` to `g₁R` on `(y₁L, y₁R]` (and odd mirror on `[-y₁R, -y₁L)`),
- `d₁` on `(y₁R, y₂L]` (and `-d₁` on `[-y₂L, -y₁R)`),
- linear ramp from `g₂L` to `g₂R` on `(y₂L, y₂R]` (and odd mirror on `[-y₂R, -y₂L)`),
- `d₂` on `(y₂R, ∞)` (and `-d₂` on `(-∞, -y₂R)`). -/
noncomputable def oddTwoRampPolicy (y₁L y₁R y₂L y₂R g₁L g₁R d₁ g₂L g₂R d₂ y : ℝ) : ℝ :=
  let sl₁ := (g₁R - g₁L) / (y₁R - y₁L)
  let int₁ := g₁L - sl₁ * y₁L
  let sl₂ := (g₂R - g₂L) / (y₂R - y₂L)
  let int₂ := g₂L - sl₂ * y₂L
  if y₂R < y then d₂
  else if y₂L < y then sl₂ * y + int₂
  else if y₁R < y then d₁
  else if y₁L < y then sl₁ * y + int₁
  else if -y₁L ≤ y then 0
  else if -y₁R ≤ y then sl₁ * y - int₁
  else if -y₂L ≤ y then -d₁
  else if -y₂R ≤ y then sl₂ * y - int₂
  else -d₂

@[fun_prop]
lemma measurable_oddTwoRampPolicy (y₁L y₁R y₂L y₂R g₁L g₁R d₁ g₂L g₂R d₂ : ℝ) :
    Measurable (oddTwoRampPolicy y₁L y₁R y₂L y₂R g₁L g₁R d₁ g₂L g₂R d₂) := by
  unfold oddTwoRampPolicy
  dsimp only
  refine Measurable.ite measurableSet_Ioi measurable_const ?_
  refine Measurable.ite measurableSet_Ioi (by fun_prop) ?_
  refine Measurable.ite measurableSet_Ioi measurable_const ?_
  refine Measurable.ite measurableSet_Ioi (by fun_prop) ?_
  refine Measurable.ite measurableSet_Ici measurable_const ?_
  refine Measurable.ite measurableSet_Ici (by fun_prop) ?_
  refine Measurable.ite measurableSet_Ici measurable_const ?_
  exact Measurable.ite measurableSet_Ici (by fun_prop) measurable_const

lemma oddTwoRampPolicy_neg {y₁L y₁R y₂L y₂R : ℝ}
    (h1 : 0 < y₁L) (h2 : y₁L < y₁R) (h3 : y₁R < y₂L) (h4 : y₂L < y₂R)
    (g₁L g₁R d₁ g₂L g₂R d₂ y : ℝ) :
    oddTwoRampPolicy y₁L y₁R y₂L y₂R g₁L g₁R d₁ g₂L g₂R d₂ (-y) =
      -oddTwoRampPolicy y₁L y₁R y₂L y₂R g₁L g₁R d₁ g₂L g₂R d₂ y := by
  unfold oddTwoRampPolicy
  dsimp only
  by_cases a1 : y₂R < y
  · simp [a1, show ¬ y₂R < -y by linarith, show ¬ y₂L < -y by linarith,
      show ¬ y₁R < -y by linarith, show ¬ y₁L < -y by linarith,
      show ¬ -y₁L ≤ -y by linarith, show ¬ -y₁R ≤ -y by linarith,
      show ¬ -y₂L ≤ -y by linarith, show ¬ -y₂R ≤ -y by linarith]
  · by_cases a2 : y₂L < y
    · simp only [a1, a2, show ¬ y₂R < -y by linarith, show ¬ y₂L < -y by linarith,
        show ¬ y₁R < -y by linarith, show ¬ y₁L < -y by linarith,
        show ¬ -y₁L ≤ -y by linarith, show ¬ -y₁R ≤ -y by linarith,
        show ¬ -y₂L ≤ -y by linarith, show -y₂R ≤ -y by linarith, ↓reduceIte]
      ring
    · by_cases a3 : y₁R < y
      · simp [a1, a2, a3, show ¬ y₂R < -y by linarith, show ¬ y₂L < -y by linarith,
          show ¬ y₁R < -y by linarith, show ¬ y₁L < -y by linarith,
          show ¬ -y₁L ≤ -y by linarith, show ¬ -y₁R ≤ -y by linarith,
          show -y₂L ≤ -y by linarith]
      · by_cases a4 : y₁L < y
        · simp only [a1, a2, a3, a4, show ¬ y₂R < -y by linarith, show ¬ y₂L < -y by linarith,
            show ¬ y₁R < -y by linarith, show ¬ y₁L < -y by linarith,
            show ¬ -y₁L ≤ -y by linarith, show -y₁R ≤ -y by linarith, ↓reduceIte]
          ring
        · by_cases a5 : -y₁L ≤ y
          · simp [a1, a2, a3, a4, a5, show ¬ y₂R < -y by linarith, show ¬ y₂L < -y by linarith,
              show ¬ y₁R < -y by linarith, show ¬ y₁L < -y by linarith,
              show -y₁L ≤ -y by linarith]
          · by_cases a6 : -y₁R ≤ y
            · simp only [a1, a2, a3, a4, a5, a6, show ¬ y₂R < -y by linarith,
                show ¬ y₂L < -y by linarith, show ¬ y₁R < -y by linarith,
                show y₁L < -y by linarith, ↓reduceIte]
              ring
            · by_cases a7 : -y₂L ≤ y
              · simp [a1, a2, a3, a4, a5, a6, a7, show ¬ y₂R < -y by linarith,
                  show ¬ y₂L < -y by linarith, show y₁R < -y by linarith]
              · by_cases a8 : -y₂R ≤ y
                · simp only [a1, a2, a3, a4, a5, a6, a7, a8, show ¬ y₂R < -y by linarith,
                    show y₂L < -y by linarith, ↓reduceIte]
                  ring
                · simp [a1, a2, a3, a4, a5, a6, a7, a8, show y₂R < -y by linarith]

lemma abs_oddTwoRampPolicy_le {y₁L y₁R y₂L y₂R g₁L g₁R d₁ g₂L g₂R d₂ : ℝ}
    (h2 : y₁L < y₁R) (h4 : y₂L < y₂R)
    (hg1 : 0 ≤ g₁L) (hg12 : g₁L ≤ g₁R) (hd1 : g₁R ≤ d₁)
    (hg2 : d₁ ≤ g₂L) (hg22 : g₂L ≤ g₂R) (hd2 : g₂R ≤ d₂) (y : ℝ) :
    |oddTwoRampPolicy y₁L y₁R y₂L y₂R g₁L g₁R d₁ g₂L g₂R d₂ y| ≤ d₂ := by
  have hd2_nn : 0 ≤ d₂ := by linarith
  have hsl1_nn : 0 ≤ (g₁R - g₁L) / (y₁R - y₁L) := div_nonneg (by linarith) (by linarith)
  have hsl2_nn : 0 ≤ (g₂R - g₂L) / (y₂R - y₂L) := div_nonneg (by linarith) (by linarith)
  have hramp1 : ∀ t ∈ Set.Icc y₁L y₁R,
      g₁L ≤ (g₁R - g₁L) / (y₁R - y₁L) * t + (g₁L - (g₁R - g₁L) / (y₁R - y₁L) * y₁L) ∧
      (g₁R - g₁L) / (y₁R - y₁L) * t + (g₁L - (g₁R - g₁L) / (y₁R - y₁L) * y₁L) ≤ g₁R := by
    intro t ht
    have hpos : 0 < y₁R - y₁L := by linarith
    constructor
    · have : 0 ≤ (g₁R - g₁L) / (y₁R - y₁L) * (t - y₁L) := mul_nonneg hsl1_nn (by linarith [ht.1])
      linarith
    · have : (g₁R - g₁L) / (y₁R - y₁L) * (t - y₁L) ≤ (g₁R - g₁L) / (y₁R - y₁L) * (y₁R - y₁L) :=
        mul_le_mul_of_nonneg_left (by linarith [ht.2]) hsl1_nn
      rw [div_mul_cancel₀ _ hpos.ne'] at this
      linarith
  have hramp2 : ∀ t ∈ Set.Icc y₂L y₂R,
      g₂L ≤ (g₂R - g₂L) / (y₂R - y₂L) * t + (g₂L - (g₂R - g₂L) / (y₂R - y₂L) * y₂L) ∧
      (g₂R - g₂L) / (y₂R - y₂L) * t + (g₂L - (g₂R - g₂L) / (y₂R - y₂L) * y₂L) ≤ g₂R := by
    intro t ht
    have hpos : 0 < y₂R - y₂L := by linarith
    constructor
    · have : 0 ≤ (g₂R - g₂L) / (y₂R - y₂L) * (t - y₂L) := mul_nonneg hsl2_nn (by linarith [ht.1])
      linarith
    · have : (g₂R - g₂L) / (y₂R - y₂L) * (t - y₂L) ≤ (g₂R - g₂L) / (y₂R - y₂L) * (y₂R - y₂L) :=
        mul_le_mul_of_nonneg_left (by linarith [ht.2]) hsl2_nn
      rw [div_mul_cancel₀ _ hpos.ne'] at this
      linarith
  unfold oddTwoRampPolicy
  dsimp only
  by_cases a1 : y₂R < y
  · simp [a1, abs_of_nonneg hd2_nn]
  · by_cases a2 : y₂L < y
    · simp only [a1, a2, ↓reduceIte]
      have h := hramp2 y ⟨a2.le, not_lt.mp a1⟩
      rw [abs_le]; constructor <;> linarith
    · by_cases a3 : y₁R < y
      · simp only [a1, a2, a3, ↓reduceIte]
        rw [abs_le]; constructor <;> linarith
      · by_cases a4 : y₁L < y
        · simp only [a1, a2, a3, a4, ↓reduceIte]
          have h := hramp1 y ⟨a4.le, not_lt.mp a3⟩
          rw [abs_le]; constructor <;> linarith
        · by_cases a5 : -y₁L ≤ y
          · simp [a1, a2, a3, a4, a5, hd2_nn]
          · by_cases a6 : -y₁R ≤ y
            · simp only [a1, a2, a3, a4, a5, a6, ↓reduceIte]
              have h := hramp1 (-y) ⟨by linarith, by linarith⟩
              rw [abs_le]; constructor <;> linarith
            · by_cases a7 : -y₂L ≤ y
              · simp only [a1, a2, a3, a4, a5, a6, a7, ↓reduceIte]
                rw [abs_le]; constructor <;> linarith
              · by_cases a8 : -y₂R ≤ y
                · simp only [a1, a2, a3, a4, a5, a6, a7, a8, ↓reduceIte]
                  have h := hramp2 (-y) ⟨by linarith, by linarith⟩
                  rw [abs_le]; constructor <;> linarith
                · simp [a1, a2, a3, a4, a5, a6, a7, a8, abs_of_nonneg hd2_nn]

/-- Unified core of the 1D decoupled branch tail bound, parameterized by a pointwise decoupling
inequality and the nonnegativity of the cross-term product. -/
private lemma setIntegral_Ioc_tail_le_aux {σ xL xR a b u₀ M : ℝ} {g : ℝ → ℝ} {S : Set ℝ}
    (hxLR : xL < xR) (ha : 0 < a)
    (hg : Measurable g) (hS : MeasurableSet S)
    (hu₀L : a * xL + b ≤ u₀) (hu₀R : u₀ ≤ a * xR + b)
    (hSM : ∀ y ∈ S, |g y| ≤ M)
    (hpt_dec : ∀ u ∈ Set.Icc (a * xL + b) (a * xR + b), ∀ y ∈ S,
      (g y - u) ^ 2 * gaussianPDFReal 0 1 (y - u) ≤
        (g y - u₀) ^ 2 *
            (((a * xR + b - u) / (a * xR + b - (a * xL + b))) *
                gaussianPDFReal 0 1 (y - (a * xL + b)) +
              ((u - (a * xL + b)) / (a * xR + b - (a * xL + b))) *
                gaussianPDFReal 0 1 (y - (a * xR + b))) +
          ((u - u₀) ^ 2 - 2 * (g y - u₀) * (u - u₀)) * gaussianPDFReal 0 1 (y - u₀))
    (hcross : 0 ≤
      (a * (∫ x in Set.Ioc xL xR, x ∂(stateMeasure σ)) +
        b * (∫ _ in Set.Ioc xL xR, (1 : ℝ) ∂(stateMeasure σ)) -
        u₀ * (∫ _ in Set.Ioc xL xR, (1 : ℝ) ∂(stateMeasure σ))) *
      (∫ y in S, (g y - u₀) * gaussianPDFReal 0 1 (y - u₀))) :
    ∫ x in Set.Ioc xL xR,
        (∫ y in S, (g y - (a * x + b)) ^ 2 * gaussianPDFReal 0 1 (y - (a * x + b)))
        ∂(stateMeasure σ) ≤
      ((xR * (∫ _ in Set.Ioc xL xR, (1 : ℝ) ∂(stateMeasure σ)) -
          ∫ x in Set.Ioc xL xR, x ∂(stateMeasure σ)) / (xR - xL)) *
          (∫ y in S, (g y - u₀) ^ 2 * gaussianPDFReal 0 1 (y - (a * xL + b))) +
      (((∫ x in Set.Ioc xL xR, x ∂(stateMeasure σ)) -
          xL * (∫ _ in Set.Ioc xL xR, (1 : ℝ) ∂(stateMeasure σ))) / (xR - xL)) *
          (∫ y in S, (g y - u₀) ^ 2 * gaussianPDFReal 0 1 (y - (a * xR + b))) +
      (∫ x in Set.Ioc xL xR, (a * x + b - u₀) ^ 2 ∂(stateMeasure σ)) *
          (∫ y in S, gaussianPDFReal 0 1 (y - u₀)) := by
  set uL : ℝ := a * xL + b
  set uR : ℝ := a * xR + b
  have huLR : uL < uR := by dsimp only [uL, uR]; nlinarith
  set B : ℝ := |M| + |uL| + |uR| + |u₀| + 1
  have hB_g : ∀ y ∈ S, ∀ u ∈ Set.Icc uL uR, |g y - u| ≤ B := fun y hy u hu ↦ by
    have h1 := hSM y hy
    have h2 : |u| ≤ |uL| + |uR| := by
      rw [abs_le]
      constructor
      · linarith [hu.1, neg_abs_le uL, abs_nonneg uR]
      · linarith [hu.2, le_abs_self uR, abs_nonneg uL]
    calc
      |g y - u| ≤ |g y| + |u| := abs_sub _ _
      _ ≤ M + (|uL| + |uR|) := add_le_add h1 h2
      _ ≤ B := by dsimp only [B]; linarith [le_abs_self M, abs_nonneg u₀]
  have hint_sq_phi : ∀ u ∈ Set.Icc uL uR, ∀ v ∈ Set.Icc uL uR,
      IntegrableOn (fun y : ℝ ↦ (g y - u) ^ 2 * gaussianPDFReal 0 1 (y - v)) S volume := by
    intro u hu v _
    refine ((integrable_gaussianPDFReal_zero_one_sub v).const_mul (B ^ 2)).integrableOn.mono' ?_ ?_
    · exact (((hg.sub measurable_const).pow_const 2).mul
        (continuous_gaussianPDFReal_zero_one.measurable.comp
          (measurable_id.sub measurable_const))).aestronglyMeasurable
    · refine (ae_restrict_mem hS).mono fun y hy ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (gaussianPDFReal_nonneg ..))]
      have hsq : (g y - u) ^ 2 ≤ B ^ 2 := by
        rw [← sq_abs (g y - u)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hB_g y hy u hu) 2
      exact mul_le_mul_of_nonneg_right hsq (gaussianPDFReal_nonneg ..)
  have hint_lin_phi : IntegrableOn
      (fun y : ℝ ↦ (g y - u₀) * gaussianPDFReal 0 1 (y - u₀)) S volume := by
    refine ((integrable_gaussianPDFReal_zero_one_sub u₀).const_mul B).integrableOn.mono' ?_ ?_
    · exact ((hg.sub measurable_const).mul
        (continuous_gaussianPDFReal_zero_one.measurable.comp
          (measurable_id.sub measurable_const))).aestronglyMeasurable
    · refine (ae_restrict_mem hS).mono fun y hy ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg ..)]
      exact mul_le_mul_of_nonneg_right (hB_g y hy u₀ ⟨hu₀L, hu₀R⟩) (gaussianPDFReal_nonneg ..)
  set IL : ℝ := ∫ y in S, (g y - u₀) ^ 2 * gaussianPDFReal 0 1 (y - uL)
  set IR : ℝ := ∫ y in S, (g y - u₀) ^ 2 * gaussianPDFReal 0 1 (y - uR)
  set IP : ℝ := ∫ y in S, gaussianPDFReal 0 1 (y - u₀)
  set IC : ℝ := ∫ y in S, (g y - u₀) * gaussianPDFReal 0 1 (y - u₀)
  have hpt_x : ∀ x ∈ Set.Ioc xL xR,
      ∫ y in S, (g y - (a * x + b)) ^ 2 * gaussianPDFReal 0 1 (y - (a * x + b)) ≤
        ((xR - x) / (xR - xL)) * IL + ((x - xL) / (xR - xL)) * IR +
          (a * x + b - u₀) ^ 2 * IP - 2 * (a * x + b - u₀) * IC := by
    intro x hx
    set u : ℝ := a * x + b
    have hu : u ∈ Set.Icc uL uR := ⟨by dsimp only [u, uL]; nlinarith [hx.1],
      by dsimp only [u, uR]; nlinarith [hx.2]⟩
    have hwL : (uR - u) / (uR - uL) = (xR - x) / (xR - xL) := by
      dsimp only [u, uL, uR]
      rw [show a * xR + b - (a * x + b) = a * (xR - x) by ring,
        show a * xR + b - (a * xL + b) = a * (xR - xL) by ring, mul_div_mul_left _ _ ha.ne']
    have hwR : (u - uL) / (uR - uL) = (x - xL) / (xR - xL) := by
      dsimp only [u, uL, uR]
      rw [show a * x + b - (a * xL + b) = a * (x - xL) by ring,
        show a * xR + b - (a * xL + b) = a * (xR - xL) by ring, mul_div_mul_left _ _ ha.ne']
    have h1 := hint_sq_phi u₀ ⟨hu₀L, hu₀R⟩ uL ⟨le_rfl, huLR.le⟩
    have h2 := hint_sq_phi u₀ ⟨hu₀L, hu₀R⟩ uR ⟨huLR.le, le_rfl⟩
    have h3 : IntegrableOn (fun y : ℝ ↦ gaussianPDFReal 0 1 (y - u₀)) S volume :=
      (integrable_gaussianPDFReal_zero_one_sub u₀).integrableOn
    have h12 : IntegrableOn (fun y : ℝ ↦
        ((xR - x) / (xR - xL)) * ((g y - u₀) ^ 2 * gaussianPDFReal 0 1 (y - uL)) +
        ((x - xL) / (xR - xL)) * ((g y - u₀) ^ 2 * gaussianPDFReal 0 1 (y - uR))) S volume :=
      (h1.const_mul _).add (h2.const_mul _)
    have h34 : IntegrableOn (fun y : ℝ ↦
        (u - u₀) ^ 2 * gaussianPDFReal 0 1 (y - u₀) -
        (2 * (u - u₀)) * ((g y - u₀) * gaussianPDFReal 0 1 (y - u₀))) S volume :=
      (h3.const_mul _).sub (hint_lin_phi.const_mul _)
    have hrhs_int : IntegrableOn (fun y : ℝ ↦
        (((xR - x) / (xR - xL)) * ((g y - u₀) ^ 2 * gaussianPDFReal 0 1 (y - uL)) +
         ((x - xL) / (xR - xL)) * ((g y - u₀) ^ 2 * gaussianPDFReal 0 1 (y - uR))) +
        ((u - u₀) ^ 2 * gaussianPDFReal 0 1 (y - u₀) -
         (2 * (u - u₀)) * ((g y - u₀) * gaussianPDFReal 0 1 (y - u₀)))) S volume :=
      h12.add h34
    have hmono := setIntegral_mono_on (hint_sq_phi u hu u hu) hrhs_int hS fun y hy ↦ by
      have hdec := hpt_dec u hu y hy
      rw [hwL, hwR] at hdec
      linarith
    refine hmono.trans_eq ?_
    rw [integral_add h12 h34, integral_add (h1.const_mul _) (h2.const_mul _),
      integral_sub (h3.const_mul _) (hint_lin_phi.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
    ring
  have hX : MemLp (id : ℝ → ℝ) 2 (stateMeasure σ) := memLp_id_stateMeasure σ 2
  have h1_int : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioc xL xR) (stateMeasure σ) :=
    (integrable_const _).integrableOn
  have hx_int : IntegrableOn (fun x : ℝ ↦ x) (Set.Ioc xL xR) (stateMeasure σ) :=
    (hX.integrable one_le_two).integrableOn
  have hsq_int : IntegrableOn (fun x : ℝ ↦ (a * x + b - u₀) ^ 2)
      (Set.Ioc xL xR) (stateMeasure σ) :=
    (((hX.const_mul a).add (memLp_const b)).sub (memLp_const u₀)).integrable_sq.integrableOn
  have hlin_int : IntegrableOn (fun x : ℝ ↦ a * x + b - u₀)
      (Set.Ioc xL xR) (stateMeasure σ) := by
    have hrew : (fun x : ℝ ↦ a * x + b - u₀) = fun x ↦ (a * x + b * (1 : ℝ)) - u₀ * (1 : ℝ) := by
      ext x; ring
    rw [hrew]
    exact ((hx_int.const_mul a).add (h1_int.const_mul b)).sub (h1_int.const_mul u₀)
  have htermL_int : IntegrableOn (fun x : ℝ ↦ ((xR - x) / (xR - xL)) * IL)
      (Set.Ioc xL xR) (stateMeasure σ) := by
    have hrew : (fun x : ℝ ↦ ((xR - x) / (xR - xL)) * IL) =
        fun x ↦ (xR * IL / (xR - xL)) * (1 : ℝ) - (IL / (xR - xL)) * x := by
      ext x; ring
    rw [hrew]
    exact (h1_int.const_mul _).sub (hx_int.const_mul _)
  have htermR_int : IntegrableOn (fun x : ℝ ↦ ((x - xL) / (xR - xL)) * IR)
      (Set.Ioc xL xR) (stateMeasure σ) := by
    have hrew : (fun x : ℝ ↦ ((x - xL) / (xR - xL)) * IR) =
        fun x ↦ (IR / (xR - xL)) * x - (xL * IR / (xR - xL)) * (1 : ℝ) := by
      ext x; ring
    rw [hrew]
    exact (hx_int.const_mul _).sub (h1_int.const_mul _)
  have hrhs_x_int : IntegrableOn (fun x : ℝ ↦
      ((xR - x) / (xR - xL)) * IL + ((x - xL) / (xR - xL)) * IR +
        (a * x + b - u₀) ^ 2 * IP - 2 * (a * x + b - u₀) * IC)
      (Set.Ioc xL xR) (stateMeasure σ) := by
    have hrew : (fun x : ℝ ↦
        ((xR - x) / (xR - xL)) * IL + ((x - xL) / (xR - xL)) * IR +
          (a * x + b - u₀) ^ 2 * IP - 2 * (a * x + b - u₀) * IC) =
        fun x ↦ (((xR - x) / (xR - xL)) * IL + ((x - xL) / (xR - xL)) * IR +
          IP * (a * x + b - u₀) ^ 2) - (2 * IC) * (a * x + b - u₀) := by
      ext x; ring
    rw [hrew]
    exact ((htermL_int.add htermR_int).add (hsq_int.const_mul IP)).sub
      (hlin_int.const_mul (2 * IC))
  have hlhs_x_int : IntegrableOn (fun x : ℝ ↦
      ∫ y in S, (g y - (a * x + b)) ^ 2 * gaussianPDFReal 0 1 (y - (a * x + b)))
      (Set.Ioc xL xR) (stateMeasure σ) := by
    have hmeas_2d : Measurable fun p : ℝ × ℝ ↦
        S.indicator (fun y ↦ (g y - (a * p.1 + b)) ^ 2 *
          gaussianPDFReal 0 1 (y - (a * p.1 + b))) p.2 := by
      have h1 : Measurable fun p : ℝ × ℝ ↦
          (g p.2 - (a * p.1 + b)) ^ 2 * gaussianPDFReal 0 1 (p.2 - (a * p.1 + b)) :=
        (((hg.comp measurable_snd).sub ((measurable_const.mul measurable_fst).add
          measurable_const)).pow_const 2).mul
          (continuous_gaussianPDFReal_zero_one.measurable.comp
            (measurable_snd.sub ((measurable_const.mul measurable_fst).add measurable_const)))
      exact h1.indicator (measurable_snd hS)
    have hmeas_x : StronglyMeasurable fun x : ℝ ↦
        ∫ y in S, (g y - (a * x + b)) ^ 2 * gaussianPDFReal 0 1 (y - (a * x + b)) := by
      have heq : (fun x : ℝ ↦
          ∫ y in S, (g y - (a * x + b)) ^ 2 * gaussianPDFReal 0 1 (y - (a * x + b))) =
          fun x ↦ ∫ y, S.indicator (fun t ↦ (g t - (a * x + b)) ^ 2 *
            gaussianPDFReal 0 1 (t - (a * x + b))) y := by
        ext x; rw [integral_indicator hS]
      rw [heq]
      exact hmeas_2d.stronglyMeasurable.integral_prod_right
    refine ((integrable_const (B ^ 2)).integrableOn).mono' hmeas_x.aestronglyMeasurable ?_
    refine (ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ ?_
    have hu : a * x + b ∈ Set.Icc uL uR := ⟨by dsimp only [uL]; nlinarith [hx.1],
      by dsimp only [uR]; nlinarith [hx.2]⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (setIntegral_nonneg hS fun y _ ↦
      mul_nonneg (sq_nonneg _) (gaussianPDFReal_nonneg ..))]
    have hle := setIntegral_sq_sub_mul_phi_le hg hS (a * x + b) B fun y hy ↦ hB_g y hy _ hu
    have hprob : ∫ y in S, gaussianPDFReal 0 1 (y - (a * x + b)) ≤ 1 := by
      calc
        ∫ y in S, gaussianPDFReal 0 1 (y - (a * x + b))
          ≤ ∫ y, gaussianPDFReal 0 1 (y - (a * x + b)) :=
            setIntegral_le_integral (integrable_gaussianPDFReal_zero_one_sub _)
              (ae_of_all _ fun _ ↦ gaussianPDFReal_nonneg ..)
        _ = ∫ y, gaussianPDFReal 0 1 y :=
            integral_sub_right_eq_self (gaussianPDFReal 0 1) (a * x + b)
        _ = 1 := integral_gaussianPDFReal_eq_one 0 one_ne_zero
    nlinarith [sq_nonneg B]
  have hmono_x := setIntegral_mono_on hlhs_x_int hrhs_x_int measurableSet_Ioc hpt_x
  have hL_eval : ∫ x in Set.Ioc xL xR, ((xR - x) / (xR - xL)) * IL ∂(stateMeasure σ) =
      ((xR * (∫ _ in Set.Ioc xL xR, (1 : ℝ) ∂(stateMeasure σ)) -
        ∫ x in Set.Ioc xL xR, x ∂(stateMeasure σ)) / (xR - xL)) * IL := by
    have hrew : (fun x : ℝ ↦ ((xR - x) / (xR - xL)) * IL) =
        fun x ↦ (xR * IL / (xR - xL)) * (1 : ℝ) - (IL / (xR - xL)) * x := by
      ext x; ring
    rw [hrew, integral_sub (h1_int.const_mul _) (hx_int.const_mul _),
      integral_const_mul, integral_const_mul]
    ring
  have hR_eval : ∫ x in Set.Ioc xL xR, ((x - xL) / (xR - xL)) * IR ∂(stateMeasure σ) =
      (((∫ x in Set.Ioc xL xR, x ∂(stateMeasure σ)) -
        xL * (∫ _ in Set.Ioc xL xR, (1 : ℝ) ∂(stateMeasure σ))) / (xR - xL)) * IR := by
    have hrew : (fun x : ℝ ↦ ((x - xL) / (xR - xL)) * IR) =
        fun x ↦ (IR / (xR - xL)) * x - (xL * IR / (xR - xL)) * (1 : ℝ) := by
      ext x; ring
    rw [hrew, integral_sub (hx_int.const_mul _) (h1_int.const_mul _),
      integral_const_mul, integral_const_mul]
    ring
  have hlin_eval : ∫ x in Set.Ioc xL xR, (a * x + b - u₀) ∂(stateMeasure σ) =
      a * (∫ x in Set.Ioc xL xR, x ∂(stateMeasure σ)) +
        b * (∫ _ in Set.Ioc xL xR, (1 : ℝ) ∂(stateMeasure σ)) -
        u₀ * (∫ _ in Set.Ioc xL xR, (1 : ℝ) ∂(stateMeasure σ)) := by
    have hab_int : IntegrableOn (fun x : ℝ ↦ a * x + b * (1 : ℝ))
        (Set.Ioc xL xR) (stateMeasure σ) := (hx_int.const_mul a).add (h1_int.const_mul b)
    have hrew : (fun x : ℝ ↦ a * x + b - u₀) =
        fun x ↦ (a * x + b * (1 : ℝ)) - u₀ * (1 : ℝ) := by
      ext x; ring
    rw [hrew, integral_sub hab_int (h1_int.const_mul u₀),
      integral_add (hx_int.const_mul a) (h1_int.const_mul b),
      integral_const_mul, integral_const_mul, integral_const_mul]
  have hcross_nn : 0 ≤ 2 * (∫ x in Set.Ioc xL xR, (a * x + b - u₀) ∂(stateMeasure σ)) * IC := by
    rw [hlin_eval, mul_assoc]
    exact mul_nonneg (by norm_num) hcross
  have heval_rhs : ∫ x in Set.Ioc xL xR,
      (((xR - x) / (xR - xL)) * IL + ((x - xL) / (xR - xL)) * IR +
        (a * x + b - u₀) ^ 2 * IP - 2 * (a * x + b - u₀) * IC) ∂(stateMeasure σ) =
      ((xR * (∫ _ in Set.Ioc xL xR, (1 : ℝ) ∂(stateMeasure σ)) -
          ∫ x in Set.Ioc xL xR, x ∂(stateMeasure σ)) / (xR - xL)) * IL +
      (((∫ x in Set.Ioc xL xR, x ∂(stateMeasure σ)) -
          xL * (∫ _ in Set.Ioc xL xR, (1 : ℝ) ∂(stateMeasure σ))) / (xR - xL)) * IR +
      (∫ x in Set.Ioc xL xR, (a * x + b - u₀) ^ 2 ∂(stateMeasure σ)) * IP -
      2 * (∫ x in Set.Ioc xL xR, (a * x + b - u₀) ∂(stateMeasure σ)) * IC := by
    have hLR_int : IntegrableOn (fun x : ℝ ↦
        ((xR - x) / (xR - xL)) * IL + ((x - xL) / (xR - xL)) * IR)
        (Set.Ioc xL xR) (stateMeasure σ) := htermL_int.add htermR_int
    have hLRP_int : IntegrableOn (fun x : ℝ ↦
        (((xR - x) / (xR - xL)) * IL + ((x - xL) / (xR - xL)) * IR) +
          IP * (a * x + b - u₀) ^ 2)
        (Set.Ioc xL xR) (stateMeasure σ) := hLR_int.add (hsq_int.const_mul IP)
    have hrew : (fun x : ℝ ↦
        ((xR - x) / (xR - xL)) * IL + ((x - xL) / (xR - xL)) * IR +
          (a * x + b - u₀) ^ 2 * IP - 2 * (a * x + b - u₀) * IC) =
        fun x ↦ (((xR - x) / (xR - xL)) * IL + ((x - xL) / (xR - xL)) * IR +
          IP * (a * x + b - u₀) ^ 2) - (2 * IC) * (a * x + b - u₀) := by
      ext x; ring
    rw [hrew, integral_sub hLRP_int (hlin_int.const_mul (2 * IC)),
      integral_add hLR_int (hsq_int.const_mul IP),
      integral_add htermL_int htermR_int,
      hL_eval, hR_eval, integral_const_mul, integral_const_mul]
    ring
  rw [heval_rhs] at hmono_x
  linarith

/-- **Master 1D Decoupled Branch Tail Bound (right side):**
On an affine branch `u(x) = a * x + b` (`a > 0`) over `x ∈ (xL, xR]` with range `[uL, uR]`,
for any measurable set `S ⊆ [uR + 1, ∞)` where `uR ≤ g y ≤ M` and any anchor `u₀ ∈ [uL, uR]`
lying at or below the branch mean (`u₀ * m₀ ≤ a * m₁ + b * m₀`), the 2D branch-tail integral
decouples into a pure 1D linear combination of endpoint integrals plus variance times tail mass. -/
theorem setIntegral_Ioc_tail_le_right {σ xL xR a b u₀ M : ℝ} {g : ℝ → ℝ} {S : Set ℝ}
    (hxLR : xL < xR) (ha : 0 < a)
    (hg : Measurable g) (hS : MeasurableSet S)
    (hu₀L : a * xL + b ≤ u₀) (hu₀R : u₀ ≤ a * xR + b)
    (hSy : ∀ y ∈ S, (a * xR + b) + 1 ≤ y)
    (hSg : ∀ y ∈ S, a * xR + b ≤ g y)
    (hSM : ∀ y ∈ S, |g y| ≤ M)
    (hanc : u₀ * (∫ _ in Set.Ioc xL xR, (1 : ℝ) ∂(stateMeasure σ)) ≤
      a * (∫ x in Set.Ioc xL xR, x ∂(stateMeasure σ)) +
        b * (∫ _ in Set.Ioc xL xR, (1 : ℝ) ∂(stateMeasure σ))) :
    ∫ x in Set.Ioc xL xR,
        (∫ y in S, (g y - (a * x + b)) ^ 2 * gaussianPDFReal 0 1 (y - (a * x + b)))
        ∂(stateMeasure σ) ≤
      ((xR * (∫ _ in Set.Ioc xL xR, (1 : ℝ) ∂(stateMeasure σ)) -
          ∫ x in Set.Ioc xL xR, x ∂(stateMeasure σ)) / (xR - xL)) *
          (∫ y in S, (g y - u₀) ^ 2 * gaussianPDFReal 0 1 (y - (a * xL + b))) +
      (((∫ x in Set.Ioc xL xR, x ∂(stateMeasure σ)) -
          xL * (∫ _ in Set.Ioc xL xR, (1 : ℝ) ∂(stateMeasure σ))) / (xR - xL)) *
          (∫ y in S, (g y - u₀) ^ 2 * gaussianPDFReal 0 1 (y - (a * xR + b))) +
      (∫ x in Set.Ioc xL xR, (a * x + b - u₀) ^ 2 ∂(stateMeasure σ)) *
          (∫ y in S, gaussianPDFReal 0 1 (y - u₀)) :=
  setIntegral_Ioc_tail_le_aux hxLR ha hg hS hu₀L hu₀R hSM
    (fun _ hu y hy ↦ sq_sub_mul_gaussianPDFReal_le_decoupled_right (by nlinarith) hu
      ⟨hu₀L, hu₀R⟩ (hSy y hy) (hSg y hy))
    (mul_nonneg (by linarith) (setIntegral_nonneg hS fun y hy ↦
      mul_nonneg (by linarith [hSg y hy, hu₀R]) (gaussianPDFReal_nonneg ..)))

/-- **Master 1D Decoupled Branch Tail Bound (left side):**
Symmetric counterpart for `S ⊆ (-∞, uL - 1]` with `g y ≤ uL` on `S` and anchor `u₀ ∈ [uL, uR]`
lying at or above the branch mean (`a * m₁ + b * m₀ ≤ u₀ * m₀`). -/
theorem setIntegral_Ioc_tail_le_left {σ xL xR a b u₀ M : ℝ} {g : ℝ → ℝ} {S : Set ℝ}
    (hxLR : xL < xR) (ha : 0 < a)
    (hg : Measurable g) (hS : MeasurableSet S)
    (hu₀L : a * xL + b ≤ u₀) (hu₀R : u₀ ≤ a * xR + b)
    (hSy : ∀ y ∈ S, y ≤ (a * xL + b) - 1)
    (hSg : ∀ y ∈ S, g y ≤ a * xL + b)
    (hSM : ∀ y ∈ S, |g y| ≤ M)
    (hanc : a * (∫ x in Set.Ioc xL xR, x ∂(stateMeasure σ)) +
        b * (∫ _ in Set.Ioc xL xR, (1 : ℝ) ∂(stateMeasure σ)) ≤
      u₀ * (∫ _ in Set.Ioc xL xR, (1 : ℝ) ∂(stateMeasure σ))) :
    ∫ x in Set.Ioc xL xR,
        (∫ y in S, (g y - (a * x + b)) ^ 2 * gaussianPDFReal 0 1 (y - (a * x + b)))
        ∂(stateMeasure σ) ≤
      ((xR * (∫ _ in Set.Ioc xL xR, (1 : ℝ) ∂(stateMeasure σ)) -
          ∫ x in Set.Ioc xL xR, x ∂(stateMeasure σ)) / (xR - xL)) *
          (∫ y in S, (g y - u₀) ^ 2 * gaussianPDFReal 0 1 (y - (a * xL + b))) +
      (((∫ x in Set.Ioc xL xR, x ∂(stateMeasure σ)) -
          xL * (∫ _ in Set.Ioc xL xR, (1 : ℝ) ∂(stateMeasure σ))) / (xR - xL)) *
          (∫ y in S, (g y - u₀) ^ 2 * gaussianPDFReal 0 1 (y - (a * xR + b))) +
      (∫ x in Set.Ioc xL xR, (a * x + b - u₀) ^ 2 ∂(stateMeasure σ)) *
          (∫ y in S, gaussianPDFReal 0 1 (y - u₀)) := by
  refine setIntegral_Ioc_tail_le_aux hxLR ha hg hS hu₀L hu₀R hSM
    (fun _ hu y hy ↦ sq_sub_mul_gaussianPDFReal_le_decoupled_left (by nlinarith) hu
      ⟨hu₀L, hu₀R⟩ (hSy y hy) (hSg y hy)) ?_
  have hIC_np : ∫ y in S, (g y - u₀) * gaussianPDFReal 0 1 (y - u₀) ≤ 0 := by
    have hnn : 0 ≤ ∫ y in S, -((g y - u₀) * gaussianPDFReal 0 1 (y - u₀)) :=
      setIntegral_nonneg hS fun y hy ↦ by
        have h : 0 ≤ (u₀ - g y) * gaussianPDFReal 0 1 (y - u₀) :=
          mul_nonneg (by linarith [hSg y hy, hu₀L]) (gaussianPDFReal_nonneg ..)
        linarith
    rw [integral_neg] at hnn
    linarith
  exact mul_nonneg_of_nonpos_of_nonpos (by linarith) hIC_np

/-! #### General Closed-Form 1D Upper Bound for 5-Piece Sloped-Step + 2-Ramp Policies -/

/-- Exact half-line Stage 1 integral for `oddFivePieceSlopedPolicy t₁ t₂ a₀ a₁ b₁ b₂`. -/
theorem stage1_Ioi_oddFivePieceSlopedPolicy {σ t₁ t₂ : ℝ}
    (ht₁ : 0 < t₁) (ht₁₂ : t₁ < t₂) (a₀ a₁ b₁ b₂ : ℝ) :
    ∫ x in Set.Ioi (0 : ℝ),
        (oddFivePieceSlopedPolicy t₁ t₂ a₀ a₁ b₁ b₂ x - x) ^ 2 ∂(stateMeasure σ) =
      (∫ x in Set.Ioc (0 : ℝ) t₁, ((a₀ - 1) * x + 0) ^ 2 ∂(stateMeasure σ)) +
      (∫ x in Set.Ioc t₁ t₂, ((a₁ - 1) * x + b₁) ^ 2 ∂(stateMeasure σ)) +
      (∫ x in Set.Ioi t₂, ((-1 : ℝ) * x + b₂) ^ 2 ∂(stateMeasure σ)) := by
  set f := oddFivePieceSlopedPolicy t₁ t₂ a₀ a₁ b₁ b₂
  have hf_meas : Measurable f := measurable_oddFivePieceSlopedPolicy t₁ t₂ a₀ a₁ b₁ b₂
  have hM : ∀ x : ℝ, |f x| ≤ |a₀| * t₁ + |a₁| * t₂ + |b₁| + |b₂| := by
    intro x
    unfold f oddFivePieceSlopedPolicy
    by_cases hx1 : t₂ < x
    · simp only [hx1, ↓reduceIte]
      linarith [mul_nonneg (abs_nonneg a₀) ht₁.le, mul_nonneg (abs_nonneg a₁) (ht₁.trans ht₁₂).le,
        abs_nonneg b₁]
    · by_cases hx2 : t₁ < x
      · simp only [hx1, hx2, ↓reduceIte]
        have hx_nn : 0 ≤ x := by linarith
        calc
          |a₁ * x + b₁| ≤ |a₁ * x| + |b₁| := abs_add_le _ _
          _ = |a₁| * x + |b₁| := by rw [abs_mul, abs_of_nonneg hx_nn]
          _ ≤ |a₁| * t₂ + |b₁| := by
              have := mul_le_mul_of_nonneg_left (not_lt.mp hx1) (abs_nonneg a₁); linarith
          _ ≤ |a₀| * t₁ + |a₁| * t₂ + |b₁| + |b₂| := by
              linarith [mul_nonneg (abs_nonneg a₀) ht₁.le, abs_nonneg b₂]
      · by_cases hx3 : -t₁ ≤ x
        · simp only [hx1, hx2, hx3, ↓reduceIte]
          have habs : |x| ≤ t₁ := abs_le.mpr ⟨hx3, not_lt.mp hx2⟩
          calc
            |a₀ * x| = |a₀| * |x| := abs_mul _ _
            _ ≤ |a₀| * t₁ := mul_le_mul_of_nonneg_left habs (abs_nonneg a₀)
            _ ≤ |a₀| * t₁ + |a₁| * t₂ + |b₁| + |b₂| := by
                linarith [mul_nonneg (abs_nonneg a₁) (ht₁.trans ht₁₂).le, abs_nonneg b₁,
                  abs_nonneg b₂]
        · by_cases hx4 : -t₂ ≤ x
          · simp only [hx1, hx2, hx3, hx4, ↓reduceIte]
            have habs : |x| ≤ t₂ := abs_le.mpr ⟨hx4, by linarith⟩
            calc
              |a₁ * x - b₁| ≤ |a₁ * x| + |b₁| := abs_sub _ _
              _ = |a₁| * |x| + |b₁| := by rw [abs_mul]
              _ ≤ |a₁| * t₂ + |b₁| := by
                  have := mul_le_mul_of_nonneg_left habs (abs_nonneg a₁); linarith
              _ ≤ |a₀| * t₁ + |a₁| * t₂ + |b₁| + |b₂| := by
                  linarith [mul_nonneg (abs_nonneg a₀) ht₁.le, abs_nonneg b₂]
          · simp only [hx1, hx2, hx3, hx4, ↓reduceIte, abs_neg]
            linarith [mul_nonneg (abs_nonneg a₀) ht₁.le,
              mul_nonneg (abs_nonneg a₁) (ht₁.trans ht₁₂).le, abs_nonneg b₁]
  have hf_L2 : MemLp f 2 (stateMeasure σ) := memLp_two_of_abs_le _ hf_meas hM
  have hint : IntegrableOn (fun x : ℝ ↦ (f x - x) ^ 2) (Set.Ioi 0) (stateMeasure σ) :=
    (hf_L2.sub (memLp_id_stateMeasure σ 2)).integrable_sq.integrableOn
  rw [setIntegral_Ioi_zero_split ht₁.le ht₁₂.le hint]
  have h0 : ∫ x in Set.Ioc (0 : ℝ) t₁, (f x - x) ^ 2 ∂(stateMeasure σ) =
      ∫ x in Set.Ioc (0 : ℝ) t₁, ((a₀ - 1) * x + 0) ^ 2 ∂(stateMeasure σ) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    have ha : ¬ t₂ < x := by linarith [hx.2]
    have hb : ¬ t₁ < x := by linarith [hx.2]
    have hc : -t₁ ≤ x := by linarith [hx.1]
    simp only [f, oddFivePieceSlopedPolicy, ha, hb, hc, ↓reduceIte]; ring
  have h1 : ∫ x in Set.Ioc t₁ t₂, (f x - x) ^ 2 ∂(stateMeasure σ) =
      ∫ x in Set.Ioc t₁ t₂, ((a₁ - 1) * x + b₁) ^ 2 ∂(stateMeasure σ) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    have ha : ¬ t₂ < x := by linarith [hx.2]
    have hb : t₁ < x := hx.1
    simp only [f, oddFivePieceSlopedPolicy, ha, hb, ↓reduceIte]; ring
  have h2 : ∫ x in Set.Ioi t₂, (f x - x) ^ 2 ∂(stateMeasure σ) =
      ∫ x in Set.Ioi t₂, ((-1 : ℝ) * x + b₂) ^ 2 ∂(stateMeasure σ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have ha : t₂ < x := hx
    simp only [f, oddFivePieceSlopedPolicy, ha, ↓reduceIte]; ring
  rw [h0, h1, h2]

/-- Helper: on a matched set `S` where `g y = d`, the conditional risk contribution is at most
`(u - d)²`. -/
private lemma setIntegral_matched_le {g : ℝ → ℝ}
    {S : Set ℝ} (hS : MeasurableSet S) (u d : ℝ) (hgd : ∀ y ∈ S, g y = d) :
    ∫ y in S, (g y - u) ^ 2 * gaussianPDFReal 0 1 (y - u) ≤ (u - d) ^ 2 := by
  have hcongr : ∫ y in S, (g y - u) ^ 2 * gaussianPDFReal 0 1 (y - u) =
      (u - d) ^ 2 * ∫ y in S, gaussianPDFReal 0 1 (y - u) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hS fun y hy ↦ ?_
    rw [hgd y hy]; ring
  rw [hcongr]
  have hprob : ∫ y in S, gaussianPDFReal 0 1 (y - u) ≤ 1 := by
    calc
      ∫ y in S, gaussianPDFReal 0 1 (y - u)
        ≤ ∫ y, gaussianPDFReal 0 1 (y - u) :=
          setIntegral_le_integral (integrable_gaussianPDFReal_zero_one_sub u)
            (ae_of_all _ fun _ ↦ gaussianPDFReal_nonneg ..)
      _ = ∫ y, gaussianPDFReal 0 1 y := integral_sub_right_eq_self (gaussianPDFReal 0 1) u
      _ = 1 := integral_gaussianPDFReal_eq_one 0 one_ne_zero
  nlinarith [sq_nonneg (u - d)]

/-- Helper: integrability of `x ↦ ∫ y in S, (g y - (a x + b))² φ(y - (a x + b))` on `Set.Ioc xL xR`
when `g` is uniformly bounded. -/
private lemma integrableOn_branch_setIntegral {σ xL xR a b M : ℝ} {g : ℝ → ℝ} {S : Set ℝ}
    (hg : Measurable g) (hM : ∀ y, |g y| ≤ M) (hS : MeasurableSet S) :
    IntegrableOn (fun x : ℝ ↦
      ∫ y in S, (g y - (a * x + b)) ^ 2 * gaussianPDFReal 0 1 (y - (a * x + b)))
      (Set.Ioc xL xR) (stateMeasure σ) := by
  set C : ℝ := |M| + |a| * (|xL| + |xR|) + |b| + 1
  have hmeas_2d : Measurable fun p : ℝ × ℝ ↦
      S.indicator (fun y ↦ (g y - (a * p.1 + b)) ^ 2 *
        gaussianPDFReal 0 1 (y - (a * p.1 + b))) p.2 := by
    have h1 : Measurable fun p : ℝ × ℝ ↦
        (g p.2 - (a * p.1 + b)) ^ 2 * gaussianPDFReal 0 1 (p.2 - (a * p.1 + b)) :=
      (((hg.comp measurable_snd).sub ((measurable_const.mul measurable_fst).add
        measurable_const)).pow_const 2).mul
        (continuous_gaussianPDFReal_zero_one.measurable.comp
          (measurable_snd.sub ((measurable_const.mul measurable_fst).add measurable_const)))
    exact h1.indicator (measurable_snd hS)
  have hmeas_x : StronglyMeasurable fun x : ℝ ↦
      ∫ y in S, (g y - (a * x + b)) ^ 2 * gaussianPDFReal 0 1 (y - (a * x + b)) := by
    have heq : (fun x : ℝ ↦
        ∫ y in S, (g y - (a * x + b)) ^ 2 * gaussianPDFReal 0 1 (y - (a * x + b))) =
        fun x ↦ ∫ y, S.indicator (fun t ↦ (g t - (a * x + b)) ^ 2 *
          gaussianPDFReal 0 1 (t - (a * x + b))) y := by
      ext x; rw [integral_indicator hS]
    rw [heq]
    exact hmeas_2d.stronglyMeasurable.integral_prod_right
  refine ((integrable_const (C ^ 2)).integrableOn).mono' hmeas_x.aestronglyMeasurable ?_
  refine (ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (setIntegral_nonneg hS fun y _ ↦
    mul_nonneg (sq_nonneg _) (gaussianPDFReal_nonneg ..))]
  have hx_abs : |x| ≤ |xL| + |xR| := by
    rw [abs_le]
    constructor
    · linarith [hx.1, neg_abs_le xL, abs_nonneg xR]
    · linarith [hx.2, le_abs_self xR, abs_nonneg xL]
  have hbd : ∀ y ∈ S, |g y - (a * x + b)| ≤ C := fun y _ ↦ by
    calc
      |g y - (a * x + b)| ≤ |g y| + |a * x + b| := abs_sub _ _
      _ ≤ M + (|a| * |x| + |b|) := by
          have h1 := hM y
          have h2 : |a * x + b| ≤ |a| * |x| + |b| := by
            simpa [abs_mul] using abs_add_le (a * x) b
          linarith
      _ ≤ M + (|a| * (|xL| + |xR|) + |b|) := by
          have := mul_le_mul_of_nonneg_left hx_abs (abs_nonneg a); linarith
      _ ≤ C := by dsimp only [C]; linarith [le_abs_self M]
  have hle := setIntegral_sq_sub_mul_phi_le hg hS (a * x + b) C hbd
  have hprob : ∫ y in S, gaussianPDFReal 0 1 (y - (a * x + b)) ≤ 1 := by
    calc
      ∫ y in S, gaussianPDFReal 0 1 (y - (a * x + b))
        ≤ ∫ y, gaussianPDFReal 0 1 (y - (a * x + b)) :=
          setIntegral_le_integral (integrable_gaussianPDFReal_zero_one_sub _)
            (ae_of_all _ fun _ ↦ gaussianPDFReal_nonneg ..)
      _ = ∫ y, gaussianPDFReal 0 1 y := integral_sub_right_eq_self (gaussianPDFReal 0 1) _
      _ = 1 := integral_gaussianPDFReal_eq_one 0 one_ne_zero
  nlinarith [sq_nonneg C]

/-- Helper: far right tail bound on a bounded branch `(xL, xR]` with `a ≥ 0` and `|g y| ≤ d₂`. -/
private lemma setIntegral_Ioc_far_right_le {σ xL xR a b y₀ d₂ : ℝ} {g : ℝ → ℝ}
    (ha : 0 ≤ a) (huL_nn : 0 ≤ a * xL + b)
    (hg : Measurable g) (hM : ∀ y, |g y| ≤ d₂) :
    ∫ x in Set.Ioc xL xR,
        (∫ y in Set.Ioi y₀, (g y - (a * x + b)) ^ 2 * gaussianPDFReal 0 1 (y - (a * x + b)))
        ∂(stateMeasure σ) ≤
      (∫ _ in Set.Ioc xL xR, (1 : ℝ) ∂(stateMeasure σ)) *
        ((d₂ + (a * xR + b)) ^ 2 * stdNormalTail (y₀ - (a * xR + b))) := by
  have hpt : ∀ x ∈ Set.Ioc xL xR,
      ∫ y in Set.Ioi y₀, (g y - (a * x + b)) ^ 2 * gaussianPDFReal 0 1 (y - (a * x + b)) ≤
        (d₂ + (a * xR + b)) ^ 2 * stdNormalTail (y₀ - (a * xR + b)) := by
    intro x hx
    have hu_nn : 0 ≤ a * x + b := by nlinarith [hx.1]
    have hu_le : a * x + b ≤ a * xR + b := by nlinarith [hx.2]
    have h1 := setIntegral_sq_sub_mul_phi_le hg (S := Set.Ioi y₀) measurableSet_Ioi
      (a * x + b) (d₂ + (a * xR + b)) fun y _ ↦ by
        have hgy := hM y
        rw [abs_le] at hgy ⊢
        constructor <;> linarith
    rw [integral_Ioi_gaussianPDFReal_zero_one_sub] at h1
    have ht := stdNormalTail_antitone (show y₀ - (a * xR + b) ≤ y₀ - (a * x + b) by linarith)
    exact h1.trans (mul_le_mul_of_nonneg_left ht (sq_nonneg _))
  have hmono := setIntegral_mono_on
    (integrableOn_branch_setIntegral (σ := σ) hg hM measurableSet_Ioi)
    (integrable_const _).integrableOn measurableSet_Ioc hpt
  have hconst : ∫ _ in Set.Ioc xL xR,
      ((d₂ + (a * xR + b)) ^ 2 * stdNormalTail (y₀ - (a * xR + b))) ∂(stateMeasure σ) =
      (∫ _ in Set.Ioc xL xR, (1 : ℝ) ∂(stateMeasure σ)) *
        ((d₂ + (a * xR + b)) ^ 2 * stdNormalTail (y₀ - (a * xR + b))) := by
    rw [← integral_mul_const]
    simp
  linarith

/-- Helper: far left tail bound on a bounded branch `(xL, xR]` with `a ≥ 0` and `|g y| ≤ d₂`. -/
private lemma setIntegral_Ioc_far_left_le {σ xL xR a b y₀ d₂ : ℝ} {g : ℝ → ℝ}
    (ha : 0 ≤ a) (huL_nn : 0 ≤ a * xL + b)
    (hg : Measurable g) (hM : ∀ y, |g y| ≤ d₂) :
    ∫ x in Set.Ioc xL xR,
        (∫ y in Set.Iic y₀, (g y - (a * x + b)) ^ 2 * gaussianPDFReal 0 1 (y - (a * x + b)))
        ∂(stateMeasure σ) ≤
      (∫ _ in Set.Ioc xL xR, (1 : ℝ) ∂(stateMeasure σ)) *
        ((d₂ + (a * xR + b)) ^ 2 * stdNormalTail ((a * xL + b) - y₀)) := by
  have hpt : ∀ x ∈ Set.Ioc xL xR,
      ∫ y in Set.Iic y₀, (g y - (a * x + b)) ^ 2 * gaussianPDFReal 0 1 (y - (a * x + b)) ≤
        (d₂ + (a * xR + b)) ^ 2 * stdNormalTail ((a * xL + b) - y₀) := by
    intro x hx
    have hu_nn : 0 ≤ a * x + b := by nlinarith [hx.1]
    have hu_le : a * x + b ≤ a * xR + b := by nlinarith [hx.2]
    have h1 := setIntegral_sq_sub_mul_phi_le hg (S := Set.Iic y₀) measurableSet_Iic
      (a * x + b) (d₂ + (a * xR + b)) fun y _ ↦ by
        have hgy := hM y
        rw [abs_le] at hgy ⊢
        constructor <;> linarith
    rw [integral_Iic_gaussianPDFReal_zero_one_sub] at h1
    have ht := stdNormalTail_antitone (show (a * xL + b) - y₀ ≤ (a * x + b) - y₀ by
      nlinarith [hx.1])
    exact h1.trans (mul_le_mul_of_nonneg_left ht (sq_nonneg _))
  have hmono := setIntegral_mono_on
    (integrableOn_branch_setIntegral (σ := σ) hg hM measurableSet_Iic)
    (integrable_const _).integrableOn measurableSet_Ioc hpt
  have hconst : ∫ _ in Set.Ioc xL xR,
      ((d₂ + (a * xR + b)) ^ 2 * stdNormalTail ((a * xL + b) - y₀)) ∂(stateMeasure σ) =
      (∫ _ in Set.Ioc xL xR, (1 : ℝ) ∂(stateMeasure σ)) *
        ((d₂ + (a * xR + b)) ^ 2 * stdNormalTail ((a * xL + b) - y₀)) := by
    rw [← integral_mul_const]
    simp
  linarith

/-! ### Part 4: Reusable Alternating Taylor, Exponential, Mills, and Ramp Numeric Helpers -/

/-- Degree-`k` partial sum of `exp (-u) = ∑_{j ≥ 0} (-u)^j / j!`. -/
private noncomputable def expNegPartialSum (k : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), (-u) ^ j / (j.factorial : ℝ)

private lemma expNegPartialSum_zero_arg (k : ℕ) : expNegPartialSum k 0 = 1 := by
  unfold expNegPartialSum
  rw [Finset.sum_range_succ']
  simp

private lemma hasDerivAt_expNegPartialSum_succ (k : ℕ) (u : ℝ) :
    HasDerivAt (expNegPartialSum (k + 1)) (-expNegPartialSum k u) u := by
  unfold expNegPartialSum
  have hsplit : (fun x : ℝ ↦ ∑ j ∈ Finset.range (k + 2), (-x) ^ j / (j.factorial : ℝ)) =
      fun x : ℝ ↦ (1 : ℝ) + ∑ j ∈ Finset.range (k + 1),
        (-x) ^ (j + 1) / ((j + 1).factorial : ℝ) := by
    ext x
    rw [Finset.sum_range_succ']
    simp [add_comm]
  rw [hsplit]
  have hsum : HasDerivAt (fun x : ℝ ↦ ∑ j ∈ Finset.range (k + 1),
      (-x) ^ (j + 1) / ((j + 1).factorial : ℝ))
      (∑ j ∈ Finset.range (k + 1), -((-u) ^ j / (j.factorial : ℝ))) u := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have hpow : HasDerivAt (fun x : ℝ ↦ (-x) ^ (j + 1))
        (-((j + 1 : ℕ) : ℝ) * (-u) ^ j) u := by
      have h1 := ((hasDerivAt_neg u).pow (j + 1))
      convert h1 using 1
      simp only [Nat.add_sub_cancel]
      ring
    convert hpow.div_const ((j + 1).factorial : ℝ) using 1
    rw [Nat.factorial_succ]
    push_cast
    have hne1 : ((j : ℝ) + 1) ≠ 0 := by positivity
    have hne2 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    field_simp [hne1, hne2]
  convert hsum.const_add (1 : ℝ) using 1
  rw [Finset.sum_neg_distrib]

private lemma alternating_taylor_exp_neg_ps (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (-1 : ℝ) ^ k * (expNegPartialSum k u - rexp (-u)) := by
  induction k generalizing u with
  | zero =>
    simp [expNegPartialSum]
    linarith [Real.exp_le_one_iff.mpr (show -u ≤ 0 by linarith)]
  | succ k ih =>
    set g : ℝ → ℝ := fun x ↦ (-1 : ℝ) ^ (k + 1) * (expNegPartialSum (k + 1) x - rexp (-x))
    have hderiv : ∀ x : ℝ, HasDerivAt g ((-1 : ℝ) ^ k * (expNegPartialSum k x - rexp (-x))) x := by
      intro x
      have he : HasDerivAt (fun t : ℝ ↦ rexp (-t)) (-rexp (-x)) x := by
        simpa using (hasDerivAt_neg x).exp
      have hsub := (hasDerivAt_expNegPartialSum_succ k x).sub he
      convert hsub.const_mul ((-1 : ℝ) ^ (k + 1)) using 1
      rw [pow_succ]; ring
    have hdiff : Differentiable ℝ g := fun x ↦ (hderiv x).differentiableAt
    have hmono : MonotoneOn g (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hdiff.continuous.continuousOn
        hdiff.differentiableOn fun x hx ↦ ?_
      rw [interior_Ici] at hx
      rw [(hderiv x).deriv]
      exact ih (le_of_lt hx)
    have h0 : g 0 = 0 := by simp [g, expNegPartialSum_zero_arg]
    simpa [h0] using hmono Set.self_mem_Ici hu hu

private lemma expNegPartialSum_odd_le_exp_neg (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    expNegPartialSum (2 * n + 1) u ≤ rexp (-u) := by
  have h := alternating_taylor_exp_neg_ps (2 * n + 1) hu
  have hodd : (-1 : ℝ) ^ (2 * n + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  rw [hodd] at h
  linarith

private lemma exp_neg_le_expNegPartialSum_even (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    rexp (-u) ≤ expNegPartialSum (2 * n) u := by
  have h := alternating_taylor_exp_neg_ps (2 * n) hu
  have heven : (-1 : ℝ) ^ (2 * n) = 1 := by rw [pow_mul]; norm_num
  rw [heven] at h
  linarith

/-- One-line upper bound `exp (-u) ≤ q` via degree-`4` Taylor raised to power `m`. -/
private lemma exp_neg_le_of_pow_taylor4 (m : ℕ) (hm : m ≠ 0) {u q : ℝ} (hu : 0 ≤ u)
    (hq : (1 - (u / m) + (u / m) ^ 2 / 2 - (u / m) ^ 3 / 6 + (u / m) ^ 4 / 24) ^ m ≤ q) :
    rexp (-u) ≤ q := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  have h1 := exp_neg_le_expNegPartialSum_even 2 (u := u / m) (div_nonneg hu hm_pos.le)
  unfold expNegPartialSum at h1
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h1
  have h1' : rexp (-(u / m)) ≤
      1 - (u / m) + (u / m) ^ 2 / 2 - (u / m) ^ 3 / 6 + (u / m) ^ 4 / 24 := by
    norm_num at h1; linarith
  have heq : rexp (-u) = (rexp (-(u / m))) ^ m := by
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp [hm_pos.ne']
  rw [heq]
  exact (pow_le_pow_left₀ (Real.exp_nonneg _) h1' m).trans hq

/-- One-line lower bound `q ≤ exp (-u)` via degree-`5` Taylor raised to power `m`. -/
private lemma le_exp_neg_of_pow_taylor5 (m : ℕ) (hm : m ≠ 0) {u q : ℝ} (hu : 0 ≤ u)
    (hnn : 0 ≤ 1 - (u / m) + (u / m) ^ 2 / 2 - (u / m) ^ 3 / 6 +
      (u / m) ^ 4 / 24 - (u / m) ^ 5 / 120)
    (hq : q ≤ (1 - (u / m) + (u / m) ^ 2 / 2 - (u / m) ^ 3 / 6 +
      (u / m) ^ 4 / 24 - (u / m) ^ 5 / 120) ^ m) :
    q ≤ rexp (-u) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  have h1 := expNegPartialSum_odd_le_exp_neg 2 (u := u / m) (div_nonneg hu hm_pos.le)
  unfold expNegPartialSum at h1
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h1
  have h1' : 1 - (u / m) + (u / m) ^ 2 / 2 - (u / m) ^ 3 / 6 +
      (u / m) ^ 4 / 24 - (u / m) ^ 5 / 120 ≤ rexp (-(u / m)) := by
    norm_num at h1; linarith
  have heq : rexp (-u) = (rexp (-(u / m))) ^ m := by
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp [hm_pos.ne']
  rw [heq]
  exact hq.trans (pow_le_pow_left₀ hnn h1' m)

private lemma inv_sqrt_two_pi_le : (√(2 * π))⁻¹ ≤ 100000 / 250662 := by
  have hpi : (3.141592 : ℝ) < π := Real.pi_gt_d6
  have hsq : (250662 / 100000 : ℝ) ≤ √(2 * π) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 250662 / 100000)]
    exact Real.sqrt_le_sqrt (by linarith)
  rw [show (100000 / 250662 : ℝ) = (250662 / 100000 : ℝ)⁻¹ by norm_num]
  exact inv_anti₀ (by norm_num) hsq

private lemma le_inv_sqrt_two_pi : (100000 / 250663 : ℝ) ≤ (√(2 * π))⁻¹ := by
  have hpi : π < (3.141593 : ℝ) := Real.pi_lt_d6
  have hsq : √(2 * π) ≤ (250663 / 100000 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 250663 / 100000)]
    exact Real.sqrt_le_sqrt (by linarith)
  rw [show (100000 / 250663 : ℝ) = (250663 / 100000 : ℝ)⁻¹ by norm_num]
  exact inv_anti₀ (by positivity) hsq

/-- One-line upper bound on `gaussianPDFReal 0 1 z` via `exp_neg_le_of_pow_taylor4`. -/
private lemma gaussianPDFReal_le_of_pow_taylor4 (m : ℕ) (hm : m ≠ 0) {z q : ℝ}
    (hq : (100000 / 250662 : ℝ) *
      (1 - (z ^ 2 / 2 / m) + (z ^ 2 / 2 / m) ^ 2 / 2 - (z ^ 2 / 2 / m) ^ 3 / 6 +
        (z ^ 2 / 2 / m) ^ 4 / 24) ^ m ≤ q) :
    gaussianPDFReal 0 1 z ≤ q := by
  rw [gaussianPDFReal_zero_one_eq]
  have he : rexp (-z ^ 2 / 2) ≤
      (1 - (z ^ 2 / 2 / m) + (z ^ 2 / 2 / m) ^ 2 / 2 - (z ^ 2 / 2 / m) ^ 3 / 6 +
        (z ^ 2 / 2 / m) ^ 4 / 24) ^ m := by
    rw [show -z ^ 2 / 2 = -(z ^ 2 / 2) by ring]
    exact exp_neg_le_of_pow_taylor4 m hm (by positivity) le_rfl
  exact (mul_le_mul inv_sqrt_two_pi_le he (Real.exp_nonneg _) (by positivity)).trans hq

/-- One-line lower bound on `gaussianPDFReal 0 1 z` via `le_exp_neg_of_pow_taylor5`. -/
private lemma le_gaussianPDFReal_of_pow_taylor5 (m : ℕ) (hm : m ≠ 0) {z q : ℝ}
    (hnn : 0 ≤ 1 - (z ^ 2 / 2 / m) + (z ^ 2 / 2 / m) ^ 2 / 2 - (z ^ 2 / 2 / m) ^ 3 / 6 +
      (z ^ 2 / 2 / m) ^ 4 / 24 - (z ^ 2 / 2 / m) ^ 5 / 120)
    (hq : q ≤ (100000 / 250663 : ℝ) *
      (1 - (z ^ 2 / 2 / m) + (z ^ 2 / 2 / m) ^ 2 / 2 - (z ^ 2 / 2 / m) ^ 3 / 6 +
        (z ^ 2 / 2 / m) ^ 4 / 24 - (z ^ 2 / 2 / m) ^ 5 / 120) ^ m) :
    q ≤ gaussianPDFReal 0 1 z := by
  rw [gaussianPDFReal_zero_one_eq]
  have he : (1 - (z ^ 2 / 2 / m) + (z ^ 2 / 2 / m) ^ 2 / 2 - (z ^ 2 / 2 / m) ^ 3 / 6 +
      (z ^ 2 / 2 / m) ^ 4 / 24 - (z ^ 2 / 2 / m) ^ 5 / 120) ^ m ≤ rexp (-z ^ 2 / 2) := by
    rw [show -z ^ 2 / 2 = -(z ^ 2 / 2) by ring]
    exact le_exp_neg_of_pow_taylor5 m hm (by positivity) hnn le_rfl
  exact hq.trans (mul_le_mul le_inv_sqrt_two_pi he (pow_nonneg hnn m) (by positivity))

/-- Universal far-tail bound: for every `z ≥ 9`, `stdNormalTail z ≤ 1 / 10 ^ 10`. -/
private lemma stdNormalTail_le_of_ge_nine {z : ℝ} (hz : 9 ≤ z) :
    stdNormalTail z ≤ 1 / 10 ^ 10 := by
  have h1 : stdNormalTail z ≤ stdNormalTail 9 := stdNormalTail_antitone hz
  have h2 := stdNormalTail_le_mills (by norm_num : (0 : ℝ) < 9)
  have h2_le_e : (2 : ℝ) ≤ rexp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp_ge : (2 : ℝ) ^ (40 : ℕ) ≤ rexp (81 / 2 : ℝ) := by
    calc
      (2 : ℝ) ^ (40 : ℕ) ≤ (rexp 1) ^ (40 : ℕ) := pow_le_pow_left₀ (by norm_num) h2_le_e 40
      _ = rexp ((40 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 40).symm
      _ ≤ rexp (81 / 2 : ℝ) := Real.exp_le_exp.mpr (by norm_num)
  have hexp_le : rexp (-(9 : ℝ) ^ 2 / 2) ≤ (2 : ℝ)⁻¹ ^ (40 : ℕ) := by
    rw [show -(9 : ℝ) ^ 2 / 2 = -(81 / 2 : ℝ) by ring, Real.exp_neg, inv_pow]
    exact inv_anti₀ (by positivity) hexp_ge
  have hpi : (1 : ℝ) ≤ √(2 * π) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
  have hinv : (√(2 * π) * 9)⁻¹ ≤ (9 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) (by linarith)
  have hprod := mul_le_mul hinv hexp_le (Real.exp_nonneg _) (by positivity)
  have hnum : (9 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ (40 : ℕ) ≤ 1 / 10 ^ 10 := by norm_num
  exact ((h1.trans h2).trans hprod).trans hnum

/-- Integrated alternating Taylor lower bound on `∫_0^z exp (-t² / 2) dt` for `z ≥ 0`. -/
private lemma taylor_odd_le_integral_zero_exp_neg_sq_div_two (n : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    ∑ j ∈ Finset.range (2 * n + 2),
        (-1 : ℝ) ^ j * z ^ (2 * j + 1) / ((j.factorial : ℝ) * 2 ^ j * (2 * j + 1)) ≤
      ∫ t in (0 : ℝ)..z, rexp (-t ^ 2 / 2) := by
  have hpt : ∀ t : ℝ, expNegPartialSum (2 * n + 1) (t ^ 2 / 2) ≤ rexp (-t ^ 2 / 2) := fun t ↦ by
    simpa [neg_div] using expNegPartialSum_odd_le_exp_neg n (by positivity : 0 ≤ t ^ 2 / 2)
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ expNegPartialSum (2 * n + 1) (t ^ 2 / 2))
      volume 0 z := by
    unfold expNegPartialSum
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hmono := intervalIntegral.integral_mono_on hz hint1
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun t _ ↦ hpt t
  refine le_trans ?_ hmono
  unfold expNegPartialSum
  rw [intervalIntegral.integral_finsetSum fun j _ ↦
    Continuous.intervalIntegrable (by fun_prop) _ _]
  refine le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
  have hrew : (fun t : ℝ ↦ (-(t ^ 2 / 2)) ^ j / (j.factorial : ℝ)) =
      fun t : ℝ ↦ ((-1 : ℝ) ^ j / ((j.factorial : ℝ) * 2 ^ j)) * t ^ (2 * j) := by
    ext t
    rw [show -(t ^ 2 / 2) = (-1 : ℝ) * (t ^ 2 / 2) by ring, mul_pow, div_pow, ← pow_mul]
    ring
  rw [hrew, intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _),
    sub_zero]
  have h1 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have h2 : (2 : ℝ) ^ j ≠ 0 := by positivity
  have h3 : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp [h1, h2, h3]

/-- Integrated alternating Taylor upper bound on `∫_0^z exp (-t² / 2) dt` for `z ≥ 0`. -/
private lemma integral_zero_exp_neg_sq_div_two_le_taylor_even (n : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    ∫ t in (0 : ℝ)..z, rexp (-t ^ 2 / 2) ≤
      ∑ j ∈ Finset.range (2 * n + 1),
        (-1 : ℝ) ^ j * z ^ (2 * j + 1) / ((j.factorial : ℝ) * 2 ^ j * (2 * j + 1)) := by
  have hpt : ∀ t : ℝ, rexp (-t ^ 2 / 2) ≤ expNegPartialSum (2 * n) (t ^ 2 / 2) := fun t ↦ by
    simpa [neg_div] using exp_neg_le_expNegPartialSum_even n (by positivity : 0 ≤ t ^ 2 / 2)
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ expNegPartialSum (2 * n) (t ^ 2 / 2))
      volume 0 z := by
    unfold expNegPartialSum
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hmono := intervalIntegral.integral_mono_on hz
    (Continuous.intervalIntegrable (by fun_prop) _ _) hint2 fun t _ ↦ hpt t
  refine hmono.trans ?_
  unfold expNegPartialSum
  rw [intervalIntegral.integral_finsetSum fun j _ ↦
    Continuous.intervalIntegrable (by fun_prop) _ _]
  refine le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
  have hrew : (fun t : ℝ ↦ (-(t ^ 2 / 2)) ^ j / (j.factorial : ℝ)) =
      fun t : ℝ ↦ ((-1 : ℝ) ^ j / ((j.factorial : ℝ) * 2 ^ j)) * t ^ (2 * j) := by
    ext t
    rw [show -(t ^ 2 / 2) = (-1 : ℝ) * (t ^ 2 / 2) by ring, mul_pow, div_pow, ← pow_mul]
    ring
  rw [hrew, intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _),
    sub_zero]
  have h1 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have h2 : (2 : ℝ) ^ j ≠ 0 := by positivity
  have h3 : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp [h1, h2, h3]

/-- One-line upper bound `stdNormalTail z ≤ q` for `z ≥ 0` via integrated odd Taylor. -/
private lemma stdNormalTail_le_of_taylor_odd (n : ℕ) {z I_lo q : ℝ} (hz : 0 ≤ z)
    (hI_nn : 0 ≤ I_lo)
    (hI : I_lo ≤ ∑ j ∈ Finset.range (2 * n + 2),
      (-1 : ℝ) ^ j * z ^ (2 * j + 1) / ((j.factorial : ℝ) * 2 ^ j * (2 * j + 1)))
    (hq : 1 / 2 - (100000 / 250663 : ℝ) * I_lo ≤ q) :
    stdNormalTail z ≤ q := by
  have hsub := two_mul_stdNormalTail_eq hz
  have hfactor : ∫ t in (0 : ℝ)..z, gaussianPDFReal 0 1 t =
      (√(2 * π))⁻¹ * ∫ t in (0 : ℝ)..z, rexp (-t ^ 2 / 2) := by
    simp_rw [gaussianPDFReal_zero_one_eq]
    exact intervalIntegral.integral_const_mul _ _
  rw [hfactor] at hsub
  have hI' : I_lo ≤ ∫ t in (0 : ℝ)..z, rexp (-t ^ 2 / 2) :=
    hI.trans (taylor_odd_le_integral_zero_exp_neg_sq_div_two n hz)
  have hprod := mul_le_mul le_inv_sqrt_two_pi hI' hI_nn (by positivity)
  linarith

/-- One-line lower bound `q ≤ stdNormalTail z` for `z ≥ 0` via integrated even Taylor. -/
private lemma le_stdNormalTail_of_taylor_even (n : ℕ) {z I_hi q : ℝ} (hz : 0 ≤ z)
    (hI : ∑ j ∈ Finset.range (2 * n + 1),
      (-1 : ℝ) ^ j * z ^ (2 * j + 1) / ((j.factorial : ℝ) * 2 ^ j * (2 * j + 1)) ≤ I_hi)
    (hq : q ≤ 1 / 2 - (100000 / 250662 : ℝ) * I_hi) :
    q ≤ stdNormalTail z := by
  have hsub := two_mul_stdNormalTail_eq hz
  have hfactor : ∫ t in (0 : ℝ)..z, gaussianPDFReal 0 1 t =
      (√(2 * π))⁻¹ * ∫ t in (0 : ℝ)..z, rexp (-t ^ 2 / 2) := by
    simp_rw [gaussianPDFReal_zero_one_eq]
    exact intervalIntegral.integral_const_mul _ _
  rw [hfactor] at hsub
  have hI' : ∫ t in (0 : ℝ)..z, rexp (-t ^ 2 / 2) ≤ I_hi :=
    (integral_zero_exp_neg_sq_div_two_le_taylor_even n hz).trans hI
  have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..z, rexp (-t ^ 2 / 2) :=
    intervalIntegral.integral_nonneg hz fun _ _ ↦ Real.exp_nonneg _
  have hprod := mul_le_mul inv_sqrt_two_pi_le hI' hint_nn (by positivity)
  linarith

/-- One-line numeric certificate for a right-hand ramp integral `∫_{y₁}^{y₂} (c y + d - u₀)² φ(y-u)`
given rational bounds `φ(y₁ - u) ≤ p_hi`, `e_lo ≤ exp (-(y₁ - u) * (y₂ - y₁))`,
`Q(0) ≤ Q0`, and `0 ≤ QL ≤ Q(y₂ - y₁)`. -/
private lemma ramp_right_le_of_bounds {y₁ y₂ u c d u₀ p_hi e_lo Q0 QL q : ℝ}
    (hy : y₁ ≤ y₂) (hu : u < y₁)
    (hphi : gaussianPDFReal 0 1 (y₁ - u) ≤ p_hi)
    (heL : e_lo ≤ rexp (-(y₁ - u) * (y₂ - y₁)))
    (hQ0 : rampExpPolyQ (y₁ - u) c (c * y₁ + d - u₀) 0 ≤ Q0)
    (hQL_nn : 0 ≤ QL)
    (hQL : QL ≤ rampExpPolyQ (y₁ - u) c (c * y₁ + d - u₀) (y₂ - y₁))
    (hq : p_hi * (Q0 - QL * e_lo) ≤ q) :
    ∫ y in Set.Ioc y₁ y₂, (c * y + d - u₀) ^ 2 * gaussianPDFReal 0 1 (y - u) ≤ q := by
  have h1 := integral_Ioc_affine_sq_mul_gaussianPDFReal_le_right hy hu c d u₀
  have hI_nn : 0 ≤ ∫ y in Set.Ioc y₁ y₂,
      (c * y + d - u₀) ^ 2 * gaussianPDFReal 0 1 (y - u) :=
    setIntegral_nonneg measurableSet_Ioc fun _ _ ↦
      mul_nonneg (sq_nonneg _) (gaussianPDFReal_nonneg ..)
  have hphi_pos : 0 < gaussianPDFReal 0 1 (y₁ - u) :=
    gaussianPDFReal_pos 0 1 (y₁ - u) one_ne_zero
  have hprod_nn : 0 ≤ rampExpPolyQ (y₁ - u) c (c * y₁ + d - u₀) 0 -
      rampExpPolyQ (y₁ - u) c (c * y₁ + d - u₀) (y₂ - y₁) *
        rexp (-(y₁ - u) * (y₂ - y₁)) :=
    nonneg_of_mul_nonneg_right (hI_nn.trans h1) hphi_pos
  have hQL_e : QL * e_lo ≤
      rampExpPolyQ (y₁ - u) c (c * y₁ + d - u₀) (y₂ - y₁) *
        rexp (-(y₁ - u) * (y₂ - y₁)) :=
    (mul_le_mul_of_nonneg_left heL hQL_nn).trans
      (mul_le_mul_of_nonneg_right hQL (Real.exp_nonneg _))
  have hdiff : rampExpPolyQ (y₁ - u) c (c * y₁ + d - u₀) 0 -
      rampExpPolyQ (y₁ - u) c (c * y₁ + d - u₀) (y₂ - y₁) *
        rexp (-(y₁ - u) * (y₂ - y₁)) ≤ Q0 - QL * e_lo := by linarith
  have h3 : gaussianPDFReal 0 1 (y₁ - u) *
      (rampExpPolyQ (y₁ - u) c (c * y₁ + d - u₀) 0 -
        rampExpPolyQ (y₁ - u) c (c * y₁ + d - u₀) (y₂ - y₁) *
          rexp (-(y₁ - u) * (y₂ - y₁))) ≤ p_hi * (Q0 - QL * e_lo) :=
    (mul_le_mul_of_nonneg_left hdiff hphi_pos.le).trans
      (mul_le_mul_of_nonneg_right hphi (hprod_nn.trans hdiff))
  exact (h1.trans h3).trans hq

/-- Symmetric one-line numeric certificate for a left-hand ramp integral
`∫_{y₁}^{y₂} (c y + d - u₀)² φ(y - u)` (`y₁ ≤ y₂ < u`). -/
private lemma ramp_left_le_of_bounds {y₁ y₂ u c d u₀ p_hi e_lo Q0 QL q : ℝ}
    (hy : y₁ ≤ y₂) (hu : y₂ < u)
    (hphi : gaussianPDFReal 0 1 (u - y₂) ≤ p_hi)
    (heL : e_lo ≤ rexp (-(u - y₂) * (y₂ - y₁)))
    (hQ0 : rampExpPolyQ (u - y₂) (-c) (c * y₂ + d - u₀) 0 ≤ Q0)
    (hQL_nn : 0 ≤ QL)
    (hQL : QL ≤ rampExpPolyQ (u - y₂) (-c) (c * y₂ + d - u₀) (y₂ - y₁))
    (hq : p_hi * (Q0 - QL * e_lo) ≤ q) :
    ∫ y in Set.Ioc y₁ y₂, (c * y + d - u₀) ^ 2 * gaussianPDFReal 0 1 (y - u) ≤ q := by
  have h1 := integral_Ioc_affine_sq_mul_gaussianPDFReal_le_left hy hu c d u₀
  have hI_nn : 0 ≤ ∫ y in Set.Ioc y₁ y₂,
      (c * y + d - u₀) ^ 2 * gaussianPDFReal 0 1 (y - u) :=
    setIntegral_nonneg measurableSet_Ioc fun _ _ ↦
      mul_nonneg (sq_nonneg _) (gaussianPDFReal_nonneg ..)
  have hphi_pos : 0 < gaussianPDFReal 0 1 (u - y₂) :=
    gaussianPDFReal_pos 0 1 (u - y₂) one_ne_zero
  have hprod_nn : 0 ≤ rampExpPolyQ (u - y₂) (-c) (c * y₂ + d - u₀) 0 -
      rampExpPolyQ (u - y₂) (-c) (c * y₂ + d - u₀) (y₂ - y₁) *
        rexp (-(u - y₂) * (y₂ - y₁)) :=
    nonneg_of_mul_nonneg_right (hI_nn.trans h1) hphi_pos
  have hQL_e : QL * e_lo ≤
      rampExpPolyQ (u - y₂) (-c) (c * y₂ + d - u₀) (y₂ - y₁) *
        rexp (-(u - y₂) * (y₂ - y₁)) :=
    (mul_le_mul_of_nonneg_left heL hQL_nn).trans
      (mul_le_mul_of_nonneg_right hQL (Real.exp_nonneg _))
  have hdiff : rampExpPolyQ (u - y₂) (-c) (c * y₂ + d - u₀) 0 -
      rampExpPolyQ (u - y₂) (-c) (c * y₂ + d - u₀) (y₂ - y₁) *
        rexp (-(u - y₂) * (y₂ - y₁)) ≤ Q0 - QL * e_lo := by linarith
  have h3 : gaussianPDFReal 0 1 (u - y₂) *
      (rampExpPolyQ (u - y₂) (-c) (c * y₂ + d - u₀) 0 -
        rampExpPolyQ (u - y₂) (-c) (c * y₂ + d - u₀) (y₂ - y₁) *
          rexp (-(u - y₂) * (y₂ - y₁))) ≤ p_hi * (Q0 - QL * e_lo) :=
    (mul_le_mul_of_nonneg_left hdiff hphi_pos.le).trans
      (mul_le_mul_of_nonneg_right hphi (hprod_nn.trans hdiff))
  exact (h1.trans h3).trans hq

/-- Fast 2-stage squaring upper bound on `rexp (-u) ≤ q` (`u ≥ 0`, power `16 = 4 × 4`) avoiding
large rational denominators in `norm_num`. -/
private lemma exp_neg_le_of_taylor16 {u q₁ q₂ q : ℝ} (hu : 0 ≤ u)
    (h1 : 1 - (u / 16) + (u / 16) ^ 2 / 2 - (u / 16) ^ 3 / 6 + (u / 16) ^ 4 / 24 ≤ q₁)
    (h2 : q₁ ^ 4 ≤ q₂) (h3 : q₂ ^ 4 ≤ q) :
    rexp (-u) ≤ q := by
  have hbase : rexp (-(u / 16)) ≤ q₁ := by
    have ht := exp_neg_le_expNegPartialSum_even 2 (u := u / 16) (by positivity)
    unfold expNegPartialSum at ht
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at ht
    norm_num at ht
    linarith
  have hpow4 : (rexp (-(u / 16))) ^ 4 ≤ q₂ :=
    (pow_le_pow_left₀ (Real.exp_nonneg _) hbase 4).trans h2
  have hpow16 : ((rexp (-(u / 16))) ^ 4) ^ 4 ≤ q :=
    (pow_le_pow_left₀ (pow_nonneg (Real.exp_nonneg _) 4) hpow4 4).trans h3
  have heq : rexp (-u) = ((rexp (-(u / 16))) ^ 4) ^ 4 := by
    rw [← pow_mul, ← Real.exp_nat_mul]
    congr 1; ring
  rwa [heq]

/-- Fast 2-stage squaring lower bound `q ≤ rexp (-u)` (`u ≥ 0`, power `8 = 4 × 2`). -/
private lemma le_exp_neg_of_taylor8 {u q₁ q₂ q : ℝ} (hu : 0 ≤ u)
    (hq₁_nn : 0 ≤ q₁) (hq₂_nn : 0 ≤ q₂)
    (h1 : q₁ ≤ 1 - (u / 8) + (u / 8) ^ 2 / 2 - (u / 8) ^ 3 / 6 +
      (u / 8) ^ 4 / 24 - (u / 8) ^ 5 / 120)
    (h2 : q₂ ≤ q₁ ^ 4) (h3 : q ≤ q₂ ^ 2) :
    q ≤ rexp (-u) := by
  have hbase : q₁ ≤ rexp (-(u / 8)) := by
    have ht := expNegPartialSum_odd_le_exp_neg 2 (u := u / 8) (by positivity)
    unfold expNegPartialSum at ht
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at ht
    norm_num at ht
    linarith
  have hpow4 : q₂ ≤ (rexp (-(u / 8))) ^ 4 :=
    h2.trans (pow_le_pow_left₀ hq₁_nn hbase 4)
  have hpow8 : q ≤ ((rexp (-(u / 8))) ^ 4) ^ 2 :=
    h3.trans (pow_le_pow_left₀ hq₂_nn hpow4 2)
  have heq : rexp (-u) = ((rexp (-(u / 8))) ^ 4) ^ 2 := by
    rw [← pow_mul, ← Real.exp_nat_mul]
    congr 1; ring
  rwa [heq]

/-- Fast upper bound on `gaussianPDFReal 0 1 z` via `exp_neg_le_of_taylor16`. -/
private lemma gaussianPDFReal_le_of_taylor16 {z q₁ q₂ q₃ q : ℝ}
    (h1 : 1 - (z ^ 2 / 32) + (z ^ 2 / 32) ^ 2 / 2 - (z ^ 2 / 32) ^ 3 / 6 +
      (z ^ 2 / 32) ^ 4 / 24 ≤ q₁)
    (h2 : q₁ ^ 4 ≤ q₂) (h3 : q₂ ^ 4 ≤ q₃) (hq : (100000 / 250662 : ℝ) * q₃ ≤ q) :
    gaussianPDFReal 0 1 z ≤ q := by
  rw [gaussianPDFReal_zero_one_eq]
  have he : rexp (-z ^ 2 / 2) ≤ q₃ := by
    rw [show -z ^ 2 / 2 = -(z ^ 2 / 2) by ring]
    refine exp_neg_le_of_taylor16 (by positivity) ?_ h2 h3
    convert h1 using 1; ring
  exact (mul_le_mul inv_sqrt_two_pi_le he (Real.exp_nonneg _) (by positivity)).trans hq

/-- Fast upper bound on `stdNormalTail z` (`z > 0`) via `stdNormalTail_le_mills_c3` +
`gaussianPDFReal_le_of_taylor16`. -/
private lemma stdNormalTail_le_of_c3_taylor16 {z q₁ q₂ q₃ q : ℝ} (hz : 0 < z)
    (h1 : 1 - (z ^ 2 / 32) + (z ^ 2 / 32) ^ 2 / 2 - (z ^ 2 / 32) ^ 3 / 6 +
      (z ^ 2 / 32) ^ 4 / 24 ≤ q₁)
    (h2 : q₁ ^ 4 ≤ q₂) (h3 : q₂ ^ 4 ≤ q₃)
    (hq : (z ^ 2 + 2) / (z * (z ^ 2 + 3)) * ((100000 / 250662 : ℝ) * q₃) ≤ q) :
    stdNormalTail z ≤ q := by
  have hmills := stdNormalTail_le_mills_c3 hz
  have hphi := gaussianPDFReal_le_of_taylor16 (z := z) h1 h2 h3 le_rfl
  exact (hmills.trans (mul_le_mul_of_nonneg_left hphi (by positivity))).trans hq

/-! ### Part 5A: Certified 5-Level Pure Step + Voronoi Benchmark Bound (`< 184 / 1000`) -/

/-- Explicit rational 5-level pure step Stage 1 policy at `(k, σ) = (1 / 5, 5)`:
thresholds `±17 / 5, ±21 / 2`, levels `0, ±27 / 4, ±14`. -/
noncomputable def fiveLevelBenchmarkF : ℝ → ℝ :=
  oddFiveLevelPolicy (17 / 5) (21 / 2) (27 / 4) 14

/-- Explicit Voronoi Stage 2 decoder paired with `fiveLevelBenchmarkF`:
thresholds `±27 / 8, ±83 / 8`, levels `0, ±27 / 4, ±14`. -/
noncomputable def fiveLevelBenchmarkG : ℝ → ℝ :=
  oddFiveLevelPolicy (27 / 8) (83 / 8) (27 / 4) 14

/-- **Certified 5-Level Voronoi Benchmark Bound:**
`witsenhausenCost (1 / 5) 5 fiveLevelBenchmarkF fiveLevelBenchmarkG < 184 / 1000`. -/
theorem witsenhausenCost_fiveLevelVoronoi_benchmark_lt :
    witsenhausenCost (1 / 5) 5 fiveLevelBenchmarkF fiveLevelBenchmarkG < 184 / 1000 := by
  have hgen := witsenhausenCost_oddFiveLevelVoronoi_le (1 / 5) (σ := 5)
    (t₁ := 17 / 5) (t₂ := 21 / 2) (c₁ := 27 / 4) (c₂ := 14)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hg_eq : oddFiveLevelPolicy ((27 / 4 : ℝ) / 2) ((27 / 4 + 14) / 2) (27 / 4) 14 =
      fiveLevelBenchmarkG := by
    unfold fiveLevelBenchmarkG; congr 1 <;> norm_num
  rw [hg_eq] at hgen
  -- Simplify rational arguments
  have hz1 : (17 / 5 : ℝ) / 5 = 17 / 25 := by norm_num
  have hz2 : (21 / 2 : ℝ) / 5 = 21 / 10 := by norm_num
  have hc1h : (27 / 4 : ℝ) / 2 = 27 / 8 := by norm_num
  have hcmid : ((27 / 4 : ℝ) + 14) / 2 = 83 / 8 := by norm_num
  have hcdiff : (14 - (27 / 4 : ℝ)) / 2 = 29 / 8 := by norm_num
  have hc3 : 3 * (27 / 4 : ℝ) / 2 = 81 / 8 := by norm_num
  have hcfar : (14 : ℝ) - 27 / 8 = 85 / 8 := by norm_num
  rw [hz1, hz2, hc1h, hcmid, hcdiff, hc3, hcfar] at hgen
  -- Certified brackets on T(17/25), T(21/10), φ(17/25), φ(21/10)
  have hT1_lo : (993 / 4000 : ℝ) ≤ stdNormalTail (17 / 25) := by
    refine le_stdNormalTail_of_taylor_even 2 (I_hi := 1972 / 3125) (by norm_num) ?_ (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
  have hT1_hi : stdNormalTail (17 / 25) ≤ (12413 / 50000 : ℝ) := by
    refine stdNormalTail_le_of_taylor_odd 2 (I_lo := 63103 / 100000) (by norm_num) (by norm_num)
      ?_ (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
  have hT2_lo : (893 / 50000 : ℝ) ≤ stdNormalTail (21 / 10) := by
    refine le_stdNormalTail_of_taylor_even 6 (I_hi := 120854 / 100000)
      (by norm_num) ?_ (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
  have hT2_hi : stdNormalTail (21 / 10) ≤ (1787 / 100000 : ℝ) := by
    refine stdNormalTail_le_of_taylor_odd 6 (I_lo := 120853 / 100000) (by norm_num) (by norm_num)
      ?_ (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
  have hP1_lo : (31659 / 100000 : ℝ) ≤ gaussianPDFReal 0 1 (17 / 25) :=
    le_gaussianPDFReal_of_pow_taylor5 2 (by norm_num) (by norm_num) (by norm_num)
  have hP2_lo : (1759 / 40000 : ℝ) ≤ gaussianPDFReal 0 1 (21 / 10) := by
    rw [gaussianPDFReal_zero_one_eq]
    have he : (11023 / 100000 : ℝ) ≤ rexp (-(21 / 10 : ℝ) ^ 2 / 2) := by
      rw [show -(21 / 10 : ℝ) ^ 2 / 2 = -((21 / 10 : ℝ) ^ 2 / 2) by ring]
      exact le_exp_neg_of_taylor8 (q₁ := 75909 / 100000) (q₂ := 16601 / 50000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hmul := mul_le_mul le_inv_sqrt_two_pi he (by norm_num) (by positivity)
    linarith
  -- Certified Stage 2 upper bounds via C3 + 2-stage squaring
  have hT_27_8 : stdNormalTail (27 / 8) ≤ (371 / 1000000 : ℝ) :=
    stdNormalTail_le_of_c3_taylor16 (q₁ := 14011 / 20000) (q₂ := 12043 / 50000)
      (q₃ := 4207 / 1250000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hT_29_8 : stdNormalTail (29 / 8) ≤ (73 / 500000 : ℝ) :=
    stdNormalTail_le_of_c3_taylor16 (q₁ := 16583 / 25000) (q₂ := 121 / 625)
      (q₃ := 14049 / 10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hT_83_8 : stdNormalTail (83 / 8) ≤ (1 / 10 ^ 10 : ℝ) :=
    stdNormalTail_le_of_ge_nine (by norm_num)
  have hT_81_8 : stdNormalTail (81 / 8) ≤ (1 / 10 ^ 10 : ℝ) :=
    stdNormalTail_le_of_ge_nine (by norm_num)
  have hT_85_8 : stdNormalTail (85 / 8) ≤ (1 / 10 ^ 10 : ℝ) :=
    stdNormalTail_le_of_ge_nine (by norm_num)
  -- Nonnegativity of conditional risks for monotonicity of products
  have hr0_nn : 0 ≤ 2 * (27 / 4 : ℝ) ^ 2 * stdNormalTail (27 / 8) +
      2 * (14 : ℝ) ^ 2 * stdNormalTail (83 / 8) := by
    have := stdNormalTail_nonneg (27 / 8); have := stdNormalTail_nonneg (83 / 8); positivity
  have hr1_nn : 0 ≤ (27 / 4 : ℝ) ^ 2 * stdNormalTail (27 / 8) +
      (14 - 27 / 4 : ℝ) ^ 2 * stdNormalTail (29 / 8) +
      (27 / 4 + 14 : ℝ) ^ 2 * stdNormalTail (81 / 8) := by
    have := stdNormalTail_nonneg (27 / 8); have := stdNormalTail_nonneg (29 / 8)
    have := stdNormalTail_nonneg (81 / 8); positivity
  have hr2_nn : 0 ≤ (14 - 27 / 4 : ℝ) ^ 2 * stdNormalTail (29 / 8) +
      (2 * 14 : ℝ) ^ 2 * stdNormalTail (85 / 8) := by
    have := stdNormalTail_nonneg (29 / 8); have := stdNormalTail_nonneg (85 / 8); positivity
  have hb0 := mul_le_mul
    (show (1 / 2 : ℝ) - stdNormalTail (17 / 25) ≤ 1 / 2 - 993 / 4000 by linarith)
    (show 2 * (27 / 4 : ℝ) ^ 2 * stdNormalTail (27 / 8) +
        2 * (14 : ℝ) ^ 2 * stdNormalTail (83 / 8) ≤
      2 * (27 / 4 : ℝ) ^ 2 * (371 / 1000000) + 2 * (14 : ℝ) ^ 2 * (1 / 10 ^ 10) by linarith)
    hr0_nn (by norm_num)
  have hb1 := mul_le_mul
    (show stdNormalTail (17 / 25) - stdNormalTail (21 / 10) ≤ 12413 / 50000 - 893 / 50000 by
      linarith)
    (show (27 / 4 : ℝ) ^ 2 * stdNormalTail (27 / 8) +
        (14 - 27 / 4 : ℝ) ^ 2 * stdNormalTail (29 / 8) +
        (27 / 4 + 14 : ℝ) ^ 2 * stdNormalTail (81 / 8) ≤
      (27 / 4 : ℝ) ^ 2 * (371 / 1000000) + (14 - 27 / 4 : ℝ) ^ 2 * (73 / 500000) +
        (27 / 4 + 14 : ℝ) ^ 2 * (1 / 10 ^ 10) by linarith)
    hr1_nn (by norm_num)
  have hb2 := mul_le_mul hT2_hi
    (show (14 - 27 / 4 : ℝ) ^ 2 * stdNormalTail (29 / 8) +
        (2 * 14 : ℝ) ^ 2 * stdNormalTail (85 / 8) ≤
      (14 - 27 / 4 : ℝ) ^ 2 * (73 / 500000) + (2 * 14 : ℝ) ^ 2 * (1 / 10 ^ 10) by linarith)
    hr2_nn (by norm_num)
  unfold fiveLevelBenchmarkF
  linarith only [hgen, hT1_hi, hT2_hi, hP1_lo, hP2_lo, hb0, hb1, hb2]

/-- **5-Level Voronoi Optimal Cost Certificate:** `optimalCost (1 / 5) 5 < 184 / 1000`. -/
theorem optimalCost_benchmark_lt_fiveLevelVoronoi : optimalCost (1 / 5) 5 < 184 / 1000 := by
  have hf : Measurable fiveLevelBenchmarkF := measurable_oddFiveLevelPolicy ..
  have hg : Measurable fiveLevelBenchmarkG := measurable_oddFiveLevelPolicy ..
  have hfin : witsenhausenECost (1 / 5) 5 fiveLevelBenchmarkF fiveLevelBenchmarkG ≠ ⊤ :=
    witsenhausenECost_ne_top_of_bounded (1 / 5) 5 hf hg
      (abs_oddFiveLevelPolicy_le (by norm_num) (by norm_num) _ _)
      (abs_oddFiveLevelPolicy_le (by norm_num) (by norm_num) _ _)
  exact lt_of_le_of_lt (optimalCost_le (1 / 5) 5 hf hg hfin)
    witsenhausenCost_fiveLevelVoronoi_benchmark_lt

/-! ### Part 5B: Certified 5-Piece Sloped-Step + 2-Ramp Benchmark Bound (`< 17 / 100`) -/

/-- Explicit rational 5-piece sloped-step Stage 1 policy at `(k, σ) = (1 / 5, 5)`:
thresholds `±10 / 3, ±10`, inner slope `a = 9 / 250`, intercepts `0, ±317 / 50`,
flat outer level `±67 / 5`. -/
noncomputable def slopedRampBenchmarkF : ℝ → ℝ :=
  oddFivePieceSlopedPolicy (10 / 3) 10 (9 / 250) (9 / 250) (317 / 50) (67 / 5)

/-- Explicit rational 2-ramp piecewise-affine Stage 2 policy paired with `slopedRampBenchmarkF`:
flat levels `0, ±131 / 20, ±67 / 5` with linear transition ramps on `±(3, 19 / 5]` (from `3 / 25`
to `323 / 50`) and `±(10, 54 / 5]` (from `67 / 10` to `67 / 5`), whose endpoints match the Stage 1
branch ranges for clean antitone–monotone kernel decoupling. -/
noncomputable def slopedRampBenchmarkG : ℝ → ℝ :=
  oddTwoRampPolicy 3 (19 / 5) 10 (54 / 5) (3 / 25) (323 / 50) (131 / 20)
    (67 / 10) (67 / 5) (67 / 5)

private lemma slopedRampG_eq_zero {y : ℝ} (h1 : -3 ≤ y) (h2 : y ≤ 3) :
    slopedRampBenchmarkG y = 0 := by
  unfold slopedRampBenchmarkG oddTwoRampPolicy
  dsimp only
  simp [show ¬ (54 / 5 : ℝ) < y by linarith, show ¬ (10 : ℝ) < y by linarith,
    show ¬ (19 / 5 : ℝ) < y by linarith, show ¬ (3 : ℝ) < y by linarith, h1]

private lemma slopedRampG_eq_ramp1_pos {y : ℝ} (h1 : 3 < y) (h2 : y ≤ 19 / 5) :
    slopedRampBenchmarkG y = (317 / 40 : ℝ) * y - 4731 / 200 := by
  unfold slopedRampBenchmarkG oddTwoRampPolicy
  dsimp only
  simp only [show ¬ (54 / 5 : ℝ) < y by linarith, show ¬ (10 : ℝ) < y by linarith,
    show ¬ (19 / 5 : ℝ) < y by linarith, h1, ↓reduceIte]
  ring

private lemma slopedRampG_eq_ramp1_neg {y : ℝ} (h1 : -(19 / 5) ≤ y) (h2 : y < -3) :
    slopedRampBenchmarkG y = (317 / 40 : ℝ) * y + 4731 / 200 := by
  unfold slopedRampBenchmarkG oddTwoRampPolicy
  dsimp only
  simp only [show ¬ (54 / 5 : ℝ) < y by linarith, show ¬ (10 : ℝ) < y by linarith,
    show ¬ (19 / 5 : ℝ) < y by linarith, show ¬ (3 : ℝ) < y by linarith,
    show ¬ -(3 : ℝ) ≤ y by linarith, h1, ↓reduceIte]
  ring

private lemma slopedRampG_eq_d1_pos {y : ℝ} (h1 : 19 / 5 < y) (h2 : y ≤ 10) :
    slopedRampBenchmarkG y = 131 / 20 := by
  unfold slopedRampBenchmarkG oddTwoRampPolicy
  dsimp only
  simp [show ¬ (54 / 5 : ℝ) < y by linarith, show ¬ (10 : ℝ) < y by linarith, h1]

private lemma slopedRampG_eq_d1_neg {y : ℝ} (h1 : -10 ≤ y) (h2 : y < -(19 / 5)) :
    slopedRampBenchmarkG y = -(131 / 20) := by
  unfold slopedRampBenchmarkG oddTwoRampPolicy
  dsimp only
  simp [show ¬ (54 / 5 : ℝ) < y by linarith, show ¬ (10 : ℝ) < y by linarith,
    show ¬ (19 / 5 : ℝ) < y by linarith, show ¬ (3 : ℝ) < y by linarith,
    show ¬ -(3 : ℝ) ≤ y by linarith, show ¬ -(19 / 5 : ℝ) ≤ y by linarith, h1]

private lemma slopedRampG_eq_ramp2_pos {y : ℝ} (h1 : 10 < y) (h2 : y ≤ 54 / 5) :
    slopedRampBenchmarkG y = (67 / 8 : ℝ) * y - 1541 / 20 := by
  unfold slopedRampBenchmarkG oddTwoRampPolicy
  dsimp only
  simp only [show ¬ (54 / 5 : ℝ) < y by linarith, h1, ↓reduceIte]
  ring

private lemma slopedRampG_eq_d2_pos {y : ℝ} (h1 : 54 / 5 < y) :
    slopedRampBenchmarkG y = 67 / 5 := by
  unfold slopedRampBenchmarkG oddTwoRampPolicy
  dsimp only
  simp [h1]

private lemma abs_slopedRampG_le (y : ℝ) : |slopedRampBenchmarkG y| ≤ 67 / 5 :=
  abs_oddTwoRampPolicy_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) y

/-- Certified brackets on `T(2/3), T(2), φ(0), φ(2/3), φ(2)` used across Stage 1 & Stage 2. -/
private lemma slopedRamp_T_P_bounds :
    ((252491 / 1000000 : ℝ) ≤ stdNormalTail (2 / 3) ∧
      stdNormalTail (2 / 3) ≤ 252493 / 1000000) ∧
    ((5687 / 250000 : ℝ) ≤ stdNormalTail 2 ∧ stdNormalTail 2 ≤ 22751 / 1000000) ∧
    ((199471 / 500000 : ℝ) ≤ gaussianPDFReal 0 1 0 ∧
      gaussianPDFReal 0 1 0 ≤ 12467 / 31250) ∧
    ((319447 / 1000000 : ℝ) ≤ gaussianPDFReal 0 1 (2 / 3) ∧
      gaussianPDFReal 0 1 (2 / 3) ≤ 6389 / 20000) ∧
    ((13497 / 250000 : ℝ) ≤ gaussianPDFReal 0 1 2 ∧
      gaussianPDFReal 0 1 2 ≤ 10799 / 200000) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · refine le_stdNormalTail_of_taylor_even 2 (I_hi := 62041 / 100000)
      (by norm_num) ?_ (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
  · refine stdNormalTail_le_of_taylor_odd 2 (I_lo := 620409 / 1000000)
      (by norm_num) (by norm_num) ?_ (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
  · refine le_stdNormalTail_of_taylor_even 6 (I_hi := 1196289 / 1000000)
      (by norm_num) ?_ (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
  · refine stdNormalTail_le_of_taylor_odd 6 (I_lo := 18692 / 15625)
      (by norm_num) (by norm_num) ?_ (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
  · rw [gaussianPDFReal_zero_one_eq, show -(0 : ℝ) ^ 2 / 2 = 0 by norm_num, Real.exp_zero, mul_one]
    linarith [le_inv_sqrt_two_pi]
  · rw [gaussianPDFReal_zero_one_eq, show -(0 : ℝ) ^ 2 / 2 = 0 by norm_num, Real.exp_zero, mul_one]
    linarith [inv_sqrt_two_pi_le]
  · exact le_gaussianPDFReal_of_pow_taylor5 2 (by norm_num) (by norm_num) (by norm_num)
  · exact gaussianPDFReal_le_of_pow_taylor4 2 (by norm_num) (by norm_num)
  · rw [gaussianPDFReal_zero_one_eq]
    have he : (4229 / 31250 : ℝ) ≤ rexp (-(2 : ℝ) ^ 2 / 2) := by
      rw [show -(2 : ℝ) ^ 2 / 2 = -(2 : ℝ) by ring]
      exact le_exp_neg_of_taylor8 (q₁ := 1947 / 2500) (q₂ := 36787 / 100000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hmul := mul_le_mul le_inv_sqrt_two_pi he (by norm_num) (by positivity)
    linarith
  · exact gaussianPDFReal_le_of_taylor16 (q₁ := 353 / 400) (q₂ := 30327 / 50000)
      (q₃ := 1353437 / 10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Certified combined bound on half-line Stage 1 plus matched Stage 2 for `slopedRampBenchmarkF`.
-/
private lemma slopedRamp_stage1_and_matched_le :
    (1 / 5 : ℝ) ^ 2 *
        (∫ x in Set.Ioi (0 : ℝ), (slopedRampBenchmarkF x - x) ^ 2 ∂(stateMeasure 5)) +
      (∫ x in Set.Ioc (0 : ℝ) (10 / 3), ((9 / 250 : ℝ) * x + 0) ^ 2 ∂(stateMeasure 5)) +
      (∫ x in Set.Ioc (10 / 3 : ℝ) 10,
        ((9 / 250 : ℝ) * x + (317 / 50 - 131 / 20)) ^ 2 ∂(stateMeasure 5)) ≤
      7037 / 100000 := by
  obtain ⟨⟨hT1_lo, hT1_hi⟩, ⟨hT2_lo, hT2_hi⟩, _, ⟨hP1_lo, hP1_hi⟩, ⟨hP2_lo, hP2_hi⟩⟩ :=
    slopedRamp_T_P_bounds
  unfold slopedRampBenchmarkF
  rw [stage1_Ioi_oddFivePieceSlopedPolicy (by norm_num) (by norm_num)]
  rw [stateMeasure,
    integral_Ioc_affine_sq_gaussianReal_zero (by norm_num) (by norm_num),
    integral_Ioc_affine_sq_gaussianReal_zero (by norm_num) (by norm_num),
    integral_Ioi_affine_sq_gaussianReal_zero (by norm_num),
    integral_Ioc_affine_sq_gaussianReal_zero (by norm_num) (by norm_num),
    integral_Ioc_affine_sq_gaussianReal_zero (by norm_num) (by norm_num)]
  have hz0 : (0 : ℝ) / 5 = 0 := by norm_num
  have hz1 : (10 / 3 : ℝ) / 5 = 2 / 3 := by norm_num
  have hz2 : (10 : ℝ) / 5 = 2 := by norm_num
  rw [hz0, hz1, hz2, stdNormalTail_zero]
  linarith

/-- Helper splitting a set integral of a 4-term sum of integrable functions. -/
private lemma setIntegral_add_four {μ : Measure ℝ} {s : Set ℝ} {f₁ f₂ f₃ f₄ : ℝ → ℝ}
    (h₁ : IntegrableOn f₁ s μ) (h₂ : IntegrableOn f₂ s μ)
    (h₃ : IntegrableOn f₃ s μ) (h₄ : IntegrableOn f₄ s μ) :
    ∫ x in s, (((f₁ x + f₂ x) + f₃ x) + f₄ x) ∂μ =
      (∫ x in s, f₁ x ∂μ) + (∫ x in s, f₂ x ∂μ) + (∫ x in s, f₃ x ∂μ) + ∫ x in s, f₄ x ∂μ := by
  have h12 : IntegrableOn (fun x ↦ f₁ x + f₂ x) s μ := h₁.add h₂
  have h123 : IntegrableOn (fun x ↦ (f₁ x + f₂ x) + f₃ x) s μ := h12.add h₃
  rw [integral_add h123 h₄, integral_add h12 h₃, integral_add h₁ h₂]

/-- Helper splitting a set integral of a 5-term sum of integrable functions. -/
private lemma setIntegral_add_five {μ : Measure ℝ} {s : Set ℝ} {f₁ f₂ f₃ f₄ f₅ : ℝ → ℝ}
    (h₁ : IntegrableOn f₁ s μ) (h₂ : IntegrableOn f₂ s μ) (h₃ : IntegrableOn f₃ s μ)
    (h₄ : IntegrableOn f₄ s μ) (h₅ : IntegrableOn f₅ s μ) :
    ∫ x in s, ((((f₁ x + f₂ x) + f₃ x) + f₄ x) + f₅ x) ∂μ =
      (∫ x in s, f₁ x ∂μ) + (∫ x in s, f₂ x ∂μ) + (∫ x in s, f₃ x ∂μ) +
        (∫ x in s, f₄ x ∂μ) + ∫ x in s, f₅ x ∂μ := by
  have h12 : IntegrableOn (fun x ↦ f₁ x + f₂ x) s μ := h₁.add h₂
  have h123 : IntegrableOn (fun x ↦ (f₁ x + f₂ x) + f₃ x) s μ := h12.add h₃
  have h1234 : IntegrableOn (fun x ↦ ((f₁ x + f₂ x) + f₃ x) + f₄ x) s μ := h123.add h₄
  rw [integral_add h1234 h₅, integral_add h123 h₄, integral_add h12 h₃, integral_add h₁ h₂]

/-- Helper combining the 3 nonnegative-factor bounds in a decoupled tail inequality. -/
private lemma decoupled_comb_le {lhs wL wR eU IL IR IP wL_hi wR_hi eU_hi IL_hi IR_hi IP_hi : ℝ}
    (hdec : lhs ≤ wL * IL + wR * IR + eU * IP)
    (hwL : wL ≤ wL_hi) (hwR : wR ≤ wR_hi) (heU : eU ≤ eU_hi)
    (hIL : IL ≤ IL_hi) (hIR : IR ≤ IR_hi) (hIP : IP ≤ IP_hi)
    (hIL_nn : 0 ≤ IL) (hIR_nn : 0 ≤ IR) (hIP_nn : 0 ≤ IP)
    (hwL_nn : 0 ≤ wL_hi) (hwR_nn : 0 ≤ wR_hi) (heU_nn : 0 ≤ eU_hi) :
    lhs ≤ wL_hi * IL_hi + wR_hi * IR_hi + eU_hi * IP_hi := by
  have h1 := mul_le_mul hwL hIL hIL_nn hwL_nn
  have h2 := mul_le_mul hwR hIR hIR_nn hwR_nn
  have h3 := mul_le_mul heU hIP hIP_nn heU_nn
  linarith

private lemma slopedRamp_T_11_4_le : stdNormalTail (11 / 4) ≤ (599 / 200000 : ℝ) :=
  stdNormalTail_le_of_c3_taylor16 (q₁ := 78953 / 100000) (q₂ := 19429 / 50000)
    (q₃ := 113997 / 5000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma slopedRamp_phi_3_le : gaussianPDFReal 0 1 3 ≤ (2217 / 500000 : ℝ) :=
  gaussianPDFReal_le_of_taylor16 (q₁ := 37743 / 50000) (q₂ := 32469 / 100000)
    (q₃ := 55571 / 5000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma slopedRamp_exp_12_5_ge : (907 / 10000 : ℝ) ≤ rexp (-(12 / 5 : ℝ)) :=
  le_exp_neg_of_taylor8 (q₁ := 74081 / 100000) (q₂ := 15059 / 50000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma slopedRamp_T_19_5_le : stdNormalTail (19 / 5) ≤ (73 / 1000000 : ℝ) :=
  stdNormalTail_le_of_c3_taylor16 (q₁ := 31849 / 50000) (q₂ := 16463 / 100000)
    (q₃ := 3673 / 5000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Certified right-adjacent Stage 2 bound on `(3, 10]` for Branch 0 `(0, 10 / 3]`. -/
private lemma slopedRamp_branch0_adjR_le
    (hm0 : ∫ _ in Set.Ioc (0 : ℝ) (10 / 3), (1 : ℝ) ∂(stateMeasure 5) =
      1 / 2 - stdNormalTail (2 / 3))
    (hm1 : ∫ x in Set.Ioc (0 : ℝ) (10 / 3), x ∂(stateMeasure 5) =
      5 * (gaussianPDFReal 0 1 0 - gaussianPDFReal 0 1 (2 / 3)))
    (hw0L : ((10 / 3 : ℝ) * (∫ _ in Set.Ioc (0 : ℝ) (10 / 3), (1 : ℝ) ∂(stateMeasure 5)) -
      ∫ x in Set.Ioc (0 : ℝ) (10 / 3), x ∂(stateMeasure 5)) / (10 / 3 - 0) ≤ 3207 / 25000)
    (hw0R : ((∫ x in Set.Ioc (0 : ℝ) (10 / 3), x ∂(stateMeasure 5)) -
      0 * (∫ _ in Set.Ioc (0 : ℝ) (10 / 3), (1 : ℝ) ∂(stateMeasure 5))) / (10 / 3 - 0) ≤
      477 / 4000)
    (heu0R : ∫ x in Set.Ioc (0 : ℝ) (10 / 3),
      ((9 / 250 : ℝ) * x + 0 - 1 / 20) ^ 2 ∂(stateMeasure 5) ≤ 31 / 100000) :
    ∫ x in Set.Ioc (0 : ℝ) (10 / 3),
        (∫ y in Set.Ioc (3 : ℝ) 10,
          (slopedRampBenchmarkG y - ((9 / 250 : ℝ) * x + 0)) ^ 2 *
            gaussianPDFReal 0 1 (y - ((9 / 250 : ℝ) * x + 0))) ∂(stateMeasure 5) ≤
      (3207 / 25000 : ℝ) * (161 / 20000 + (131 / 20 - 1 / 20) ^ 2 * (73 / 1000000)) +
      (477 / 4000 : ℝ) * (243 / 20000 + (131 / 20 - 1 / 20) ^ 2 * (59 / 500000)) +
      (31 / 100000 : ℝ) * (599 / 200000) := by
  set g := slopedRampBenchmarkG
  have hg : Measurable g := measurable_oddTwoRampPolicy ..
  have hMg : ∀ y, |g y| ≤ 67 / 5 := abs_slopedRampG_le
  obtain ⟨⟨hT1_lo, hT1_hi⟩, _, ⟨hP0_lo, hP0_hi⟩, ⟨hP1_lo, hP1_hi⟩, _⟩ := slopedRamp_T_P_bounds
  have hdec := setIntegral_Ioc_tail_le_right (σ := 5) (xL := 0) (xR := 10 / 3)
    (a := 9 / 250) (b := 0) (u₀ := 1 / 20) (M := 67 / 5) (g := g) (S := Set.Ioc 3 10)
    (by norm_num) (by norm_num) hg measurableSet_Ioc (by norm_num) (by norm_num)
    (fun y hy ↦ by linarith [hy.1])
    (fun y hy ↦ by
      by_cases h19 : y ≤ 19 / 5
      · dsimp only [g]; rw [slopedRampG_eq_ramp1_pos hy.1 h19]; linarith [hy.1]
      · dsimp only [g]; rw [slopedRampG_eq_d1_pos (lt_of_not_ge h19) hy.2]; norm_num)
    (fun y _ ↦ hMg y) (by rw [hm0, hm1]; linarith)
  have hnormL : (9 / 250 : ℝ) * 0 + 0 = 0 := by norm_num
  have hnormR : (9 / 250 : ℝ) * (10 / 3) + 0 = 3 / 25 := by norm_num
  rw [hnormL, hnormR] at hdec
  have hsplit_R : ∀ u : ℝ,
      ∫ y in Set.Ioc (3 : ℝ) 10, (g y - 1 / 20) ^ 2 * gaussianPDFReal 0 1 (y - u) =
      (∫ y in Set.Ioc (3 : ℝ) (19 / 5),
        ((317 / 40 : ℝ) * y + (-(4731 / 200)) - 1 / 20) ^ 2 * gaussianPDFReal 0 1 (y - u)) +
      (131 / 20 - 1 / 20 : ℝ) ^ 2 * ∫ y in Set.Ioc (19 / 5 : ℝ) 10,
        gaussianPDFReal 0 1 (y - u) := by
    intro u
    have hu : Set.Ioc (3 : ℝ) 10 = Set.Ioc 3 (19 / 5) ∪ Set.Ioc (19 / 5) 10 :=
      (Set.Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)).symm
    have hdisj : Disjoint (Set.Ioc (3 : ℝ) (19 / 5)) (Set.Ioc (19 / 5) 10) :=
      Set.Ioc_disjoint_Ioc_of_le le_rfl
    have hint := integrable_sq_sub_mul_phi_of_bounded hg hMg (1 / 20) u
    rw [hu, setIntegral_union hdisj measurableSet_Ioc hint.integrableOn hint.integrableOn]
    congr 1
    · refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
      dsimp only [g]; rw [slopedRampG_eq_ramp1_pos hy.1 hy.2]; ring
    · rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
      dsimp only [g]; rw [slopedRampG_eq_d1_pos hy.1 hy.2]
  have hIL_le : ∫ y in Set.Ioc (3 : ℝ) 10, (g y - 1 / 20) ^ 2 * gaussianPDFReal 0 1 (y - 0) ≤
      161 / 20000 + (131 / 20 - 1 / 20) ^ 2 * (73 / 1000000) := by
    rw [hsplit_R 0]
    have hR := ramp_right_le_of_bounds (y₁ := 3) (y₂ := 19 / 5) (u := 0) (c := 317 / 40)
      (d := -(4731 / 200)) (u₀ := 1 / 20) (p_hi := 2217 / 500000) (e_lo := 907 / 10000)
      (Q0 := 2121 / 500) (QL := 1071 / 40) (q := 161 / 20000) (by norm_num) (by norm_num)
      (by rw [sub_zero]; exact slopedRamp_phi_3_le)
      (by rw [show -((3 : ℝ) - 0) * (19 / 5 - 3) = -(12 / 5 : ℝ) by norm_num]
          exact slopedRamp_exp_12_5_ge)
      (by unfold rampExpPolyQ; norm_num) (by norm_num)
      (by unfold rampExpPolyQ; norm_num) (by norm_num)
    have hF : ∫ y in Set.Ioc (19 / 5 : ℝ) 10, gaussianPDFReal 0 1 (y - 0) ≤ 73 / 1000000 := by
      have h1 := integral_Ioc_gaussianPDFReal_zero_one_sub_le_right (a := 19 / 5) (b := 10)
        (by norm_num) 0
      rw [sub_zero] at h1
      exact h1.trans slopedRamp_T_19_5_le
    linarith only [hR, hF]
  have hIR_le : ∫ y in Set.Ioc (3 : ℝ) 10,
      (g y - 1 / 20) ^ 2 * gaussianPDFReal 0 1 (y - 3 / 25) ≤
      243 / 20000 + (131 / 20 - 1 / 20) ^ 2 * (59 / 500000) := by
    rw [hsplit_R (3 / 25)]
    have hR := ramp_right_le_of_bounds (y₁ := 3) (y₂ := 19 / 5) (u := 3 / 25) (c := 317 / 40)
      (d := -(4731 / 200)) (u₀ := 1 / 20) (p_hi := 6309 / 1000000) (e_lo := 1997 / 20000)
      (Q0 := 5011 / 1000) (QL := 3863 / 125) (q := 243 / 20000) (by norm_num) (by norm_num)
      (by rw [show (3 : ℝ) - 3 / 25 = 72 / 25 by norm_num]
          exact gaussianPDFReal_le_of_taylor16 (q₁ := 4823 / 6250) (q₂ := 35461 / 100000)
            (q₃ := 158127 / 10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by rw [show -((3 : ℝ) - 3 / 25) * (19 / 5 - 3) = -(288 / 125 : ℝ) by norm_num]
          exact le_exp_neg_of_taylor8 (q₁ := 2343 / 3125) (q₂ := 79 / 250)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by unfold rampExpPolyQ; norm_num) (by norm_num)
      (by unfold rampExpPolyQ; norm_num) (by norm_num)
    have hF : ∫ y in Set.Ioc (19 / 5 : ℝ) 10, gaussianPDFReal 0 1 (y - 3 / 25) ≤ 59 / 500000 := by
      have h1 := integral_Ioc_gaussianPDFReal_zero_one_sub_le_right (a := 19 / 5) (b := 10)
        (by norm_num) (3 / 25)
      rw [show (19 / 5 : ℝ) - 3 / 25 = 92 / 25 by norm_num] at h1
      exact h1.trans (stdNormalTail_le_of_c3_taylor16 (q₁ := 32753 / 50000)
        (q₂ := 18413 / 100000) (q₃ := 2299 / 2000000) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
    linarith only [hR, hF]
  have hIP_le : ∫ y in Set.Ioc (3 : ℝ) 10, gaussianPDFReal 0 1 (y - 1 / 20) ≤ 599 / 200000 := by
    have h1 := integral_Ioc_gaussianPDFReal_zero_one_sub_le_right (a := 3) (b := 10)
      (by norm_num) (1 / 20)
    exact h1.trans ((stdNormalTail_antitone (by norm_num : (11 / 4 : ℝ) ≤ 3 - 1 / 20)).trans
      slopedRamp_T_11_4_le)
  exact decoupled_comb_le hdec hw0L hw0R heu0R hIL_le hIR_le hIP_le
    (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦
      mul_nonneg (sq_nonneg _) (gaussianPDFReal_nonneg ..))
    (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦
      mul_nonneg (sq_nonneg _) (gaussianPDFReal_nonneg ..))
    (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ gaussianPDFReal_nonneg ..)
    (by norm_num) (by norm_num) (by norm_num)

/-- Certified left-adjacent Stage 2 bound on `(-10, -3]` for Branch 0 `(0, 10 / 3]`. -/
private lemma slopedRamp_branch0_adjL_le
    (hm0 : ∫ _ in Set.Ioc (0 : ℝ) (10 / 3), (1 : ℝ) ∂(stateMeasure 5) =
      1 / 2 - stdNormalTail (2 / 3))
    (hm1 : ∫ x in Set.Ioc (0 : ℝ) (10 / 3), x ∂(stateMeasure 5) =
      5 * (gaussianPDFReal 0 1 0 - gaussianPDFReal 0 1 (2 / 3)))
    (hw0L : ((10 / 3 : ℝ) * (∫ _ in Set.Ioc (0 : ℝ) (10 / 3), (1 : ℝ) ∂(stateMeasure 5)) -
      ∫ x in Set.Ioc (0 : ℝ) (10 / 3), x ∂(stateMeasure 5)) / (10 / 3 - 0) ≤ 3207 / 25000)
    (hw0R : ((∫ x in Set.Ioc (0 : ℝ) (10 / 3), x ∂(stateMeasure 5)) -
      0 * (∫ _ in Set.Ioc (0 : ℝ) (10 / 3), (1 : ℝ) ∂(stateMeasure 5))) / (10 / 3 - 0) ≤
      477 / 4000)
    (heu0L : ∫ x in Set.Ioc (0 : ℝ) (10 / 3),
      ((9 / 250 : ℝ) * x + 0 - 3 / 50) ^ 2 ∂(stateMeasure 5) ≤ 3 / 10000) :
    ∫ x in Set.Ioc (0 : ℝ) (10 / 3),
        (∫ y in Set.Ioc (-10 : ℝ) (-3),
          (slopedRampBenchmarkG y - ((9 / 250 : ℝ) * x + 0)) ^ 2 *
            gaussianPDFReal 0 1 (y - ((9 / 250 : ℝ) * x + 0))) ∂(stateMeasure 5) ≤
      (3207 / 25000 : ℝ) * (431 / 50000 + (131 / 20 + 3 / 50) ^ 2 * (73 / 1000000)) +
      (477 / 4000 : ℝ) * (563 / 100000 + (131 / 20 + 3 / 50) ^ 2 * (9 / 200000)) +
      (3 / 10000 : ℝ) * (599 / 200000) := by
  set g := slopedRampBenchmarkG
  have hg : Measurable g := measurable_oddTwoRampPolicy ..
  have hMg : ∀ y, |g y| ≤ 67 / 5 := abs_slopedRampG_le
  obtain ⟨⟨hT1_lo, hT1_hi⟩, _, ⟨hP0_lo, hP0_hi⟩, ⟨hP1_lo, hP1_hi⟩, _⟩ := slopedRamp_T_P_bounds
  have hdec := setIntegral_Ioc_tail_le_left (σ := 5) (xL := 0) (xR := 10 / 3)
    (a := 9 / 250) (b := 0) (u₀ := 3 / 50) (M := 67 / 5) (g := g) (S := Set.Ioc (-10) (-3))
    (by norm_num) (by norm_num) hg measurableSet_Ioc (by norm_num) (by norm_num)
    (fun y hy ↦ by linarith [hy.2])
    (fun y hy ↦ by
      by_cases h19 : y < -(19 / 5)
      · dsimp only [g]; rw [slopedRampG_eq_d1_neg hy.1.le h19]; norm_num
      · by_cases h3 : y < -3
        · dsimp only [g]; rw [slopedRampG_eq_ramp1_neg (le_of_not_gt h19) h3]; linarith
        · dsimp only [g]; rw [slopedRampG_eq_zero (by linarith) (by linarith [hy.2])]; norm_num)
    (fun y _ ↦ hMg y) (by rw [hm0, hm1]; linarith)
  have hnormL : (9 / 250 : ℝ) * 0 + 0 = 0 := by norm_num
  have hnormR : (9 / 250 : ℝ) * (10 / 3) + 0 = 3 / 25 := by norm_num
  rw [hnormL, hnormR] at hdec
  have hsplit_L : ∀ u : ℝ,
      ∫ y in Set.Ioc (-10 : ℝ) (-3), (g y - 3 / 50) ^ 2 * gaussianPDFReal 0 1 (y - u) =
      (131 / 20 + 3 / 50 : ℝ) ^ 2 *
        (∫ y in Set.Ioc (-10 : ℝ) (-(19 / 5)), gaussianPDFReal 0 1 (y - u)) +
      ∫ y in Set.Ioc (-(19 / 5) : ℝ) (-3),
        ((317 / 40 : ℝ) * y + 4731 / 200 - 3 / 50) ^ 2 * gaussianPDFReal 0 1 (y - u) := by
    intro u
    have hu : Set.Ioc (-10 : ℝ) (-3) =
        Set.Ioc (-10) (-(19 / 5)) ∪ Set.Ioc (-(19 / 5)) (-3) :=
      (Set.Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)).symm
    have hdisj : Disjoint (Set.Ioc (-10 : ℝ) (-(19 / 5))) (Set.Ioc (-(19 / 5)) (-3)) :=
      Set.Ioc_disjoint_Ioc_of_le le_rfl
    have hint := integrable_sq_sub_mul_phi_of_bounded hg hMg (3 / 50) u
    rw [hu, setIntegral_union hdisj measurableSet_Ioc hint.integrableOn hint.integrableOn]
    congr 1
    · rw [← integral_const_mul]
      simp_rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
      dsimp only [g]; rw [slopedRampG_eq_d1_neg hy.1.le hy.2]; ring
    · simp_rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
      dsimp only [g]; rw [slopedRampG_eq_ramp1_neg hy.1.le hy.2]
  have hIL_le : ∫ y in Set.Ioc (-10 : ℝ) (-3),
      (g y - 3 / 50) ^ 2 * gaussianPDFReal 0 1 (y - 0) ≤
      431 / 50000 + (131 / 20 + 3 / 50) ^ 2 * (73 / 1000000) := by
    rw [hsplit_L 0]
    have hR := ramp_left_le_of_bounds (y₁ := -(19 / 5)) (y₂ := -3) (u := 0) (c := 317 / 40)
      (d := 4731 / 200) (u₀ := 3 / 50) (p_hi := 2217 / 500000) (e_lo := 907 / 10000)
      (Q0 := 552 / 125) (QL := 27267 / 1000) (q := 431 / 50000) (by norm_num) (by norm_num)
      (by rw [show (0 : ℝ) - (-3) = 3 by norm_num]; exact slopedRamp_phi_3_le)
      (by rw [show -((0 : ℝ) - (-3)) * ((-3) - (-(19 / 5))) = -(12 / 5 : ℝ) by norm_num]
          exact slopedRamp_exp_12_5_ge)
      (by unfold rampExpPolyQ; norm_num) (by norm_num)
      (by unfold rampExpPolyQ; norm_num) (by norm_num)
    have hF : ∫ y in Set.Ioc (-10 : ℝ) (-(19 / 5)), gaussianPDFReal 0 1 (y - 0) ≤
        73 / 1000000 := by
      have h1 := integral_Ioc_gaussianPDFReal_zero_one_sub_le_left (a := -10) (b := -(19 / 5))
        (by norm_num) 0
      rw [show (0 : ℝ) - -(19 / 5) = 19 / 5 by norm_num] at h1
      exact h1.trans slopedRamp_T_19_5_le
    linarith only [hR, hF]
  have hIR_le : ∫ y in Set.Ioc (-10 : ℝ) (-3),
      (g y - 3 / 50) ^ 2 * gaussianPDFReal 0 1 (y - 3 / 25) ≤
      563 / 100000 + (131 / 20 + 3 / 50) ^ 2 * (9 / 200000) := by
    rw [hsplit_L (3 / 25)]
    have hR := ramp_left_le_of_bounds (y₁ := -(19 / 5)) (y₂ := -3) (u := 3 / 25) (c := 317 / 40)
      (d := 4731 / 200) (u₀ := 3 / 50) (p_hi := 48 / 15625) (e_lo := 103 / 1250)
      (Q0 := 2381 / 625) (QL := 239959 / 10000) (q := 563 / 100000) (by norm_num) (by norm_num)
      (by rw [show (3 / 25 : ℝ) - (-3) = 78 / 25 by norm_num]
          exact gaussianPDFReal_le_of_taylor16 (q₁ := 36887 / 50000) (q₂ := 14811 / 50000)
            (q₃ := 15399 / 2000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by rw [show -((3 / 25 : ℝ) - (-3)) * ((-3) - (-(19 / 5))) = -(312 / 125 : ℝ) by
            norm_num]
          exact le_exp_neg_of_taylor8 (q₁ := 36599 / 50000) (q₂ := 28707 / 100000)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by unfold rampExpPolyQ; norm_num) (by norm_num)
      (by unfold rampExpPolyQ; norm_num) (by norm_num)
    have hF : ∫ y in Set.Ioc (-10 : ℝ) (-(19 / 5)), gaussianPDFReal 0 1 (y - 3 / 25) ≤
        9 / 200000 := by
      have h1 := integral_Ioc_gaussianPDFReal_zero_one_sub_le_left (a := -10) (b := -(19 / 5))
        (by norm_num) (3 / 25)
      rw [show (3 / 25 : ℝ) - -(19 / 5) = 98 / 25 by norm_num] at h1
      exact h1.trans (stdNormalTail_le_of_c3_taylor16 (q₁ := 30943 / 50000)
        (q₂ := 3667 / 25000) (q₃ := 4629 / 10000000) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
    linarith only [hR, hF]
  have hIP_le : ∫ y in Set.Ioc (-10 : ℝ) (-3), gaussianPDFReal 0 1 (y - 3 / 50) ≤
      599 / 200000 := by
    have h1 := integral_Ioc_gaussianPDFReal_zero_one_sub_le_left (a := -10) (b := -3)
      (by norm_num) (3 / 50)
    exact h1.trans ((stdNormalTail_antitone (by norm_num : (11 / 4 : ℝ) ≤ 3 / 50 - (-3))).trans
      slopedRamp_T_11_4_le)
  exact decoupled_comb_le hdec hw0L hw0R heu0L hIL_le hIR_le hIP_le
    (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦
      mul_nonneg (sq_nonneg _) (gaussianPDFReal_nonneg ..))
    (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦
      mul_nonneg (sq_nonneg _) (gaussianPDFReal_nonneg ..))
    (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ gaussianPDFReal_nonneg ..)
    (by norm_num) (by norm_num) (by norm_num)

/-- Certified Stage 2 bound on Branch 0 `(0, 10 / 3]` for `(slopedRampBenchmarkF,
slopedRampBenchmarkG)`. -/
private lemma slopedRamp_branch0_stage2_le :
    ∫ x in Set.Ioc (0 : ℝ) (10 / 3),
        gaussianCondRisk slopedRampBenchmarkG (slopedRampBenchmarkF x) ∂(stateMeasure 5) ≤
      (∫ x in Set.Ioc (0 : ℝ) (10 / 3), ((9 / 250 : ℝ) * x + 0) ^ 2 ∂(stateMeasure 5)) +
        59 / 10000 := by
  set g := slopedRampBenchmarkG
  have hg : Measurable g := measurable_oddTwoRampPolicy ..
  have hMg : ∀ y, |g y| ≤ 67 / 5 := abs_slopedRampG_le
  -- On (0, 10/3], slopedRampBenchmarkF x = (9/250) * x + 0
  have hf_eq : ∫ x in Set.Ioc (0 : ℝ) (10 / 3),
      gaussianCondRisk g (slopedRampBenchmarkF x) ∂(stateMeasure 5) =
      ∫ x in Set.Ioc (0 : ℝ) (10 / 3),
        gaussianCondRisk g ((9 / 250 : ℝ) * x + 0) ∂(stateMeasure 5) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    have h1 : ¬ (10 : ℝ) < x := by linarith [hx.2]
    have h2 : ¬ (10 / 3 : ℝ) < x := by linarith [hx.2]
    have h3 : -(10 / 3 : ℝ) ≤ x := by linarith [hx.1]
    simp [slopedRampBenchmarkF, oddFivePieceSlopedPolicy, h1, h2, h3]
  rw [hf_eq]
  -- Split gaussianCondRisk g u into 5 regions: (-∞,-10], (-10,-3], (-3,3], (3,10], (10,∞)
  have hsplit_u : ∀ u : ℝ, gaussianCondRisk g u =
      (∫ y in Set.Iic (-10 : ℝ), (g y - u) ^ 2 * gaussianPDFReal 0 1 (y - u)) +
      (∫ y in Set.Ioc (-10 : ℝ) (-3), (g y - u) ^ 2 * gaussianPDFReal 0 1 (y - u)) +
      (∫ y in Set.Ioc (-3 : ℝ) 3, (g y - u) ^ 2 * gaussianPDFReal 0 1 (y - u)) +
      (∫ y in Set.Ioc (3 : ℝ) 10, (g y - u) ^ 2 * gaussianPDFReal 0 1 (y - u)) +
      (∫ y in Set.Ioi (10 : ℝ), (g y - u) ^ 2 * gaussianPDFReal 0 1 (y - u)) := by
    intro u
    have hint := integrable_sq_sub_mul_phi_of_bounded hg hMg u u
    rw [gaussianCondRisk_eq_integral_shift,
      ← integral_add_compl (s := Set.Iic (-10 : ℝ)) measurableSet_Iic hint, Set.compl_Iic]
    have hu1 : Set.Ioi (-10 : ℝ) = Set.Ioc (-10) (-3) ∪ Set.Ioi (-3) :=
      (Set.Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
    have hu2 : Set.Ioi (-3 : ℝ) = Set.Ioc (-3) 3 ∪ Set.Ioi 3 :=
      (Set.Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
    have hu3 : Set.Ioi (3 : ℝ) = Set.Ioc 3 10 ∪ Set.Ioi 10 :=
      (Set.Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
    rw [hu1, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      hint.integrableOn hint.integrableOn]
    rw [hu2, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      hint.integrableOn hint.integrableOn]
    rw [hu3, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      hint.integrableOn hint.integrableOn]
    ring
  simp_rw [hsplit_u]
  have hi1 := integrableOn_branch_setIntegral (σ := 5) (xL := 0) (xR := 10 / 3)
    (a := 9 / 250) (b := 0) hg hMg (S := Set.Iic (-10)) measurableSet_Iic
  have hi2 := integrableOn_branch_setIntegral (σ := 5) (xL := 0) (xR := 10 / 3)
    (a := 9 / 250) (b := 0) hg hMg (S := Set.Ioc (-10) (-3)) measurableSet_Ioc
  have hi3 := integrableOn_branch_setIntegral (σ := 5) (xL := 0) (xR := 10 / 3)
    (a := 9 / 250) (b := 0) hg hMg (S := Set.Ioc (-3) 3) measurableSet_Ioc
  have hi4 := integrableOn_branch_setIntegral (σ := 5) (xL := 0) (xR := 10 / 3)
    (a := 9 / 250) (b := 0) hg hMg (S := Set.Ioc 3 10) measurableSet_Ioc
  have hi5 := integrableOn_branch_setIntegral (σ := 5) (xL := 0) (xR := 10 / 3)
    (a := 9 / 250) (b := 0) hg hMg (S := Set.Ioi 10) measurableSet_Ioi
  rw [setIntegral_add_five hi1 hi2 hi3 hi4 hi5]
  -- Evaluate moments on (0, 10/3]
  obtain ⟨⟨hT1_lo, hT1_hi⟩, _, ⟨hP0_lo, hP0_hi⟩, ⟨hP1_lo, hP1_hi⟩, _⟩ := slopedRamp_T_P_bounds
  have hm0 : ∫ _ in Set.Ioc (0 : ℝ) (10 / 3), (1 : ℝ) ∂(stateMeasure 5) =
      1 / 2 - stdNormalTail (2 / 3) := by
    rw [stateMeasure, integral_Ioc_one_gaussianReal_zero (by norm_num) (by norm_num)]
    have h0 : (0 : ℝ) / 5 = 0 := by norm_num
    have h1 : (10 / 3 : ℝ) / 5 = 2 / 3 := by norm_num
    rw [h0, h1, stdNormalTail_zero]
  have hm1 : ∫ x in Set.Ioc (0 : ℝ) (10 / 3), x ∂(stateMeasure 5) =
      5 * (gaussianPDFReal 0 1 0 - gaussianPDFReal 0 1 (2 / 3)) := by
    rw [stateMeasure, integral_Ioc_id_gaussianReal_zero (by norm_num) (by norm_num)]
    have h0 : (0 : ℝ) / 5 = 0 := by norm_num
    have h1 : (10 / 3 : ℝ) / 5 = 2 / 3 := by norm_num
    rw [h0, h1]
  -- 1. Matched term (-3, 3]
  have hMatch : ∫ x in Set.Ioc (0 : ℝ) (10 / 3),
      (∫ y in Set.Ioc (-3 : ℝ) 3,
        (g y - ((9 / 250 : ℝ) * x + 0)) ^ 2 * gaussianPDFReal 0 1 (y - ((9 / 250 : ℝ) * x + 0)))
        ∂(stateMeasure 5) ≤
      ∫ x in Set.Ioc (0 : ℝ) (10 / 3), ((9 / 250 : ℝ) * x + 0) ^ 2 ∂(stateMeasure 5) := by
    have hsq_int : IntegrableOn (fun x : ℝ ↦ ((9 / 250 : ℝ) * x + 0) ^ 2)
        (Set.Ioc 0 (10 / 3)) (stateMeasure 5) := by
      have hmem : MemLp (fun x : ℝ ↦ (9 / 250 : ℝ) * x + 0) 2 (stateMeasure 5) :=
        ((memLp_id_stateMeasure 5 2).const_mul (9 / 250)).add (memLp_const 0)
      exact hmem.integrable_sq.integrableOn
    refine setIntegral_mono_on hi3 hsq_int measurableSet_Ioc fun x _ ↦ ?_
    simpa using setIntegral_matched_le measurableSet_Ioc ((9 / 250 : ℝ) * x + 0) 0 fun y hy ↦
      slopedRampG_eq_zero hy.1.le hy.2
  -- 2. Far tails (-∞, -10] and (10, ∞)
  have hFarL : ∫ x in Set.Ioc (0 : ℝ) (10 / 3),
      (∫ y in Set.Iic (-10 : ℝ),
        (g y - ((9 / 250 : ℝ) * x + 0)) ^ 2 * gaussianPDFReal 0 1 (y - ((9 / 250 : ℝ) * x + 0)))
        ∂(stateMeasure 5) ≤ (1 / 4 : ℝ) * ((67 / 5 + 3 / 25) ^ 2 * (1 / 10 ^ 10)) := by
    have h := setIntegral_Ioc_far_left_le (σ := 5) (xL := 0) (xR := 10 / 3)
      (a := 9 / 250) (b := 0) (y₀ := -10) (d₂ := 67 / 5) (by norm_num) (by norm_num) hg hMg
    rw [hm0] at h
    have hnorm : (9 / 250 : ℝ) * (10 / 3) + 0 = 3 / 25 := by norm_num
    have hgap : (9 / 250 : ℝ) * 0 + 0 - (-10) = 10 := by norm_num
    rw [hnorm, hgap] at h
    have hT := stdNormalTail_le_of_ge_nine (z := 10) (by norm_num)
    have h1 := mul_le_mul (show (1 / 2 : ℝ) - stdNormalTail (2 / 3) ≤ 1 / 4 by linarith)
      (mul_le_mul_of_nonneg_left hT (a := (67 / 5 + 3 / 25 : ℝ) ^ 2) (by positivity))
      (mul_nonneg (by positivity) (stdNormalTail_nonneg _)) (by norm_num)
    exact h.trans h1
  have hFarR : ∫ x in Set.Ioc (0 : ℝ) (10 / 3),
      (∫ y in Set.Ioi (10 : ℝ),
        (g y - ((9 / 250 : ℝ) * x + 0)) ^ 2 * gaussianPDFReal 0 1 (y - ((9 / 250 : ℝ) * x + 0)))
        ∂(stateMeasure 5) ≤ (1 / 4 : ℝ) * ((67 / 5 + 3 / 25) ^ 2 * (1 / 10 ^ 10)) := by
    have h := setIntegral_Ioc_far_right_le (σ := 5) (xL := 0) (xR := 10 / 3)
      (a := 9 / 250) (b := 0) (y₀ := 10) (d₂ := 67 / 5) (by norm_num) (by norm_num) hg hMg
    rw [hm0] at h
    have hnorm : (9 / 250 : ℝ) * (10 / 3) + 0 = 3 / 25 := by norm_num
    rw [hnorm] at h
    have hT := stdNormalTail_le_of_ge_nine (z := 10 - 3 / 25) (by norm_num)
    have h1 := mul_le_mul (show (1 / 2 : ℝ) - stdNormalTail (2 / 3) ≤ 1 / 4 by linarith)
      (mul_le_mul_of_nonneg_left hT (a := (67 / 5 + 3 / 25 : ℝ) ^ 2) (by positivity))
      (mul_nonneg (by positivity) (stdNormalTail_nonneg _)) (by norm_num)
    exact h.trans h1
  -- 3. Weights & variance bounds for Branch 0
  have hw0L : ((10 / 3 : ℝ) * (∫ _ in Set.Ioc (0 : ℝ) (10 / 3), (1 : ℝ) ∂(stateMeasure 5)) -
      ∫ x in Set.Ioc (0 : ℝ) (10 / 3), x ∂(stateMeasure 5)) / (10 / 3 - 0) ≤ 3207 / 25000 := by
    rw [hm0, hm1, show (10 / 3 : ℝ) - 0 = 10 / 3 by norm_num]
    linarith only [hT1_lo, hT1_hi, hP0_lo, hP0_hi, hP1_lo, hP1_hi]
  have hw0R : ((∫ x in Set.Ioc (0 : ℝ) (10 / 3), x ∂(stateMeasure 5)) -
      0 * (∫ _ in Set.Ioc (0 : ℝ) (10 / 3), (1 : ℝ) ∂(stateMeasure 5))) / (10 / 3 - 0) ≤
      477 / 4000 := by
    rw [hm0, hm1, show (10 / 3 : ℝ) - 0 = 10 / 3 by norm_num]
    linarith only [hT1_lo, hT1_hi, hP0_lo, hP0_hi, hP1_lo, hP1_hi]
  have heu0R : ∫ x in Set.Ioc (0 : ℝ) (10 / 3),
      ((9 / 250 : ℝ) * x + 0 - 1 / 20) ^ 2 ∂(stateMeasure 5) ≤ 31 / 100000 := by
    have hrew : (fun x : ℝ ↦ ((9 / 250 : ℝ) * x + 0 - 1 / 20) ^ 2) =
        fun x ↦ ((9 / 250 : ℝ) * x + (-(1 / 20))) ^ 2 := by ext x; ring
    rw [hrew, stateMeasure, integral_Ioc_affine_sq_gaussianReal_zero (by norm_num) (by norm_num)]
    have h0 : (0 : ℝ) / 5 = 0 := by norm_num
    have h1 : (10 / 3 : ℝ) / 5 = 2 / 3 := by norm_num
    rw [h0, h1, stdNormalTail_zero]
    linarith
  have heu0L : ∫ x in Set.Ioc (0 : ℝ) (10 / 3),
      ((9 / 250 : ℝ) * x + 0 - 3 / 50) ^ 2 ∂(stateMeasure 5) ≤ 3 / 10000 := by
    have hrew : (fun x : ℝ ↦ ((9 / 250 : ℝ) * x + 0 - 3 / 50) ^ 2) =
        fun x ↦ ((9 / 250 : ℝ) * x + (-(3 / 50))) ^ 2 := by ext x; ring
    rw [hrew, stateMeasure, integral_Ioc_affine_sq_gaussianReal_zero (by norm_num) (by norm_num)]
    have h0 : (0 : ℝ) / 5 = 0 := by norm_num
    have h1 : (10 / 3 : ℝ) / 5 = 2 / 3 := by norm_num
    rw [h0, h1, stdNormalTail_zero]
    linarith
  have hAdjR := slopedRamp_branch0_adjR_le hm0 hm1 hw0L hw0R heu0R
  have hAdjL := slopedRamp_branch0_adjL_le hm0 hm1 hw0L hw0R heu0L
  linarith only [hMatch, hFarL, hFarR, hAdjR, hAdjL]

/-- Certified Stage 2 bound on Branch 1 `(10 / 3, 10]` for `(slopedRampBenchmarkF,
slopedRampBenchmarkG)`. -/
private lemma slopedRamp_branch1_stage2_le :
    ∫ x in Set.Ioc (10 / 3 : ℝ) 10,
        gaussianCondRisk slopedRampBenchmarkG (slopedRampBenchmarkF x) ∂(stateMeasure 5) ≤
      (∫ x in Set.Ioc (10 / 3 : ℝ) 10,
        ((9 / 250 : ℝ) * x + (317 / 50 - 131 / 20)) ^ 2 ∂(stateMeasure 5)) +
        733 / 100000 := by
  set g := slopedRampBenchmarkG
  have hg : Measurable g := measurable_oddTwoRampPolicy ..
  have hMg : ∀ y, |g y| ≤ 67 / 5 := abs_slopedRampG_le
  have hf_eq : ∫ x in Set.Ioc (10 / 3 : ℝ) 10,
      gaussianCondRisk g (slopedRampBenchmarkF x) ∂(stateMeasure 5) =
      ∫ x in Set.Ioc (10 / 3 : ℝ) 10,
        gaussianCondRisk g ((9 / 250 : ℝ) * x + 317 / 50) ∂(stateMeasure 5) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    have h1 : ¬ (10 : ℝ) < x := by linarith [hx.2]
    have h2 : (10 / 3 : ℝ) < x := hx.1
    simp [slopedRampBenchmarkF, oddFivePieceSlopedPolicy, h1, h2]
  rw [hf_eq]
  -- Split gaussianCondRisk g u into 4 regions: (-∞,-3], (-3,19/5], (19/5,10], (10,∞)
  have hsplit_u : ∀ u : ℝ, gaussianCondRisk g u =
      (∫ y in Set.Iic (-3 : ℝ), (g y - u) ^ 2 * gaussianPDFReal 0 1 (y - u)) +
      (∫ y in Set.Ioc (-3 : ℝ) (19 / 5), (g y - u) ^ 2 * gaussianPDFReal 0 1 (y - u)) +
      (∫ y in Set.Ioc (19 / 5 : ℝ) 10, (g y - u) ^ 2 * gaussianPDFReal 0 1 (y - u)) +
      (∫ y in Set.Ioi (10 : ℝ), (g y - u) ^ 2 * gaussianPDFReal 0 1 (y - u)) := by
    intro u
    have hint := integrable_sq_sub_mul_phi_of_bounded hg hMg u u
    rw [gaussianCondRisk_eq_integral_shift,
      ← integral_add_compl (s := Set.Iic (-3 : ℝ)) measurableSet_Iic hint, Set.compl_Iic]
    have hu1 : Set.Ioi (-3 : ℝ) = Set.Ioc (-3) (19 / 5) ∪ Set.Ioi (19 / 5) :=
      (Set.Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
    have hu2 : Set.Ioi (19 / 5 : ℝ) = Set.Ioc (19 / 5) 10 ∪ Set.Ioi 10 :=
      (Set.Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
    rw [hu1, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      hint.integrableOn hint.integrableOn]
    rw [hu2, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      hint.integrableOn hint.integrableOn]
    ring
  simp_rw [hsplit_u]
  have hi1 := integrableOn_branch_setIntegral (σ := 5) (xL := 10 / 3) (xR := 10)
    (a := 9 / 250) (b := 317 / 50) hg hMg (S := Set.Iic (-3)) measurableSet_Iic
  have hi2 := integrableOn_branch_setIntegral (σ := 5) (xL := 10 / 3) (xR := 10)
    (a := 9 / 250) (b := 317 / 50) hg hMg (S := Set.Ioc (-3) (19 / 5)) measurableSet_Ioc
  have hi3 := integrableOn_branch_setIntegral (σ := 5) (xL := 10 / 3) (xR := 10)
    (a := 9 / 250) (b := 317 / 50) hg hMg (S := Set.Ioc (19 / 5) 10) measurableSet_Ioc
  have hi4 := integrableOn_branch_setIntegral (σ := 5) (xL := 10 / 3) (xR := 10)
    (a := 9 / 250) (b := 317 / 50) hg hMg (S := Set.Ioi 10) measurableSet_Ioi
  rw [setIntegral_add_four hi1 hi2 hi3 hi4]
  obtain ⟨⟨hT1_lo, hT1_hi⟩, ⟨hT2_lo, hT2_hi⟩, _, ⟨hP1_lo, hP1_hi⟩, ⟨hP2_lo, hP2_hi⟩⟩ :=
    slopedRamp_T_P_bounds
  have hm0 : ∫ _ in Set.Ioc (10 / 3 : ℝ) 10, (1 : ℝ) ∂(stateMeasure 5) =
      stdNormalTail (2 / 3) - stdNormalTail 2 := by
    rw [stateMeasure, integral_Ioc_one_gaussianReal_zero (by norm_num) (by norm_num)]
    have h1 : (10 / 3 : ℝ) / 5 = 2 / 3 := by norm_num
    have h2 : (10 : ℝ) / 5 = 2 := by norm_num
    rw [h1, h2]
  have hm1 : ∫ x in Set.Ioc (10 / 3 : ℝ) 10, x ∂(stateMeasure 5) =
      5 * (gaussianPDFReal 0 1 (2 / 3) - gaussianPDFReal 0 1 2) := by
    rw [stateMeasure, integral_Ioc_id_gaussianReal_zero (by norm_num) (by norm_num)]
    have h1 : (10 / 3 : ℝ) / 5 = 2 / 3 := by norm_num
    have h2 : (10 : ℝ) / 5 = 2 := by norm_num
    rw [h1, h2]
  -- 1. Matched term (19/5, 10]
  have hMatch : ∫ x in Set.Ioc (10 / 3 : ℝ) 10,
      (∫ y in Set.Ioc (19 / 5 : ℝ) 10, (g y - ((9 / 250 : ℝ) * x + 317 / 50)) ^ 2 *
        gaussianPDFReal 0 1 (y - ((9 / 250 : ℝ) * x + 317 / 50))) ∂(stateMeasure 5) ≤
      ∫ x in Set.Ioc (10 / 3 : ℝ) 10,
        ((9 / 250 : ℝ) * x + (317 / 50 - 131 / 20)) ^ 2 ∂(stateMeasure 5) := by
    have hsq_int : IntegrableOn
        (fun x : ℝ ↦ ((9 / 250 : ℝ) * x + (317 / 50 - 131 / 20)) ^ 2)
        (Set.Ioc (10 / 3) 10) (stateMeasure 5) := by
      have hmem : MemLp (fun x : ℝ ↦ (9 / 250 : ℝ) * x + (317 / 50 - 131 / 20)) 2
          (stateMeasure 5) :=
        ((memLp_id_stateMeasure 5 2).const_mul (9 / 250)).add (memLp_const _)
      exact hmem.integrable_sq.integrableOn
    refine setIntegral_mono_on hi3 hsq_int measurableSet_Ioc fun x _ ↦ ?_
    have h := setIntegral_matched_le measurableSet_Ioc ((9 / 250 : ℝ) * x + 317 / 50) (131 / 20)
      fun y hy ↦ slopedRampG_eq_d1_pos hy.1 hy.2
    linarith [show ((9 / 250 : ℝ) * x + 317 / 50 - 131 / 20) ^ 2 =
      ((9 / 250 : ℝ) * x + (317 / 50 - 131 / 20)) ^ 2 by ring]
  -- 2. Far left tail (-∞, -3]
  have hFarL : ∫ x in Set.Ioc (10 / 3 : ℝ) 10,
      (∫ y in Set.Iic (-3 : ℝ), (g y - ((9 / 250 : ℝ) * x + 317 / 50)) ^ 2 *
        gaussianPDFReal 0 1 (y - ((9 / 250 : ℝ) * x + 317 / 50))) ∂(stateMeasure 5) ≤
      (1 / 4 : ℝ) * ((67 / 5 + 67 / 10) ^ 2 * (1 / 10 ^ 10)) := by
    have h := setIntegral_Ioc_far_left_le (σ := 5) (xL := 10 / 3) (xR := 10)
      (a := 9 / 250) (b := 317 / 50) (y₀ := -3) (d₂ := 67 / 5) (by norm_num) (by norm_num) hg hMg
    rw [hm0] at h
    have hnormL : (9 / 250 : ℝ) * (10 / 3) + 317 / 50 - (-3) = 473 / 50 := by norm_num
    have hnormR : (9 / 250 : ℝ) * 10 + 317 / 50 = 67 / 10 := by norm_num
    rw [hnormL, hnormR] at h
    have hT := stdNormalTail_le_of_ge_nine (z := 473 / 50) (by norm_num)
    have h1 := mul_le_mul (show stdNormalTail (2 / 3) - stdNormalTail 2 ≤ 1 / 4 by linarith)
      (mul_le_mul_of_nonneg_left hT (a := (67 / 5 + 67 / 10 : ℝ) ^ 2) (by positivity))
      (mul_nonneg (by positivity) (stdNormalTail_nonneg _)) (by norm_num)
    exact h.trans h1
  -- 3. Weights & variance bounds for Branch 1
  have hw1L : ((10 : ℝ) * (∫ _ in Set.Ioc (10 / 3 : ℝ) 10, (1 : ℝ) ∂(stateMeasure 5)) -
      ∫ x in Set.Ioc (10 / 3 : ℝ) 10, x ∂(stateMeasure 5)) / (10 - 10 / 3) ≤ 14553 / 100000 := by
    rw [hm0, hm1, show (10 : ℝ) - 10 / 3 = 20 / 3 by norm_num]
    linarith only [hT1_lo, hT1_hi, hT2_lo, hT2_hi, hP1_lo, hP1_hi, hP2_lo, hP2_hi]
  have hw1R : ((∫ x in Set.Ioc (10 / 3 : ℝ) 10, x ∂(stateMeasure 5)) -
      (10 / 3 : ℝ) * (∫ _ in Set.Ioc (10 / 3 : ℝ) 10, (1 : ℝ) ∂(stateMeasure 5))) /
      (10 - 10 / 3) ≤ 8423 / 100000 := by
    rw [hm0, hm1, show (10 : ℝ) - 10 / 3 = 20 / 3 by norm_num]
    linarith only [hT1_lo, hT1_hi, hT2_lo, hT2_hi, hP1_lo, hP1_hi, hP2_lo, hP2_hi]
  have heu1R : ∫ x in Set.Ioc (10 / 3 : ℝ) 10,
      ((9 / 250 : ℝ) * x + 317 / 50 - 327 / 50) ^ 2 ∂(stateMeasure 5) ≤ 93 / 100000 := by
    have hrew : (fun x : ℝ ↦ ((9 / 250 : ℝ) * x + 317 / 50 - 327 / 50) ^ 2) =
        fun x ↦ ((9 / 250 : ℝ) * x + (-(1 / 5))) ^ 2 := by ext x; ring
    rw [hrew, stateMeasure, integral_Ioc_affine_sq_gaussianReal_zero (by norm_num) (by norm_num)]
    have h1 : (10 / 3 : ℝ) / 5 = 2 / 3 := by norm_num
    have h2 : (10 : ℝ) / 5 = 2 := by norm_num
    rw [h1, h2]
    linarith
  have heu1L : ∫ x in Set.Ioc (10 / 3 : ℝ) 10,
      ((9 / 250 : ℝ) * x + 317 / 50 - 131 / 20) ^ 2 ∂(stateMeasure 5) ≤ 91 / 100000 := by
    have hrew : (fun x : ℝ ↦ ((9 / 250 : ℝ) * x + 317 / 50 - 131 / 20) ^ 2) =
        fun x ↦ ((9 / 250 : ℝ) * x + (-(21 / 100))) ^ 2 := by ext x; ring
    rw [hrew, stateMeasure, integral_Ioc_affine_sq_gaussianReal_zero (by norm_num) (by norm_num)]
    have h1 : (10 / 3 : ℝ) / 5 = 2 / 3 := by norm_num
    have h2 : (10 : ℝ) / 5 = 2 := by norm_num
    rw [h1, h2]
    linarith
  -- 4. Left adjacent region (-3, 19/5] via decoupling at anchor u1L = 131 / 20
  have hAdjL : ∫ x in Set.Ioc (10 / 3 : ℝ) 10,
      (∫ y in Set.Ioc (-3 : ℝ) (19 / 5), (g y - ((9 / 250 : ℝ) * x + 317 / 50)) ^ 2 *
        gaussianPDFReal 0 1 (y - ((9 / 250 : ℝ) * x + 317 / 50))) ∂(stateMeasure 5) ≤
      (14553 / 100000 : ℝ) * ((131 / 20) ^ 2 * (271 / 1000000) + 1263 / 50000) +
      (8423 / 100000 : ℝ) * ((131 / 20) ^ 2 * (109 / 1000000) + 1149 / 100000) +
      (91 / 100000 : ℝ) * (599 / 200000) := by
    have hdec := setIntegral_Ioc_tail_le_left (σ := 5) (xL := 10 / 3) (xR := 10)
      (a := 9 / 250) (b := 317 / 50) (u₀ := 131 / 20) (M := 67 / 5) (g := g)
      (S := Set.Ioc (-3) (19 / 5)) (by norm_num) (by norm_num) hg measurableSet_Ioc
      (by norm_num) (by norm_num) (fun y hy ↦ by linarith [hy.2])
      (fun y hy ↦ by
        by_cases h3 : y ≤ 3
        · dsimp only [g]; rw [slopedRampG_eq_zero hy.1.le h3]; norm_num
        · dsimp only [g]; rw [slopedRampG_eq_ramp1_pos (lt_of_not_ge h3) hy.2]; linarith [hy.2])
      (fun y _ ↦ hMg y) (by rw [hm0, hm1]; linarith)
    have hnormL : (9 / 250 : ℝ) * (10 / 3) + 317 / 50 = 323 / 50 := by norm_num
    have hnormR : (9 / 250 : ℝ) * 10 + 317 / 50 = 67 / 10 := by norm_num
    rw [hnormL, hnormR] at hdec
    have hsplit_L : ∀ u : ℝ,
        ∫ y in Set.Ioc (-3 : ℝ) (19 / 5), (g y - 131 / 20) ^ 2 * gaussianPDFReal 0 1 (y - u) =
        (131 / 20 : ℝ) ^ 2 * (∫ y in Set.Ioc (-3 : ℝ) 3, gaussianPDFReal 0 1 (y - u)) +
        ∫ y in Set.Ioc (3 : ℝ) (19 / 5),
          ((317 / 40 : ℝ) * y + (-(4731 / 200)) - 131 / 20) ^ 2 * gaussianPDFReal 0 1 (y - u) := by
      intro u
      have hu : Set.Ioc (-3 : ℝ) (19 / 5) = Set.Ioc (-3) 3 ∪ Set.Ioc 3 (19 / 5) :=
        (Set.Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)).symm
      have hdisj : Disjoint (Set.Ioc (-3 : ℝ) 3) (Set.Ioc 3 (19 / 5)) :=
        Set.Ioc_disjoint_Ioc_of_le le_rfl
      have hint := integrable_sq_sub_mul_phi_of_bounded hg hMg (131 / 20) u
      rw [hu, setIntegral_union hdisj measurableSet_Ioc hint.integrableOn hint.integrableOn]
      congr 1
      · rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
        dsimp only [g]; rw [slopedRampG_eq_zero hy.1.le hy.2]; ring
      · refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
        dsimp only [g]; rw [slopedRampG_eq_ramp1_pos hy.1 hy.2]; ring
    have hIL_le : ∫ y in Set.Ioc (-3 : ℝ) (19 / 5),
        (g y - 131 / 20) ^ 2 * gaussianPDFReal 0 1 (y - 323 / 50) ≤
        (131 / 20) ^ 2 * (271 / 1000000) + 1263 / 50000 := by
      rw [hsplit_L (323 / 50)]
      have hF : ∫ y in Set.Ioc (-3 : ℝ) 3, gaussianPDFReal 0 1 (y - 323 / 50) ≤
          271 / 1000000 := by
        have h1 := integral_Ioc_gaussianPDFReal_zero_one_sub_le_left (a := -3) (b := 3)
          (by norm_num) (323 / 50)
        rw [show (323 / 50 : ℝ) - 3 = 173 / 50 by norm_num] at h1
        exact h1.trans (stdNormalTail_le_of_c3_taylor16 (q₁ := 17199 / 25000)
          (q₂ := 22401 / 100000) (q₃ := 25181 / 10000000) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num))
      have hR := ramp_left_le_of_bounds (y₁ := 3) (y₂ := 19 / 5) (u := 323 / 50) (c := 317 / 40)
        (d := -(4731 / 200)) (u₀ := 131 / 20) (p_hi := 2901 / 250000) (e_lo := 2381 / 20000)
        (Q0 := 7193 / 1000) (QL := 21069 / 500) (q := 1263 / 50000) (by norm_num) (by norm_num)
        (by rw [show (323 / 50 : ℝ) - 19 / 5 = 133 / 50 by norm_num]
            exact gaussianPDFReal_le_of_taylor16 (q₁ := 20041 / 25000) (q₂ := 41297 / 100000)
              (q₃ := 145427 / 5000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (by rw [show -((323 / 50 : ℝ) - 19 / 5) * (19 / 5 - 3) = -(266 / 125 : ℝ) by norm_num]
            exact le_exp_neg_of_taylor8 (q₁ := 76643 / 100000) (q₂ := 6901 / 20000)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (by unfold rampExpPolyQ; norm_num) (by norm_num)
        (by unfold rampExpPolyQ; norm_num) (by norm_num)
      linarith only [hR, hF]
    have hIR_le : ∫ y in Set.Ioc (-3 : ℝ) (19 / 5),
        (g y - 131 / 20) ^ 2 * gaussianPDFReal 0 1 (y - 67 / 10) ≤
        (131 / 20) ^ 2 * (109 / 1000000) + 1149 / 100000 := by
      rw [hsplit_L (67 / 10)]
      have hF : ∫ y in Set.Ioc (-3 : ℝ) 3, gaussianPDFReal 0 1 (y - 67 / 10) ≤
          109 / 1000000 := by
        have h1 := integral_Ioc_gaussianPDFReal_zero_one_sub_le_left (a := -3) (b := 3)
          (by norm_num) (67 / 10)
        rw [show (67 / 10 : ℝ) - 3 = 37 / 10 by norm_num] at h1
        exact h1.trans (stdNormalTail_le_of_c3_taylor16 (q₁ := 13041 / 20000)
          (q₂ := 18077 / 100000) (q₃ := 10679 / 10000000) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num))
      have hR := ramp_left_le_of_bounds (y₁ := 3) (y₂ := 19 / 5) (u := 67 / 10) (c := 317 / 40)
        (d := -(4731 / 200)) (u₀ := 131 / 20) (p_hi := 1191 / 200000) (e_lo := 4913 / 50000)
        (Q0 := 12251 / 2500) (QL := 302373 / 10000) (q := 1149 / 100000) (by norm_num) (by norm_num)
        (by rw [show (67 / 10 : ℝ) - 19 / 5 = 29 / 10 by norm_num]
            exact gaussianPDFReal_le_of_taylor16 (q₁ := 7689 / 10000) (q₂ := 34953 / 100000)
              (q₃ := 149259 / 10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (by rw [show -((67 / 10 : ℝ) - 19 / 5) * (19 / 5 - 3) = -(58 / 25 : ℝ) by norm_num]
            exact le_exp_neg_of_taylor8 (q₁ := 37413 / 50000) (q₂ := 7837 / 25000)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (by unfold rampExpPolyQ; norm_num) (by norm_num)
        (by unfold rampExpPolyQ; norm_num) (by norm_num)
      linarith only [hR, hF]
    have hIP_le : ∫ y in Set.Ioc (-3 : ℝ) (19 / 5), gaussianPDFReal 0 1 (y - 131 / 20) ≤
        599 / 200000 := by
      have h1 := integral_Ioc_gaussianPDFReal_zero_one_sub_le_left (a := -3) (b := 19 / 5)
        (by norm_num) (131 / 20)
      exact h1.trans
        ((stdNormalTail_antitone (by norm_num : (11 / 4 : ℝ) ≤ 131 / 20 - 19 / 5)).trans
          slopedRamp_T_11_4_le)
    exact decoupled_comb_le hdec hw1L hw1R heu1L hIL_le hIR_le hIP_le
      (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦
        mul_nonneg (sq_nonneg _) (gaussianPDFReal_nonneg ..))
      (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦
        mul_nonneg (sq_nonneg _) (gaussianPDFReal_nonneg ..))
      (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ gaussianPDFReal_nonneg ..)
      (by norm_num) (by norm_num) (by norm_num)
  -- 5. Right adjacent region (10, ∞) via decoupling at anchor u1R = 327 / 50
  have hAdjR : ∫ x in Set.Ioc (10 / 3 : ℝ) 10,
      (∫ y in Set.Ioi (10 : ℝ), (g y - ((9 / 250 : ℝ) * x + 317 / 50)) ^ 2 *
        gaussianPDFReal 0 1 (y - ((9 / 250 : ℝ) * x + 317 / 50))) ∂(stateMeasure 5) ≤
      (14553 / 100000 : ℝ) * (1 / 800 + (67 / 5 - 327 / 50) ^ 2 * (1 / 125000)) +
      (8423 / 100000 : ℝ) * (159 / 50000 + (67 / 5 - 327 / 50) ^ 2 * (21 / 1000000)) +
      (93 / 100000 : ℝ) * (599 / 200000) := by
    have hdec := setIntegral_Ioc_tail_le_right (σ := 5) (xL := 10 / 3) (xR := 10)
      (a := 9 / 250) (b := 317 / 50) (u₀ := 327 / 50) (M := 67 / 5) (g := g)
      (S := Set.Ioi 10) (by norm_num) (by norm_num) hg measurableSet_Ioi
      (by norm_num) (by norm_num) (fun y hy ↦ by have : (10 : ℝ) < y := hy; linarith)
      (fun y hy ↦ by
        have hy' : (10 : ℝ) < y := hy
        by_cases h54 : y ≤ 54 / 5
        · dsimp only [g]; rw [slopedRampG_eq_ramp2_pos hy' h54]; linarith
        · dsimp only [g]; rw [slopedRampG_eq_d2_pos (lt_of_not_ge h54)]; norm_num)
      (fun y _ ↦ hMg y) (by rw [hm0, hm1]; linarith)
    have hnormL : (9 / 250 : ℝ) * (10 / 3) + 317 / 50 = 323 / 50 := by norm_num
    have hnormR : (9 / 250 : ℝ) * 10 + 317 / 50 = 67 / 10 := by norm_num
    rw [hnormL, hnormR] at hdec
    have hsplit_R : ∀ u : ℝ,
        ∫ y in Set.Ioi (10 : ℝ), (g y - 327 / 50) ^ 2 * gaussianPDFReal 0 1 (y - u) =
        (∫ y in Set.Ioc (10 : ℝ) (54 / 5),
          ((67 / 8 : ℝ) * y + (-(1541 / 20)) - 327 / 50) ^ 2 * gaussianPDFReal 0 1 (y - u)) +
        (67 / 5 - 327 / 50 : ℝ) ^ 2 * stdNormalTail (54 / 5 - u) := by
      intro u
      have hu : Set.Ioi (10 : ℝ) = Set.Ioc 10 (54 / 5) ∪ Set.Ioi (54 / 5) :=
        (Set.Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
      have hint := integrable_sq_sub_mul_phi_of_bounded hg hMg (327 / 50) u
      rw [hu, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        hint.integrableOn hint.integrableOn]
      congr 1
      · refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
        dsimp only [g]; rw [slopedRampG_eq_ramp2_pos hy.1 hy.2]; ring
      · rw [← integral_Ioi_gaussianPDFReal_zero_one_sub, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
        dsimp only [g]; rw [slopedRampG_eq_d2_pos hy]
    have hIL_le : ∫ y in Set.Ioi (10 : ℝ),
        (g y - 327 / 50) ^ 2 * gaussianPDFReal 0 1 (y - 323 / 50) ≤
        1 / 800 + (67 / 5 - 327 / 50) ^ 2 * (1 / 125000) := by
      rw [hsplit_R (323 / 50)]
      have hR := ramp_right_le_of_bounds (y₁ := 10) (y₂ := 54 / 5) (u := 323 / 50) (c := 67 / 8)
        (d := -(1541 / 20)) (u₀ := 327 / 50) (p_hi := 19 / 25000) (e_lo := 184 / 3125)
        (Q0 := 13721 / 5000) (QL := 7471 / 400) (q := 1 / 800) (by norm_num) (by norm_num)
        (by rw [show (10 : ℝ) - 323 / 50 = 177 / 50 by norm_num]
            exact gaussianPDFReal_le_of_taylor16 (q₁ := 16901 / 25000) (q₂ := 2611 / 12500)
              (q₃ := 19037 / 10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (by rw [show -((10 : ℝ) - 323 / 50) * (54 / 5 - 10) = -(354 / 125 : ℝ) by norm_num]
            exact le_exp_neg_of_taylor8 (q₁ := 70187 / 100000) (q₂ := 24267 / 100000)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (by unfold rampExpPolyQ; norm_num) (by norm_num)
        (by unfold rampExpPolyQ; norm_num) (by norm_num)
      have hF : stdNormalTail (54 / 5 - 323 / 50) ≤ (1 / 125000 : ℝ) := by
        rw [show (54 / 5 : ℝ) - 323 / 50 = 217 / 50 by norm_num]
        exact stdNormalTail_le_of_c3_taylor16 (q₁ := 13891 / 25000) (q₂ := 2383 / 25000)
          (q₃ := 413 / 5000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num)
      linarith only [hR, hF]
    have hIR_le : ∫ y in Set.Ioi (10 : ℝ),
        (g y - 327 / 50) ^ 2 * gaussianPDFReal 0 1 (y - 67 / 10) ≤
        159 / 50000 + (67 / 5 - 327 / 50) ^ 2 * (21 / 1000000) := by
      rw [hsplit_R (67 / 10)]
      have hR := ramp_right_le_of_bounds (y₁ := 10) (y₂ := 54 / 5) (u := 67 / 10) (c := 67 / 8)
        (d := -(1541 / 20)) (u₀ := 327 / 50) (p_hi := 69 / 40000) (e_lo := 1427 / 20000)
        (Q0 := 3451 / 1000) (QL := 2817 / 125) (q := 159 / 50000) (by norm_num) (by norm_num)
        (by rw [show (10 : ℝ) - 67 / 10 = 33 / 10 by norm_num]
            exact gaussianPDFReal_le_of_taylor16 (q₁ := 71159 / 100000) (q₂ := 25641 / 100000)
              (q₃ := 21613 / 5000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (by rw [show -((10 : ℝ) - 67 / 10) * (54 / 5 - 10) = -(66 / 25 : ℝ) by norm_num]
            exact le_exp_neg_of_taylor8 (q₁ := 17973 / 25000) (q₂ := 3339 / 12500)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (by unfold rampExpPolyQ; norm_num) (by norm_num)
        (by unfold rampExpPolyQ; norm_num) (by norm_num)
      have hF : stdNormalTail (54 / 5 - 67 / 10) ≤ (21 / 1000000 : ℝ) := by
        rw [show (54 / 5 : ℝ) - 67 / 10 = 41 / 10 by norm_num]
        exact stdNormalTail_le_of_c3_taylor16 (q₁ := 1849 / 3125) (q₂ := 383 / 3125)
          (q₃ := 2257 / 10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num)
      linarith only [hR, hF]
    have hIP_le : ∫ y in Set.Ioi (10 : ℝ), gaussianPDFReal 0 1 (y - 327 / 50) ≤
        599 / 200000 := by
      rw [integral_Ioi_gaussianPDFReal_zero_one_sub]
      exact (stdNormalTail_antitone (by norm_num : (11 / 4 : ℝ) ≤ 10 - 327 / 50)).trans
        slopedRamp_T_11_4_le
    exact decoupled_comb_le hdec hw1L hw1R heu1R hIL_le hIR_le hIP_le
      (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦
        mul_nonneg (sq_nonneg _) (gaussianPDFReal_nonneg ..))
      (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦
        mul_nonneg (sq_nonneg _) (gaussianPDFReal_nonneg ..))
      (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ gaussianPDFReal_nonneg ..)
      (by norm_num) (by norm_num) (by norm_num)
  linarith only [hMatch, hFarL, hAdjL, hAdjR]

/-- Certified Stage 2 bound on outer flat Branch 2 `(10, ∞)` for `(slopedRampBenchmarkF,
slopedRampBenchmarkG)`. -/
private lemma slopedRamp_branch2_stage2_le :
    ∫ x in Set.Ioi (10 : ℝ),
        gaussianCondRisk slopedRampBenchmarkG (slopedRampBenchmarkF x) ∂(stateMeasure 5) ≤
      11 / 10000 := by
  set g := slopedRampBenchmarkG
  have hg : Measurable g := measurable_oddTwoRampPolicy ..
  have hMg : ∀ y, |g y| ≤ 67 / 5 := abs_slopedRampG_le
  have hcongr : ∫ x in Set.Ioi (10 : ℝ),
      gaussianCondRisk g (slopedRampBenchmarkF x) ∂(stateMeasure 5) =
      stdNormalTail 2 * gaussianCondRisk g (67 / 5) := by
    have h1 : ∫ x in Set.Ioi (10 : ℝ),
        gaussianCondRisk g (slopedRampBenchmarkF x) ∂(stateMeasure 5) =
        ∫ _ in Set.Ioi (10 : ℝ), gaussianCondRisk g (67 / 5) * (1 : ℝ) ∂(stateMeasure 5) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      have hx' : (10 : ℝ) < x := hx
      simp [slopedRampBenchmarkF, oddFivePieceSlopedPolicy, hx']
    rw [h1, integral_const_mul, stateMeasure, integral_Ioi_one_gaussianReal_zero (by norm_num),
      show (10 : ℝ) / 5 = 2 by norm_num, mul_comm]
  rw [hcongr]
  have hrisk : gaussianCondRisk g (67 / 5) ≤
      (2 * (67 / 5)) ^ 2 * (1 / 10 ^ 10) + (131 / 20 - 67 / 5) ^ 2 * (339 / 1000000) +
        1611 / 50000 := by
    have hint := integrable_sq_sub_mul_phi_of_bounded hg hMg (67 / 5) (67 / 5)
    rw [gaussianCondRisk_eq_integral_shift,
      ← integral_add_compl (s := Set.Iic (19 / 5 : ℝ)) measurableSet_Iic hint, Set.compl_Iic]
    have hu1 : Set.Ioi (19 / 5 : ℝ) = Set.Ioc (19 / 5) 10 ∪ Set.Ioi 10 :=
      (Set.Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
    have hu2 : Set.Ioi (10 : ℝ) = Set.Ioc 10 (54 / 5) ∪ Set.Ioi (54 / 5) :=
      (Set.Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
    rw [hu1, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      hint.integrableOn hint.integrableOn]
    rw [hu2, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      hint.integrableOn hint.integrableOn]
    have hA : ∫ y in Set.Iic (19 / 5 : ℝ),
        (g y - 67 / 5) ^ 2 * gaussianPDFReal 0 1 (y - 67 / 5) ≤
        (2 * (67 / 5)) ^ 2 * (1 / 10 ^ 10) := by
      have h1 := setIntegral_sq_sub_mul_phi_le hg (S := Set.Iic (19 / 5)) measurableSet_Iic
        (67 / 5) (2 * (67 / 5)) fun y _ ↦ by
          have := hMg y; rw [abs_le] at this ⊢; constructor <;> linarith
      rw [integral_Iic_gaussianPDFReal_zero_one_sub] at h1
      have hT := stdNormalTail_le_of_ge_nine (z := 67 / 5 - 19 / 5) (by norm_num)
      exact h1.trans (mul_le_mul_of_nonneg_left hT (by positivity))
    have hB : ∫ y in Set.Ioc (19 / 5 : ℝ) 10,
        (g y - 67 / 5) ^ 2 * gaussianPDFReal 0 1 (y - 67 / 5) ≤
        (131 / 20 - 67 / 5) ^ 2 * (339 / 1000000) := by
      have h1 : ∫ y in Set.Ioc (19 / 5 : ℝ) 10,
          (g y - 67 / 5) ^ 2 * gaussianPDFReal 0 1 (y - 67 / 5) =
          (131 / 20 - 67 / 5 : ℝ) ^ 2 *
            ∫ y in Set.Ioc (19 / 5 : ℝ) 10, gaussianPDFReal 0 1 (y - 67 / 5) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
        dsimp only [g]; rw [slopedRampG_eq_d1_pos hy.1 hy.2]
      rw [h1]
      have h2 := integral_Ioc_gaussianPDFReal_zero_one_sub_le_left (a := 19 / 5) (b := 10)
        (by norm_num) (67 / 5)
      rw [show (67 / 5 : ℝ) - 10 = 17 / 5 by norm_num] at h2
      have h3 := h2.trans (stdNormalTail_le_of_c3_taylor16 (q₁ := 34843 / 50000)
        (q₂ := 23583 / 100000) (q₃ := 7733 / 2500000) (q := 339 / 1000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      exact mul_le_mul_of_nonneg_left h3 (by positivity)
    have hC : ∫ y in Set.Ioc (10 : ℝ) (54 / 5),
        (g y - 67 / 5) ^ 2 * gaussianPDFReal 0 1 (y - 67 / 5) ≤ 1611 / 50000 := by
      have hcongrC : ∫ y in Set.Ioc (10 : ℝ) (54 / 5),
          (g y - 67 / 5) ^ 2 * gaussianPDFReal 0 1 (y - 67 / 5) =
          ∫ y in Set.Ioc (10 : ℝ) (54 / 5),
            ((67 / 8 : ℝ) * y + (-(1541 / 20)) - 67 / 5) ^ 2 *
              gaussianPDFReal 0 1 (y - 67 / 5) := by
        refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
        dsimp only [g]; rw [slopedRampG_eq_ramp2_pos hy.1 hy.2]; ring
      rw [hcongrC]
      exact ramp_left_le_of_bounds (y₁ := 10) (y₂ := 54 / 5) (u := 67 / 5) (c := 67 / 8)
        (d := -(1541 / 20)) (u₀ := 67 / 5) (p_hi := 6793 / 500000) (e_lo := 3123 / 25000)
        (Q0 := 87569 / 10000) (QL := 511159 / 10000) (q := 1611 / 50000) (by norm_num) (by norm_num)
        (by rw [show (67 / 5 : ℝ) - 54 / 5 = 13 / 5 by norm_num]
            exact gaussianPDFReal_le_of_taylor16 (q₁ := 40479 / 50000) (q₂ := 21479 / 50000)
              (q₃ := 340547 / 10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (by rw [show -((67 / 5 : ℝ) - 54 / 5) * (54 / 5 - 10) = -(52 / 25 : ℝ) by norm_num]
            exact le_exp_neg_of_taylor8 (q₁ := 15421 / 20000) (q₂ := 7069 / 20000)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (by unfold rampExpPolyQ; norm_num) (by norm_num)
        (by unfold rampExpPolyQ; norm_num) (by norm_num)
    have hD : ∫ y in Set.Ioi (54 / 5 : ℝ),
        (g y - 67 / 5) ^ 2 * gaussianPDFReal 0 1 (y - 67 / 5) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
      dsimp only [g]; rw [slopedRampG_eq_d2_pos hy]; ring
    linarith
  obtain ⟨_, ⟨_, hT2_hi⟩, _, _, _⟩ := slopedRamp_T_P_bounds
  have hprod := mul_le_mul hT2_hi hrisk (gaussianCondRisk_nonneg g (67 / 5)) (by norm_num)
  linarith

/-- **Certified Sharp 1D Closed-Form Benchmark Bound (`≤ 847 / 5000 = 0.1694`):**
`witsenhausenCost (1 / 5) 5 slopedRampBenchmarkF slopedRampBenchmarkG ≤ 847 / 5000`,
proved in pure closed-form 1D via Antitone–Monotone Kernel Decoupling with zero quadrature
tables. -/
theorem witsenhausenCost_slopedRamp_benchmark_le :
    witsenhausenCost (1 / 5) 5 slopedRampBenchmarkF slopedRampBenchmarkG ≤ 847 / 5000 := by
  have hf : Measurable slopedRampBenchmarkF := measurable_oddFivePieceSlopedPolicy ..
  have hg : Measurable slopedRampBenchmarkG := measurable_oddTwoRampPolicy ..
  have hMf : ∀ x, |slopedRampBenchmarkF x| ≤ 67 / 5 :=
    abs_oddFivePieceSlopedPolicy_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hMg : ∀ y, |slopedRampBenchmarkG y| ≤ 67 / 5 := abs_slopedRampG_le
  rw [witsenhausenCost_odd_eq_two_mul_Ioi (1 / 5) (by norm_num) hf hg hMf hMg
    (oddFivePieceSlopedPolicy_neg (by norm_num) (by norm_num) _ _ _ _)
    (oddTwoRampPolicy_neg (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _)]
  have hint_s2 : IntegrableOn (fun x : ℝ ↦
      gaussianCondRisk slopedRampBenchmarkG (slopedRampBenchmarkF x))
      (Set.Ioi 0) (stateMeasure 5) := by
    have hf_L2 : MemLp slopedRampBenchmarkF 2 (stateMeasure 5) := memLp_two_of_abs_le _ hf hMf
    have hg_L2 : MemLp (fun p ↦ slopedRampBenchmarkG (observation slopedRampBenchmarkF p)) 2
        (jointMeasure 5) :=
      memLp_two_of_abs_le _ (hg.comp ((hf.comp measurable_fst).add measurable_snd)) fun p ↦ hMg _
    exact (((hf_L2.comp_fst noiseMeasure).sub hg_L2).integrable_sq).integral_prod_left.integrableOn
  rw [setIntegral_Ioi_zero_split (t₁ := 10 / 3) (t₂ := 10) (by norm_num) (by norm_num) hint_s2]
  linarith [slopedRamp_stage1_and_matched_le, slopedRamp_branch0_stage2_le,
    slopedRamp_branch1_stage2_le, slopedRamp_branch2_stage2_le]

/-- **Certified Sharp 1D Closed-Form Benchmark Bound (`< 17 / 100`):**
`witsenhausenCost (1 / 5) 5 slopedRampBenchmarkF slopedRampBenchmarkG < 17 / 100`. -/
theorem witsenhausenCost_slopedRamp_benchmark_lt :
    witsenhausenCost (1 / 5) 5 slopedRampBenchmarkF slopedRampBenchmarkG < 17 / 100 :=
  lt_of_le_of_lt witsenhausenCost_slopedRamp_benchmark_le (by norm_num)

/-- **Sharp Optimal Cost Certificate (`≤ 847 / 5000 = 0.1694`):**
`optimalCost (1 / 5) 5 ≤ 847 / 5000`. -/
theorem optimalCost_benchmark_le_sharp : optimalCost (1 / 5) 5 ≤ 847 / 5000 := by
  have hf : Measurable slopedRampBenchmarkF := measurable_oddFivePieceSlopedPolicy ..
  have hg : Measurable slopedRampBenchmarkG := measurable_oddTwoRampPolicy ..
  have hfin : witsenhausenECost (1 / 5) 5 slopedRampBenchmarkF slopedRampBenchmarkG ≠ ⊤ :=
    witsenhausenECost_ne_top_of_bounded (1 / 5) 5 hf hg
      (abs_oddFivePieceSlopedPolicy_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      abs_slopedRampG_le
  exact (optimalCost_le (1 / 5) 5 hf hg hfin).trans witsenhausenCost_slopedRamp_benchmark_le

/-- **Sharp Optimal Cost Certificate (`< 17 / 100`):** `optimalCost (1 / 5) 5 < 17 / 100`. -/
theorem optimalCost_benchmark_lt_sharp : optimalCost (1 / 5) 5 < 17 / 100 :=
  lt_of_le_of_lt optimalCost_benchmark_le_sharp (by norm_num)

/-! ### Part 5C: Tightened Global Benchmark Bracket at `(k, σ) = (1 / 5, 5)` -/

/-- **Tightened Certified Two-Sided Benchmark Bracket at `(k, σ) = (1 / 5, 5)`:**
`1036 / 10000 ≤ optimalCost (1 / 5) 5 < 17 / 100` and
`9 / 16 ≤ optimalAffineCost (1 / 5) 5`,
combining the full Jacobi-theta Alternating Translation-Pairing lower bound (M4.4) with the
closed-form 5-piece sloped-step + 2-ramp upper bound (M4.3) and affine lower bound (M1.4). -/
theorem witsenhausen_benchmark_tight_bracket :
    (1036 / 10000 : ℝ) ≤ optimalCost (1 / 5) 5 ∧
      optimalCost (1 / 5) 5 < 17 / 100 ∧
      (9 / 16 : ℝ) ≤ optimalAffineCost (1 / 5) 5 :=
  ⟨witsenhausen_benchmark_jacobi_lowerBound, optimalCost_benchmark_lt_sharp,
    nine_sixteenths_le_optimalAffineCost_benchmark⟩

end Witsenhausen
