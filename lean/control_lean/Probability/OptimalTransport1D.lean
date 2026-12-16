/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Probability.CDF
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.TightNormed
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Sequences

/-!
# 1D Optimal Transport, Quantile Functions, and Monotone Rearrangement

This file develops one-dimensional quadratic optimal transport (`W₂²`) and monotone rearrangement
for Borel probability measures on `ℝ`, written in general Mathlib-reusable style.

## Main Definitions

- `ProbabilityTheory.uniform01`: Lebesgue measure restricted to `(0, 1)`.
- `ProbabilityTheory.quantile μ u`: generalized inverse `sInf {x : ℝ | u ≤ cdf μ x}` of `cdf μ`
  (characterized by the Galois connection on `u ∈ (0, 1)`; takes junk value `0` for `u ≤ 0` and
  `u > 1`, and at `u = 1` when `μ` has no finite upper support endpoint).
- `ProbabilityTheory.monotoneTransport μ ν`: Brenier/Monge transport map
  `x ↦ quantile ν (cdf μ x)` (monotone on `{x | cdf μ x ∈ Ioo 0 1}`, and globally `Monotone` when
  `∀ x, cdf μ x ∈ Ioo 0 1`, e.g., for nondegenerate Gaussians).
- `ProbabilityTheory.IsCoupling μ ν π`: predicate that `π` on `ℝ × ℝ` has marginals `μ` and `ν`.
- `ProbabilityTheory.eWassersteinSq μ ν` / `ProbabilityTheory.wassersteinSq μ ν`:
  quadratic Wasserstein distance squared `W₂²(μ, ν)` in `ℝ≥0∞` and `ℝ`.

## Main Results

- `ProbabilityTheory.quantile_le_iff_le_cdf`: Galois connection `quantile μ u ≤ x ↔ u ≤ cdf μ x`
  for `u ∈ (0, 1)`.
- `ProbabilityTheory.map_quantile_uniform01`: `uniform01.map (quantile μ) = μ`.
- `ProbabilityTheory.map_cdf_eq_uniform01`: for atomless `μ` (`NullSingletonClass μ`),
  `μ.map (cdf μ) = uniform01` (probability integral transform).
- `ProbabilityTheory.map_monotoneTransport`: for atomless `μ`,
  `μ.map (monotoneTransport μ ν) = ν`.
- `ProbabilityTheory.eWassersteinSq_eq_quantile`, `ProbabilityTheory.eWassersteinSq_eq_zero_iff`,
  `ProbabilityTheory.wassersteinSq_eq_zero_iff`: exact 1D optimal transport formula
  `eWassersteinSq μ ν = ∫⁻ u in (0, 1), ofReal ((quantile μ u - quantile ν u)²)` (proved via
  the Hoeffding–Tonelli identity with no `L²` or compact-support assumptions) and definiteness
  `W₂²(μ, ν) = 0 ↔ μ = ν`.
- `ProbabilityTheory.eWassersteinSq_eq_monotoneTransport`: for atomless `μ`,
  `monotoneTransport μ ν` attains `eWassersteinSq μ ν`.
- `ProbabilityTheory.lintegral_sq_sub_monotoneTransport_le`,
  `ProbabilityTheory.integral_sq_sub_monotoneTransport_le`,
  `ProbabilityTheory.integral_mul_le_monotoneTransport`:
  1D monotone rearrangement (Hardy–Littlewood inequality).
- `ProbabilityTheory.tendsto_cdf_of_tendsto_probabilityMeasure`,
  `ProbabilityTheory.tendsto_quantile_of_tendsto_probabilityMeasure`,
  `ProbabilityTheory.ae_tendsto_quantile_of_tendsto_probabilityMeasure`:
  Portmanteau CDF convergence and 1D Skorokhod representation (a.e. quantile convergence under
  weak convergence in `ProbabilityMeasure ℝ`).
- `ProbabilityTheory.eWassersteinSq_le_liminf`,
  `ProbabilityTheory.lowerSemicontinuous_eWassersteinSq`,
  `ProbabilityTheory.lowerSemicontinuous_eWassersteinSq_uncurry`:
  weak lower semicontinuity (marginal and joint) of `eWassersteinSq` on `ProbabilityMeasure ℝ`.
- `ProbabilityTheory.lintegral_sq_le_of_eWassersteinSq`,
  `ProbabilityTheory.memLp_id_of_eWassersteinSq_lt_top`,
  `ProbabilityTheory.isTightMeasureSet_of_lintegral_sq_le`,
  `ProbabilityTheory.isCompact_setOf_eWassersteinSq_le`,
  `ProbabilityTheory.exists_subseq_tendsto_of_eWassersteinSq_le`:
  second-moment control, tightness, and Prokhorov compactness of `W₂²` sublevel sets.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Uniform Measure on `(0, 1)` and Quantile Functions -/

/-- The uniform probability measure on the open unit interval `(0, 1)`. -/
noncomputable def uniform01 : Measure ℝ :=
  volume.restrict (Ioo (0 : ℝ) 1)

instance instIsProbabilityMeasureUniform01 : IsProbabilityMeasure uniform01 where
  measure_univ := by
    rw [uniform01, Measure.restrict_apply_univ, Real.volume_Ioo]
    simp

/-- Generalized inverse (quantile function) of the cumulative distribution function `cdf μ`:
`quantile μ u = sInf {x : ℝ | u ≤ cdf μ x}`.

Intended for probability measures `μ` and `u ∈ (0, 1)`, where `quantile_le_iff_le_cdf` gives the
exact Galois connection `quantile μ u ≤ x ↔ u ≤ cdf μ x`. Outside `(0, 1)`, `sInf` evaluates to
the junk value `0` for `u ≤ 0` (`sInf Set.univ`) and `u > 1` (`sInf ∅`), and also at `u = 1`
whenever `μ` has unbounded upper support. Because Mathlib's `cdf μ` is a valid `StieltjesFunction`
with limits `0` and `1` for every `μ : Measure ℝ`, the order lemmas below do not formally require
`[IsProbabilityMeasure μ]`, though `cdf μ` only matches `μ (Iic ·)` for probability measures. -/
noncomputable def quantile (μ : Measure ℝ) (u : ℝ) : ℝ :=
  sInf {x : ℝ | u ≤ cdf μ x}

lemma quantile_set_nonempty (μ : Measure ℝ) {u : ℝ} (hu : u < 1) :
    {x : ℝ | u ≤ cdf μ x}.Nonempty := by
  have h1 : ∀ᶠ x in atTop, u < cdf μ x :=
    (tendsto_order.mp (tendsto_cdf_atTop μ)).1 u hu
  rcases h1.exists with ⟨x, hx⟩
  exact ⟨x, hx.le⟩

lemma quantile_set_bddBelow (μ : Measure ℝ) {u : ℝ} (hu : 0 < u) :
    BddBelow {x : ℝ | u ≤ cdf μ x} := by
  have h0 : ∀ᶠ x in atBot, cdf μ x < u :=
    (tendsto_order.mp (tendsto_cdf_atBot μ)).2 u hu
  rcases h0.exists with ⟨a, ha⟩
  refine ⟨a, fun x hx ↦ ?_⟩
  by_contra hlt
  have hxa : x ≤ a := le_of_not_ge hlt
  exact not_lt_of_ge hx ((monotone_cdf μ hxa).trans_lt ha)

/-- Fundamental Galois connection between `quantile μ` and `cdf μ` on `(0, 1)`:
`quantile μ u ≤ x ↔ u ≤ cdf μ x`. -/
theorem quantile_le_iff_le_cdf (μ : Measure ℝ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    quantile μ u ≤ x ↔ u ≤ cdf μ x := by
  have hne : {z : ℝ | u ≤ cdf μ z}.Nonempty := quantile_set_nonempty μ hu.2
  have hbdd : BddBelow {z : ℝ | u ≤ cdf μ z} := quantile_set_bddBelow μ hu.1
  constructor
  · intro hle
    have hseq : ∀ n : ℕ, u ≤ cdf μ (x + (1 : ℝ) / ((n : ℝ) + 1)) := by
      intro n
      have hlt : quantile μ u < x + (1 : ℝ) / ((n : ℝ) + 1) :=
        lt_of_le_of_lt hle (lt_add_of_pos_right x (by positivity))
      obtain ⟨z, hz, hzx⟩ := exists_lt_of_csInf_lt hne hlt
      exact hz.trans (monotone_cdf μ hzx.le)
    have htend_arg : Tendsto (fun n : ℕ ↦ x + (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[≥] x) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall fun n ↦ by
          simp only [one_div, mem_Ici, le_add_iff_nonneg_right, inv_nonneg]
          positivity)
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using tendsto_const_nhds.add h0
    have htend : Tendsto (fun n : ℕ ↦ cdf μ (x + (1 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 (cdf μ x)) :=
      ((cdf μ).right_continuous x).tendsto.comp htend_arg
    exact ge_of_tendsto htend (Eventually.of_forall hseq)
  · intro hle
    exact csInf_le hbdd hle

lemma lt_quantile_iff_cdf_lt (μ : Measure ℝ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    x < quantile μ u ↔ cdf μ x < u := by
  rw [← not_le, ← not_le, quantile_le_iff_le_cdf μ hu x]

lemma monotoneOn_quantile (μ : Measure ℝ) : MonotoneOn (quantile μ) (Ioo (0 : ℝ) 1) := by
  intro u₁ hu₁ u₂ hu₂ hle
  refine csInf_le_csInf (quantile_set_bddBelow μ hu₁.1) (quantile_set_nonempty μ hu₂.2) ?_
  intro x hx
  exact hle.trans hx

/-- The quantile function `quantile μ` is left-continuous on `(0, 1)`. -/
theorem continuousWithinAt_Iic_quantile (μ : Measure ℝ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    ContinuousWithinAt (quantile μ) (Iic u) u := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hlt : quantile μ u - ε < quantile μ u := by linarith
  have hcdf_lt : cdf μ (quantile μ u - ε) < u := (lt_quantile_iff_cdf_lt μ hu _).mp hlt
  set δ := min (u - cdf μ (quantile μ u - ε)) (u / 2)
  have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hcdf_lt) (by linarith [hu.1])
  refine ⟨δ, hδ_pos, fun v hv hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hv_le : v ≤ u := hv
  have hv_gt_cdf : cdf μ (quantile μ u - ε) < v := by
    have : u - v < δ := by rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hv_le)] at hdist
    linarith [min_le_left (u - cdf μ (quantile μ u - ε)) (u / 2)]
  have hv_pos : 0 < v := by
    have : u - v < δ := by rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hv_le)] at hdist
    linarith [min_le_right (u - cdf μ (quantile μ u - ε)) (u / 2), hu.1]
  have hv_mem : v ∈ Ioo (0 : ℝ) 1 := ⟨hv_pos, hv_le.trans_lt hu.2⟩
  have hq_le : quantile μ v ≤ quantile μ u := monotoneOn_quantile μ hv_mem hu hv_le
  have hq_gt : quantile μ u - ε < quantile μ v := (lt_quantile_iff_cdf_lt μ hv_mem _).mpr hv_gt_cdf
  rw [abs_lt]
  constructor <;> linarith

@[fun_prop]
lemma measurable_quantile (μ : Measure ℝ) : Measurable (quantile μ) := by
  refine measurable_of_Iic fun x ↦ ?_
  have hsplit : quantile μ ⁻¹' Iic x =
      (quantile μ ⁻¹' Iic x ∩ Ioo 0 1) ∪
      (quantile μ ⁻¹' Iic x ∩ Iic 0) ∪
      (quantile μ ⁻¹' Iic x ∩ {1}) ∪
      (quantile μ ⁻¹' Iic x ∩ Ioi 1) := by
    ext u
    simp only [mem_union, mem_inter_iff, mem_Ioo, mem_Iic, mem_singleton_iff, mem_Ioi]
    constructor
    · intro hu
      rcases le_or_gt u 0 with h0 | h0
      · exact Or.inl (Or.inl (Or.inr ⟨hu, h0⟩))
      · rcases lt_trichotomy u 1 with h1 | rfl | h1
        · exact Or.inl (Or.inl (Or.inl ⟨hu, h0, h1⟩))
        · exact Or.inl (Or.inr ⟨hu, rfl⟩)
        · exact Or.inr ⟨hu, h1⟩
    · rintro (((⟨hu, _⟩ | ⟨hu, _⟩) | ⟨hu, _⟩) | ⟨hu, _⟩) <;> exact hu
  rw [hsplit]
  have hm1 : MeasurableSet (quantile μ ⁻¹' Iic x ∩ Ioo 0 1) := by
    have heq : quantile μ ⁻¹' Iic x ∩ Ioo 0 1 = Iic (cdf μ x) ∩ Ioo 0 1 := by
      ext u
      simp only [mem_inter_iff, mem_preimage, mem_Iic]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(quantile_le_iff_le_cdf μ h2 x).mp h1, h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨(quantile_le_iff_le_cdf μ h2 x).mpr h1, h2⟩⟩
    rw [heq]
    exact measurableSet_Iic.inter measurableSet_Ioo
  have hm2 : MeasurableSet (quantile μ ⁻¹' Iic x ∩ Iic 0) := by
    have hconst : ∀ u ∈ Iic (0 : ℝ), quantile μ u = 0 := by
      intro u hu
      have huniv : {z : ℝ | u ≤ cdf μ z} = Set.univ := by
        ext z; simp [hu.trans (cdf_nonneg μ z)]
      rw [quantile, huniv, Real.sInf_univ]
    by_cases hx : (0 : ℝ) ≤ x
    · have : quantile μ ⁻¹' Iic x ∩ Iic 0 = Iic 0 := by
        ext u; simp only [mem_inter_iff, mem_preimage, mem_Iic]
        exact ⟨fun h ↦ h.2, fun hu ↦ ⟨by rw [hconst u hu]; exact hx, hu⟩⟩
      rw [this]; exact measurableSet_Iic
    · have : quantile μ ⁻¹' Iic x ∩ Iic 0 = ∅ := by
        ext u; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_empty_iff_false, iff_false,
          not_and]
        intro h1 hu
        rw [hconst u hu] at h1
        exact hx h1
      rw [this]; exact MeasurableSet.empty
  have hm3 : MeasurableSet (quantile μ ⁻¹' Iic x ∩ {1}) := by
    by_cases h1 : quantile μ 1 ≤ x
    · have : quantile μ ⁻¹' Iic x ∩ {1} = {1} := by
        ext u; simp [h1]
      rw [this]; exact measurableSet_singleton 1
    · have : quantile μ ⁻¹' Iic x ∩ {1} = ∅ := by
        ext u; simp [h1]
      rw [this]; exact MeasurableSet.empty
  have hm4 : MeasurableSet (quantile μ ⁻¹' Iic x ∩ Ioi 1) := by
    have hconst : ∀ u ∈ Ioi (1 : ℝ), quantile μ u = 0 := by
      intro u hu
      have hempty : {z : ℝ | u ≤ cdf μ z} = ∅ := by
        ext z; simp [not_le_of_gt (lt_of_le_of_lt (cdf_le_one μ z) hu)]
      rw [quantile, hempty, Real.sInf_empty]
    by_cases hx : (0 : ℝ) ≤ x
    · have : quantile μ ⁻¹' Iic x ∩ Ioi 1 = Ioi 1 := by
        ext u; simp only [mem_inter_iff, mem_preimage, mem_Iic]
        exact ⟨fun h ↦ h.2, fun hu ↦ ⟨by rw [hconst u hu]; exact hx, hu⟩⟩
      rw [this]; exact measurableSet_Ioi
    · have : quantile μ ⁻¹' Iic x ∩ Ioi 1 = ∅ := by
        ext u; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_empty_iff_false, iff_false,
          not_and]
        intro h1 hu
        rw [hconst u hu] at h1
        exact hx h1
      rw [this]; exact MeasurableSet.empty
  exact ((hm1.union hm2).union hm3).union hm4

lemma uniform01_Iic {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    uniform01 (Iic a) = ENNReal.ofReal a := by
  rw [uniform01, Measure.restrict_apply measurableSet_Iic]
  rcases eq_or_lt_of_le ha1 with rfl | hlt
  · have : Iic (1 : ℝ) ∩ Ioo 0 1 = Ioo 0 1 := by
      ext u; simp only [mem_inter_iff, mem_Iic, mem_Ioo]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.2.le, h⟩⟩
    rw [this, Real.volume_Ioo]
    simp
  · have : Iic a ∩ Ioo (0 : ℝ) 1 = Ioc 0 a := by
      ext u; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_Ioc]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans_lt hlt⟩⟩
    rw [this, Real.volume_Ioc, sub_zero]

lemma uniform01_Ioc_diff {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    uniform01 {u : ℝ | u ≤ a ∧ b < u} = ENNReal.ofReal a - ENNReal.ofReal b := by
  have heq : {u : ℝ | u ≤ a ∧ b < u} = Iic a \ Iic b := by
    ext u; simp [and_comm]
  rw [heq]
  rcases le_or_gt a b with hab | hba
  · have hsub : Iic a ⊆ Iic b := Iic_subset_Iic.mpr hab
    rw [sdiff_eq_empty.mpr hsub, measure_empty, eq_comm, tsub_eq_zero_iff_le]
    exact ENNReal.ofReal_le_ofReal hab
  · have hsub : Iic b ⊆ Iic a := Iic_subset_Iic.mpr hba.le
    rw [measure_sdiff hsub measurableSet_Iic.nullMeasurableSet (measure_ne_top _ _),
      uniform01_Iic ha0 ha1, uniform01_Iic hb0 hb1]

/-- Pushforward of `uniform01` by `quantile μ` recovers `μ`. -/
theorem map_quantile_uniform01 (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    uniform01.map (quantile μ) = μ := by
  refine Measure.ext_of_Iic _ _ fun x ↦ ?_
  rw [Measure.map_apply (measurable_quantile μ) measurableSet_Iic, uniform01,
    Measure.restrict_apply (measurable_quantile μ measurableSet_Iic)]
  have heq : quantile μ ⁻¹' Iic x ∩ Ioo 0 1 = Iic (cdf μ x) ∩ Ioo 0 1 := by
    ext u
    simp only [mem_inter_iff, mem_preimage, mem_Iic]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(quantile_le_iff_le_cdf μ h2 x).mp h1, h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨(quantile_le_iff_le_cdf μ h2 x).mpr h1, h2⟩⟩
  rw [heq, ← Measure.restrict_apply measurableSet_Iic, ← uniform01,
    uniform01_Iic (cdf_nonneg μ x) (cdf_le_one μ x), ofReal_cdf]

/-! ### Atomless Measures, Probability Integral Transform, and Monotone Transport -/

/-- The CDF of an atomless (`NullSingletonClass`) probability measure on `ℝ` is continuous. -/
theorem continuous_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    Continuous (cdf μ) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hsing : (cdf μ).measure {x} = 0 := by
    rw [measure_cdf μ, measure_singleton]
  rw [StieltjesFunction.measure_singleton] at hsing
  have hle : Function.leftLim (cdf μ) x ≤ cdf μ x := (monotone_cdf μ).leftLim_le le_rfl
  have hsub : cdf μ x - Function.leftLim (cdf μ) x ≤ 0 := by
    rwa [ENNReal.ofReal_eq_zero] at hsing
  have hleft : Function.leftLim (cdf μ) x = cdf μ x := le_antisymm hle (by linarith)
  have hright : Function.rightLim (cdf μ) x = cdf μ x :=
    ((monotone_cdf μ).continuousWithinAt_Ioi_iff_rightLim_eq.mp
      (((cdf μ).right_continuous x).mono Ioi_subset_Ici_self))
  rw [(monotone_cdf μ).continuousAt_iff_leftLim_eq_rightLim, hleft, hright]

lemma cdf_quantile_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    cdf μ (quantile μ u) = u := by
  have hge : u ≤ cdf μ (quantile μ u) := (quantile_le_iff_le_cdf μ hu (quantile μ u)).mp le_rfl
  apply le_antisymm _ hge
  by_contra hgt
  have hlt : u < cdf μ (quantile μ u) := lt_of_not_ge hgt
  have hcont : ContinuousAt (cdf μ) (quantile μ u) := (continuous_cdf μ).continuousAt
  have hev : ∀ᶠ y in 𝓝 (quantile μ u), u < cdf μ y :=
    hcont.eventually (Ioi_mem_nhds hlt)
  rcases Metric.eventually_nhds_iff.mp hev with ⟨δ, hδ, hy⟩
  have hy_mem : u ≤ cdf μ (quantile μ u - δ / 2) := by
    refine (hy ?_).le
    rw [Real.dist_eq, show quantile μ u - δ / 2 - quantile μ u = -(δ / 2) by ring, abs_neg,
      abs_of_pos (half_pos hδ)]
    linarith
  have hle : quantile μ u ≤ quantile μ u - δ / 2 :=
    (quantile_le_iff_le_cdf μ hu _).mpr hy_mem
  linarith

lemma measure_preimage_cdf_Iic (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    μ (cdf μ ⁻¹' Iic u) = ENNReal.ofReal u := by
  rcases eq_or_lt_of_le hu1 with rfl | hu1_lt
  · have huniv : cdf μ ⁻¹' Iic (1 : ℝ) = Set.univ := by
      ext x; simp [cdf_le_one μ x]
    rw [huniv, measure_univ, ENNReal.ofReal_one]
  · apply le_antisymm
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      set v := min ((u + 1) / 2) (u + (ε : ℝ))
      have hv_gt : u < v := lt_min (by linarith) (by linarith [NNReal.coe_pos.mpr hε])
      have hv_mem : v ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_lt hu0 hv_gt, lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
      have hsub : cdf μ ⁻¹' Iic u ⊆ Iic (quantile μ v) := by
        intro x hx
        by_contra hnot
        have hlt : quantile μ v < x := lt_of_not_ge hnot
        have h1 : v ≤ cdf μ x := (cdf_quantile_eq μ hv_mem) ▸ monotone_cdf μ hlt.le
        exact not_lt_of_ge (hx.trans' h1) hv_gt
      calc
        μ (cdf μ ⁻¹' Iic u) ≤ μ (Iic (quantile μ v)) := measure_mono hsub
        _ = ENNReal.ofReal (cdf μ (quantile μ v)) := (ofReal_cdf μ _).symm
        _ = ENNReal.ofReal v := by rw [cdf_quantile_eq μ hv_mem]
        _ ≤ ENNReal.ofReal (u + (ε : ℝ)) := ENNReal.ofReal_le_ofReal (min_le_right _ _)
        _ = ENNReal.ofReal u + ε := by
            rw [ENNReal.ofReal_add hu0 (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal]
    · rcases eq_or_lt_of_le hu0 with rfl | hu0_lt
      · simp
      · have hu_mem : u ∈ Ioo (0 : ℝ) 1 := ⟨hu0_lt, hu1_lt⟩
        have hsub : Iic (quantile μ u) ⊆ cdf μ ⁻¹' Iic u := fun x hx ↦
          (monotone_cdf μ hx).trans (cdf_quantile_eq μ hu_mem).le
        calc
          ENNReal.ofReal u = ENNReal.ofReal (cdf μ (quantile μ u)) := by
            rw [cdf_quantile_eq μ hu_mem]
          _ = μ (Iic (quantile μ u)) := ofReal_cdf μ _
          _ ≤ μ (cdf μ ⁻¹' Iic u) := measure_mono hsub

/-- **Probability integral transform:** if `μ` is an atomless probability measure on `ℝ`, then
the pushforward of `μ` by `cdf μ` is `uniform01`. -/
theorem map_cdf_eq_uniform01 (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    μ.map (cdf μ) = uniform01 := by
  refine Measure.ext_of_Iic _ _ fun u ↦ ?_
  rw [Measure.map_apply (continuous_cdf μ).measurable measurableSet_Iic]
  rcases lt_or_ge u 0 with hu0 | hu0
  · have hempty : cdf μ ⁻¹' Iic u = ∅ := by
      ext x; simp [not_le_of_gt (lt_of_lt_of_le hu0 (cdf_nonneg μ x))]
    have hempty' : Iic u ∩ Ioo (0 : ℝ) 1 = ∅ := by
      ext t; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_empty_iff_false, iff_false, not_and]
      intro h1 h2 _; linarith
    rw [hempty, measure_empty, uniform01, Measure.restrict_apply measurableSet_Iic, hempty',
      measure_empty]
  · rcases le_or_gt u 1 with hu1 | hu1
    · rw [measure_preimage_cdf_Iic μ hu0 hu1, uniform01_Iic hu0 hu1]
    · have huniv : cdf μ ⁻¹' Iic u = Set.univ := by
        ext x; simp [(cdf_le_one μ x).trans hu1.le]
      have huniv' : Iic u ∩ Ioo (0 : ℝ) 1 = Ioo 0 1 := by
        ext t; simp only [mem_inter_iff, mem_Iic, mem_Ioo]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.2.le.trans hu1.le, h⟩⟩
      rw [huniv, measure_univ, uniform01, Measure.restrict_apply measurableSet_Iic, huniv',
        Real.volume_Ioo]
      simp

lemma ae_cdf_mem_Ioo (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    ∀ᵐ x ∂μ, cdf μ x ∈ Ioo (0 : ℝ) 1 := by
  rw [ae_iff]
  have hpre : {x : ℝ | cdf μ x ∉ Ioo (0 : ℝ) 1} = cdf μ ⁻¹' (Ioo (0 : ℝ) 1)ᶜ := rfl
  rw [hpre, ← Measure.map_apply (continuous_cdf μ).measurable measurableSet_Ioo.compl,
    map_cdf_eq_uniform01 μ, uniform01, Measure.restrict_apply measurableSet_Ioo.compl]
  simp

/-- The Brenier / Monge transport map from `μ` to `ν`:
`monotoneTransport μ ν x = quantile ν (cdf μ x)`.

It is always nondecreasing on `{x | cdf μ x ∈ Ioo 0 1}` (`monotoneOn_monotoneTransport`), which
has full `μ`-measure whenever `μ` is atomless (`ae_cdf_mem_Ioo`), and is globally `Monotone` on
`ℝ` whenever `cdf μ` takes values strictly inside `(0, 1)` (`monotone_monotoneTransport`). Note
that for compactly supported atomless `μ`, endpoint values where `cdf μ x ∈ {0, 1}` can map to
`quantile ν 0 = 0` or `quantile ν 1 = 0`, so global monotonicity requires `∀ x, cdf μ x ∈ Ioo 0 1`.
-/
noncomputable def monotoneTransport (μ ν : Measure ℝ) (x : ℝ) : ℝ :=
  quantile ν (cdf μ x)

@[fun_prop]
lemma measurable_monotoneTransport (μ ν : Measure ℝ) :
    Measurable (monotoneTransport μ ν) :=
  (measurable_quantile ν).comp (monotone_cdf μ).measurable

lemma monotoneOn_monotoneTransport (μ ν : Measure ℝ) :
    MonotoneOn (monotoneTransport μ ν) {x : ℝ | cdf μ x ∈ Ioo (0 : ℝ) 1} :=
  fun _ hx _ hy hxy ↦ monotoneOn_quantile ν hx hy (monotone_cdf μ hxy)

lemma monotone_monotoneTransport (μ ν : Measure ℝ) (hμ : ∀ x, cdf μ x ∈ Ioo (0 : ℝ) 1) :
    Monotone (monotoneTransport μ ν) := fun x y hxy ↦
  monotoneOn_monotoneTransport μ ν (hμ x) (hμ y) hxy

/-- For any atomless probability measure `μ` with strictly interior CDF `cdf μ x ∈ (0, 1)`
everywhere, `monotoneTransport μ ν` is left-continuous everywhere on `ℝ`. -/
theorem continuousWithinAt_Iic_monotoneTransport (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hμ : ∀ x, cdf μ x ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    ContinuousWithinAt (monotoneTransport μ ν) (Iic x) x := by
  have hcont_cdf : Continuous (cdf μ) := continuous_cdf μ
  have hmap_Iic : Set.MapsTo (cdf μ) (Iic x) (Iic (cdf μ x)) :=
    fun _ hy ↦ monotone_cdf μ hy
  exact (continuousWithinAt_Iic_quantile ν (hμ x)).comp
    hcont_cdf.continuousAt.continuousWithinAt hmap_Iic

/-- For any atomless probability measure `μ` and any probability measure `ν` on `ℝ`,
`monotoneTransport μ ν` pushes `μ` forward to `ν`. -/
theorem map_monotoneTransport (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    [IsProbabilityMeasure ν] :
    μ.map (monotoneTransport μ ν) = ν := by
  change μ.map (quantile ν ∘ cdf μ) = ν
  rw [← Measure.map_map (measurable_quantile ν) (continuous_cdf μ).measurable,
    map_cdf_eq_uniform01 μ, map_quantile_uniform01 ν]

/-! ### Couplings, Hoeffding–Tonelli Identity, and 1D Wasserstein-2 Distance -/

/-- `π : Measure (ℝ × ℝ)` is a coupling of `μ` and `ν` if its marginals are `μ` and `ν`. -/
def IsCoupling (μ ν : Measure ℝ) (π : Measure (ℝ × ℝ)) : Prop :=
  π.map Prod.fst = μ ∧ π.map Prod.snd = ν

lemma IsCoupling.isProbabilityMeasure {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    {π : Measure (ℝ × ℝ)} (hπ : IsCoupling μ ν π) :
    IsProbabilityMeasure π := by
  constructor
  have h1 : π.map Prod.fst Set.univ = 1 := by rw [hπ.1, measure_univ]
  rwa [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at h1

lemma isCoupling_prod (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsCoupling μ ν (μ.prod ν) :=
  ⟨by simp [Measure.map_fst_prod], by simp [Measure.map_snd_prod]⟩

lemma isCoupling_map_graph (μ : Measure ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    IsCoupling μ (μ.map f) (μ.map fun x ↦ (x, f x)) := by
  have hpair : Measurable (fun x : ℝ ↦ (x, f x)) := by fun_prop
  constructor
  · rw [Measure.map_map measurable_fst hpair]
    exact Measure.map_id
  · rw [Measure.map_map measurable_snd hpair]
    rfl

/-- Comonotone (quantile) coupling `(quantile μ U, quantile ν U)` for `U ~ uniform01`. -/
noncomputable def quantileCoupling (μ ν : Measure ℝ) : Measure (ℝ × ℝ) :=
  uniform01.map fun u ↦ (quantile μ u, quantile ν u)

lemma isCoupling_quantileCoupling (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    IsCoupling μ ν (quantileCoupling μ ν) := by
  constructor
  · rw [quantileCoupling, Measure.map_map measurable_fst
      ((measurable_quantile μ).prodMk (measurable_quantile ν))]
    exact map_quantile_uniform01 μ
  · rw [quantileCoupling, Measure.map_map measurable_snd
      ((measurable_quantile μ).prodMk (measurable_quantile ν))]
    exact map_quantile_uniform01 ν

/-- Extended quadratic Wasserstein distance squared `W₂²(μ, ν)` in `ℝ≥0∞`. -/
noncomputable def eWassersteinSq (μ ν : Measure ℝ) : ℝ≥0∞ :=
  ⨅ (π : Measure (ℝ × ℝ)) (_ : IsCoupling μ ν π),
    ∫⁻ p, ENNReal.ofReal ((p.1 - p.2) ^ 2) ∂π

/-- Real-valued quadratic Wasserstein distance squared `W₂²(μ, ν)`. -/
noncomputable def wassersteinSq (μ ν : Measure ℝ) : ℝ :=
  (eWassersteinSq μ ν).toReal

lemma wassersteinSq_nonneg (μ ν : Measure ℝ) : 0 ≤ wassersteinSq μ ν :=
  ENNReal.toReal_nonneg

lemma eWassersteinSq_le (μ ν : Measure ℝ) {π : Measure (ℝ × ℝ)} (hπ : IsCoupling μ ν π) :
    eWassersteinSq μ ν ≤ ∫⁻ p, ENNReal.ofReal ((p.1 - p.2) ^ 2) ∂π :=
  iInf₂_le π hπ

@[simp]
lemma eWassersteinSq_self (μ : Measure ℝ) : eWassersteinSq μ μ = 0 := by
  refine le_antisymm ?_ zero_le
  have hcoupl : IsCoupling μ μ (μ.map fun x ↦ (x, x)) := by
    simpa using isCoupling_map_graph μ measurable_id
  refine (eWassersteinSq_le μ μ hcoupl).trans_eq ?_
  rw [lintegral_map (by fun_prop) (by fun_prop)]
  simp

@[simp]
lemma wassersteinSq_self (μ : Measure ℝ) : wassersteinSq μ μ = 0 := by
  simp [wassersteinSq]

/-- Triangle integral identity: for `a ≤ b`,
`∫⁻_{(s, t)} 1_{a ≤ s < t < b} ds dt = ofReal ((b - a)² / 2)`. -/
private lemma lintegral_triangle_of_le {a b : ℝ} (hab : a ≤ b) :
    ∫⁻ q : ℝ × ℝ,
      (if q.1 < q.2 ∧ a ≤ q.1 ∧ q.2 < b then (1 : ℝ≥0∞) else 0) ∂(volume.prod volume) =
      ENNReal.ofReal ((b - a) ^ 2 / 2) := by
  have hmeas : Measurable (fun q : ℝ × ℝ ↦
      if q.1 < q.2 ∧ a ≤ q.1 ∧ q.2 < b then (1 : ℝ≥0∞) else 0) := by
    have hs : MeasurableSet {q : ℝ × ℝ | q.1 < q.2 ∧ a ≤ q.1 ∧ q.2 < b} :=
      (measurableSet_lt measurable_fst measurable_snd).inter
        ((measurableSet_le measurable_const measurable_fst).inter
          (measurableSet_lt measurable_snd measurable_const))
    exact Measurable.ite hs measurable_const measurable_const
  rw [lintegral_prod _ hmeas.aemeasurable]
  have hinner : ∀ s : ℝ,
      ∫⁻ t : ℝ, (if s < t ∧ a ≤ s ∧ t < b then (1 : ℝ≥0∞) else 0) =
        (Ico a b).indicator (fun s ↦ ENNReal.ofReal (b - s)) s := by
    intro s
    by_cases hs : s ∈ Ico a b
    · have heq : (fun t : ℝ ↦ if s < t ∧ a ≤ s ∧ t < b then (1 : ℝ≥0∞) else 0) =
          (Ioo s b).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext t
        by_cases ht : s < t ∧ t < b <;> simp [hs.1, ht]
      rw [heq, lintegral_indicator measurableSet_Ioo, setLIntegral_one, Real.volume_Ioo,
        Set.indicator_of_mem hs]
    · have hzero : ∀ t : ℝ, (if s < t ∧ a ≤ s ∧ t < b then (1 : ℝ≥0∞) else 0) = 0 := by
        intro t
        simp only [ite_eq_right_iff, one_ne_zero, imp_false, not_and, not_lt]
        intro hst has
        have hsb : b ≤ s := not_lt.mp fun hlt ↦ hs ⟨has, hlt⟩
        linarith
      simp_rw [hzero]
      rw [lintegral_zero, Set.indicator_of_notMem hs]
  simp_rw [hinner]
  rw [lintegral_indicator measurableSet_Ico]
  have hcont : ContinuousOn (fun s : ℝ ↦ b - s) (Icc a b) := by fun_prop
  have hint : IntegrableOn (fun s : ℝ ↦ b - s) (Ico a b) volume :=
    (hcont.integrableOn_Icc).mono_set Ico_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ico fun s hs ↦ sub_nonneg.mpr hs.2.le)]
  rw [Measure.restrict_congr_set Ico_ae_eq_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_sub intervalIntegrable_const
      ((by fun_prop : Continuous fun x : ℝ ↦ x).intervalIntegrable a b),
    intervalIntegral.integral_const, smul_eq_mul, integral_id]
  congr 1
  ring

/-- Pointwise nonnegative identity for `(x - y)²` via two triangle integrals over `ℝ × ℝ`. -/
private lemma ofReal_sq_sub_eq_double_lintegral (x y : ℝ) :
    ENNReal.ofReal ((x - y) ^ 2) =
      2 * (∫⁻ q : ℝ × ℝ,
            (if q.1 < q.2 ∧ x ≤ q.1 ∧ q.2 < y then (1 : ℝ≥0∞) else 0) ∂(volume.prod volume) +
          ∫⁻ q : ℝ × ℝ,
            (if q.2 < q.1 ∧ y ≤ q.2 ∧ q.1 < x then (1 : ℝ≥0∞) else 0) ∂(volume.prod volume)) := by
  have hswap :
      ∫⁻ q : ℝ × ℝ,
        (if q.2 < q.1 ∧ y ≤ q.2 ∧ q.1 < x then (1 : ℝ≥0∞) else 0) ∂(volume.prod volume) =
      ∫⁻ q : ℝ × ℝ,
        (if q.1 < q.2 ∧ y ≤ q.1 ∧ q.2 < x then (1 : ℝ≥0∞) else 0) ∂(volume.prod volume) := by
    have hm : Measurable (fun q : ℝ × ℝ ↦
        if q.2 < q.1 ∧ y ≤ q.2 ∧ q.1 < x then (1 : ℝ≥0∞) else 0) := by
      have hs : MeasurableSet {q : ℝ × ℝ | q.2 < q.1 ∧ y ≤ q.2 ∧ q.1 < x} :=
        (measurableSet_lt measurable_snd measurable_fst).inter
          ((measurableSet_le measurable_const measurable_snd).inter
            (measurableSet_lt measurable_fst measurable_const))
      exact Measurable.ite hs measurable_const measurable_const
    conv_lhs => rw [← Measure.prod_swap]
    rw [lintegral_map hm measurable_swap]
    rfl
  rw [hswap]
  rcases le_total x y with hxy | hyx
  · have hzero :
        ∫⁻ q : ℝ × ℝ,
          (if q.1 < q.2 ∧ y ≤ q.1 ∧ q.2 < x then (1 : ℝ≥0∞) else 0) ∂(volume.prod volume) = 0 := by
      have h0 : ∀ q : ℝ × ℝ,
          (if q.1 < q.2 ∧ y ≤ q.1 ∧ q.2 < x then (1 : ℝ≥0∞) else 0) = 0 := by
        intro q
        simp only [ite_eq_right_iff, one_ne_zero, imp_false, not_and, not_lt]
        intro h1 h2; linarith
      simp_rw [h0]
      exact lintegral_zero
    rw [lintegral_triangle_of_le hxy, hzero, add_zero, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring
  · have hzero :
        ∫⁻ q : ℝ × ℝ,
          (if q.1 < q.2 ∧ x ≤ q.1 ∧ q.2 < y then (1 : ℝ≥0∞) else 0) ∂(volume.prod volume) = 0 := by
      have h0 : ∀ q : ℝ × ℝ,
          (if q.1 < q.2 ∧ x ≤ q.1 ∧ q.2 < y then (1 : ℝ≥0∞) else 0) = 0 := by
        intro q
        simp only [ite_eq_right_iff, one_ne_zero, imp_false, not_and, not_lt]
        intro h1 h2; linarith
      simp_rw [h0]
      exact lintegral_zero
    rw [hzero, zero_add, lintegral_triangle_of_le hyx, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring

/-- **Hoeffding–Tonelli identity** in `ℝ≥0∞`: for any finite (or s-finite) measure `π` on `ℝ × ℝ`,
`∫⁻ (x - y)² dπ` splits into two nonnegative tail-disagreement integrals over `ℝ × ℝ`. -/
lemma lintegral_sq_sub_eq_double_lintegral (π : Measure (ℝ × ℝ)) [SFinite π] :
    ∫⁻ p, ENNReal.ofReal ((p.1 - p.2) ^ 2) ∂π =
      2 * (∫⁻ q : ℝ × ℝ,
            (if q.1 < q.2 then π {p : ℝ × ℝ | p.1 ≤ q.1 ∧ q.2 < p.2} else 0)
              ∂(volume.prod volume) +
          ∫⁻ q : ℝ × ℝ,
            (if q.2 < q.1 then π {p : ℝ × ℝ | p.2 ≤ q.2 ∧ q.1 < p.1} else 0)
              ∂(volume.prod volume)) := by
  simp_rw [ofReal_sq_sub_eq_double_lintegral]
  rw [lintegral_const_mul' _ _ (by simp)]
  congr 1
  have hm1 : Measurable (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦
      if z.2.1 < z.2.2 ∧ z.1.1 ≤ z.2.1 ∧ z.2.2 < z.1.2 then (1 : ℝ≥0∞) else 0) := by
    have hs : MeasurableSet {z : (ℝ × ℝ) × (ℝ × ℝ) |
        z.2.1 < z.2.2 ∧ z.1.1 ≤ z.2.1 ∧ z.2.2 < z.1.2} :=
      (measurableSet_lt (measurable_fst.comp measurable_snd)
          (measurable_snd.comp measurable_snd)).inter
        ((measurableSet_le (measurable_fst.comp measurable_fst)
            (measurable_fst.comp measurable_snd)).inter
          (measurableSet_lt (measurable_snd.comp measurable_snd)
            (measurable_snd.comp measurable_fst)))
    exact Measurable.ite hs measurable_const measurable_const
  have hm2 : Measurable (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦
      if z.2.2 < z.2.1 ∧ z.1.2 ≤ z.2.2 ∧ z.2.1 < z.1.1 then (1 : ℝ≥0∞) else 0) := by
    have hs : MeasurableSet {z : (ℝ × ℝ) × (ℝ × ℝ) |
        z.2.2 < z.2.1 ∧ z.1.2 ≤ z.2.2 ∧ z.2.1 < z.1.1} :=
      (measurableSet_lt (measurable_snd.comp measurable_snd)
          (measurable_fst.comp measurable_snd)).inter
        ((measurableSet_le (measurable_snd.comp measurable_fst)
            (measurable_snd.comp measurable_snd)).inter
          (measurableSet_lt (measurable_fst.comp measurable_snd)
            (measurable_fst.comp measurable_fst)))
    exact Measurable.ite hs measurable_const measurable_const
  rw [lintegral_add_left (hm1.lintegral_prod_right' (ν := volume.prod volume))]
  congr 1
  · rw [lintegral_lintegral_swap hm1.aemeasurable]
    refine lintegral_congr fun q ↦ ?_
    by_cases hq : q.1 < q.2
    · simp only [hq, true_and, ↓reduceIte]
      have hs : MeasurableSet {p : ℝ × ℝ | p.1 ≤ q.1 ∧ q.2 < p.2} :=
        (measurableSet_le measurable_fst measurable_const).inter
          (measurableSet_lt measurable_const measurable_snd)
      rw [← setLIntegral_one, ← lintegral_indicator hs]
      refine lintegral_congr fun p ↦ ?_
      by_cases hp : p.1 ≤ q.1 ∧ q.2 < p.2 <;> simp [hp]
    · simp [hq]
  · rw [lintegral_lintegral_swap hm2.aemeasurable]
    refine lintegral_congr fun q ↦ ?_
    by_cases hq : q.2 < q.1
    · simp only [hq, true_and, ↓reduceIte]
      have hs : MeasurableSet {p : ℝ × ℝ | p.2 ≤ q.2 ∧ q.1 < p.1} :=
        (measurableSet_le measurable_snd measurable_const).inter
          (measurableSet_lt measurable_const measurable_fst)
      rw [← setLIntegral_one, ← lintegral_indicator hs]
      refine lintegral_congr fun p ↦ ?_
      by_cases hp : p.2 ≤ q.2 ∧ q.1 < p.1 <;> simp [hp]
    · simp [hq]

/-- Fréchet–Hoeffding lower bound on tail disagreement probability for any coupling `π`. -/
private lemma frechetHoeffding_fst_le_snd_gt {μ ν : Measure ℝ} {π : Measure (ℝ × ℝ)}
    (hπ : IsCoupling μ ν π) (s t : ℝ) :
    μ (Iic s) - ν (Iic t) ≤ π {p : ℝ × ℝ | p.1 ≤ s ∧ t < p.2} := by
  rw [tsub_le_iff_right]
  have hsub : Prod.fst ⁻¹' Iic s ⊆ {p : ℝ × ℝ | p.1 ≤ s ∧ t < p.2} ∪ Prod.snd ⁻¹' Iic t := by
    intro p hp
    rcases le_or_gt p.2 t with hpt | hpt
    · exact Or.inr hpt
    · exact Or.inl ⟨hp, hpt⟩
  calc
    μ (Iic s) = π (Prod.fst ⁻¹' Iic s) := by
      rw [← hπ.1, Measure.map_apply measurable_fst measurableSet_Iic]
    _ ≤ π ({p : ℝ × ℝ | p.1 ≤ s ∧ t < p.2} ∪ Prod.snd ⁻¹' Iic t) := measure_mono hsub
    _ ≤ π {p : ℝ × ℝ | p.1 ≤ s ∧ t < p.2} + π (Prod.snd ⁻¹' Iic t) := measure_union_le _ _
    _ = π {p : ℝ × ℝ | p.1 ≤ s ∧ t < p.2} + ν (Iic t) := by
      rw [← hπ.2, Measure.map_apply measurable_snd measurableSet_Iic]

/-- Symmetric Fréchet–Hoeffding lower bound for any coupling `π`. -/
private lemma frechetHoeffding_snd_le_fst_gt {μ ν : Measure ℝ} {π : Measure (ℝ × ℝ)}
    (hπ : IsCoupling μ ν π) (s t : ℝ) :
    ν (Iic t) - μ (Iic s) ≤ π {p : ℝ × ℝ | p.2 ≤ t ∧ s < p.1} := by
  rw [tsub_le_iff_right]
  have hsub : Prod.snd ⁻¹' Iic t ⊆ {p : ℝ × ℝ | p.2 ≤ t ∧ s < p.1} ∪ Prod.fst ⁻¹' Iic s := by
    intro p hp
    rcases le_or_gt p.1 s with hps | hps
    · exact Or.inr hps
    · exact Or.inl ⟨hp, hps⟩
  calc
    ν (Iic t) = π (Prod.snd ⁻¹' Iic t) := by
      rw [← hπ.2, Measure.map_apply measurable_snd measurableSet_Iic]
    _ ≤ π ({p : ℝ × ℝ | p.2 ≤ t ∧ s < p.1} ∪ Prod.fst ⁻¹' Iic s) := measure_mono hsub
    _ ≤ π {p : ℝ × ℝ | p.2 ≤ t ∧ s < p.1} + π (Prod.fst ⁻¹' Iic s) := measure_union_le _ _
    _ = π {p : ℝ × ℝ | p.2 ≤ t ∧ s < p.1} + μ (Iic s) := by
      rw [← hπ.1, Measure.map_apply measurable_fst measurableSet_Iic]

/-- Exact Fréchet–Hoeffding equality for the comonotone `quantileCoupling μ ν`. -/
private lemma quantileCoupling_fst_le_snd_gt (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (s t : ℝ) :
    quantileCoupling μ ν {p : ℝ × ℝ | p.1 ≤ s ∧ t < p.2} = μ (Iic s) - ν (Iic t) := by
  have hs : MeasurableSet {p : ℝ × ℝ | p.1 ≤ s ∧ t < p.2} :=
    (measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_lt measurable_const measurable_snd)
  have hpair : Measurable (fun u : ℝ ↦ (quantile μ u, quantile ν u)) :=
    (measurable_quantile μ).prodMk (measurable_quantile ν)
  rw [quantileCoupling, Measure.map_apply hpair hs, uniform01,
    Measure.restrict_apply (hpair hs)]
  have heq : (fun u ↦ (quantile μ u, quantile ν u)) ⁻¹' {p : ℝ × ℝ | p.1 ≤ s ∧ t < p.2} ∩ Ioo 0 1 =
      {u : ℝ | u ≤ cdf μ s ∧ cdf ν t < u} ∩ Ioo 0 1 := by
    ext u
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨h1, h2⟩, hu⟩
      exact ⟨⟨(quantile_le_iff_le_cdf μ hu s).mp h1, (lt_quantile_iff_cdf_lt ν hu t).mp h2⟩, hu⟩
    · rintro ⟨⟨h1, h2⟩, hu⟩
      exact ⟨⟨(quantile_le_iff_le_cdf μ hu s).mpr h1, (lt_quantile_iff_cdf_lt ν hu t).mpr h2⟩, hu⟩
  have hms : MeasurableSet {u : ℝ | u ≤ cdf μ s ∧ cdf ν t < u} :=
    measurableSet_Iic.inter measurableSet_Ioi
  rw [heq, ← Measure.restrict_apply hms, ← uniform01,
    uniform01_Ioc_diff (cdf_nonneg μ s) (cdf_le_one μ s) (cdf_nonneg ν t) (cdf_le_one ν t),
    ofReal_cdf μ s, ofReal_cdf ν t]

private lemma quantileCoupling_snd_le_fst_gt (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (s t : ℝ) :
    quantileCoupling μ ν {p : ℝ × ℝ | p.2 ≤ t ∧ s < p.1} = ν (Iic t) - μ (Iic s) := by
  have hs : MeasurableSet {p : ℝ × ℝ | p.2 ≤ t ∧ s < p.1} :=
    (measurableSet_le measurable_snd measurable_const).inter
      (measurableSet_lt measurable_const measurable_fst)
  have hpair : Measurable (fun u : ℝ ↦ (quantile μ u, quantile ν u)) :=
    (measurable_quantile μ).prodMk (measurable_quantile ν)
  rw [quantileCoupling, Measure.map_apply hpair hs, uniform01,
    Measure.restrict_apply (hpair hs)]
  have heq : (fun u ↦ (quantile μ u, quantile ν u)) ⁻¹' {p : ℝ × ℝ | p.2 ≤ t ∧ s < p.1} ∩ Ioo 0 1 =
      {u : ℝ | u ≤ cdf ν t ∧ cdf μ s < u} ∩ Ioo 0 1 := by
    ext u
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨h1, h2⟩, hu⟩
      exact ⟨⟨(quantile_le_iff_le_cdf ν hu t).mp h1, (lt_quantile_iff_cdf_lt μ hu s).mp h2⟩, hu⟩
    · rintro ⟨⟨h1, h2⟩, hu⟩
      exact ⟨⟨(quantile_le_iff_le_cdf ν hu t).mpr h1, (lt_quantile_iff_cdf_lt μ hu s).mpr h2⟩, hu⟩
  have hms : MeasurableSet {u : ℝ | u ≤ cdf ν t ∧ cdf μ s < u} :=
    measurableSet_Iic.inter measurableSet_Ioi
  rw [heq, ← Measure.restrict_apply hms, ← uniform01,
    uniform01_Ioc_diff (cdf_nonneg ν t) (cdf_le_one ν t) (cdf_nonneg μ s) (cdf_le_one μ s),
    ofReal_cdf ν t, ofReal_cdf μ s]

/-- **1D Optimal Transport (Quantile Coupling Optimality):** for any probability measures `μ, ν`
on `ℝ` and any coupling `π` of `μ` and `ν`, the quantile coupling minimizes `∫⁻ (x - y)² dπ`. -/
theorem lintegral_sq_sub_quantileCoupling_le (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {π : Measure (ℝ × ℝ)} (hπ : IsCoupling μ ν π) :
    ∫⁻ u, ENNReal.ofReal ((quantile μ u - quantile ν u) ^ 2) ∂uniform01 ≤
      ∫⁻ p, ENNReal.ofReal ((p.1 - p.2) ^ 2) ∂π := by
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have : IsProbabilityMeasure (quantileCoupling μ ν) :=
    (isCoupling_quantileCoupling μ ν).isProbabilityMeasure
  have hq_eq : ∫⁻ u, ENNReal.ofReal ((quantile μ u - quantile ν u) ^ 2) ∂uniform01 =
      ∫⁻ p, ENNReal.ofReal ((p.1 - p.2) ^ 2) ∂(quantileCoupling μ ν) := by
    rw [quantileCoupling, lintegral_map (by fun_prop)
      ((measurable_quantile μ).prodMk (measurable_quantile ν))]
  rw [hq_eq, lintegral_sq_sub_eq_double_lintegral (quantileCoupling μ ν),
    lintegral_sq_sub_eq_double_lintegral π]
  gcongr with q q
  · split_ifs with hq
    · rw [quantileCoupling_fst_le_snd_gt μ ν q.1 q.2]
      exact frechetHoeffding_fst_le_snd_gt hπ q.1 q.2
    · exact le_rfl
  · split_ifs with hq
    · rw [quantileCoupling_snd_le_fst_gt μ ν q.1 q.2]
      exact frechetHoeffding_snd_le_fst_gt hπ q.1 q.2
    · exact le_rfl

/-- **Exact 1D Wasserstein-2 formula:**
`eWassersteinSq μ ν = ∫⁻ u in (0, 1), ofReal ((quantile μ u - quantile ν u)²)`. -/
theorem eWassersteinSq_eq_quantile (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    eWassersteinSq μ ν =
      ∫⁻ u, ENNReal.ofReal ((quantile μ u - quantile ν u) ^ 2) ∂uniform01 := by
  apply le_antisymm
  · refine (eWassersteinSq_le μ ν (isCoupling_quantileCoupling μ ν)).trans_eq ?_
    rw [quantileCoupling, lintegral_map (by fun_prop)
      ((measurable_quantile μ).prodMk (measurable_quantile ν))]
  · exact le_iInf₂ fun _ hπ ↦ lintegral_sq_sub_quantileCoupling_le μ ν hπ

/-- **Definiteness of 1D Wasserstein-2 Distance:** for any Borel probability measures `μ, ν` on `ℝ`
(with no moment assumptions), `eWassersteinSq μ ν = 0 ↔ μ = ν`. -/
theorem eWassersteinSq_eq_zero_iff (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    eWassersteinSq μ ν = 0 ↔ μ = ν := by
  constructor
  · intro h0
    rw [eWassersteinSq_eq_quantile μ ν] at h0
    have hm : Measurable fun u : ℝ ↦ ENNReal.ofReal ((quantile μ u - quantile ν u) ^ 2) :=
      ENNReal.measurable_ofReal.comp
        (((measurable_quantile μ).sub (measurable_quantile ν)).pow_const 2)
    have hae : (fun u : ℝ ↦ ENNReal.ofReal ((quantile μ u - quantile ν u) ^ 2)) =ᵐ[uniform01] 0 :=
      (lintegral_eq_zero_iff hm).mp h0
    have hae_eq : quantile μ =ᵐ[uniform01] quantile ν := by
      filter_upwards [hae] with u hu
      have hle : (quantile μ u - quantile ν u) ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.mp hu
      have hsq : (quantile μ u - quantile ν u) ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    rw [← map_quantile_uniform01 μ, ← map_quantile_uniform01 ν]
    exact Measure.map_congr hae_eq
  · rintro rfl
    exact eWassersteinSq_self μ

/-! ### Monge Attainment by `monotoneTransport` and Hardy–Littlewood Inequality -/

/-- For atomless `μ`, the graph coupling of `monotoneTransport μ ν` achieves the exact
Fréchet–Hoeffding tail disagreement probability. -/
private lemma monotoneTransport_fst_le_snd_gt (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] [IsProbabilityMeasure ν] (s t : ℝ) :
    (μ.map fun x ↦ (x, monotoneTransport μ ν x)) {p : ℝ × ℝ | p.1 ≤ s ∧ t < p.2} =
      μ (Iic s) - ν (Iic t) := by
  have hs : MeasurableSet {p : ℝ × ℝ | p.1 ≤ s ∧ t < p.2} :=
    (measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_lt measurable_const measurable_snd)
  have hmap : Measurable (fun x : ℝ ↦ (x, monotoneTransport μ ν x)) :=
    measurable_id.prodMk (measurable_monotoneTransport μ ν)
  rw [Measure.map_apply hmap hs]
  have hae : (fun x : ℝ ↦ (x, monotoneTransport μ ν x)) ⁻¹' {p : ℝ × ℝ | p.1 ≤ s ∧ t < p.2} =ᵐ[μ]
      (Iic s \ (cdf μ ⁻¹' Iic (cdf ν t)) : Set ℝ) := by
    filter_upwards [ae_cdf_mem_Ioo μ] with x hx
    simp only [mem_preimage, mem_ofPred_eq, Set.mem_sdiff, mem_Iic, not_le]
    exact and_congr_right fun _ ↦ lt_quantile_iff_cdf_lt ν hx t
  rw [measure_congr hae]
  have hB_meas : MeasurableSet (cdf μ ⁻¹' Iic (cdf ν t)) :=
    (continuous_cdf μ).measurable measurableSet_Iic
  rcases le_or_gt (cdf μ s) (cdf ν t) with hle | hlt
  · have hsub : Iic s ⊆ cdf μ ⁻¹' Iic (cdf ν t) := fun x hx ↦
      (monotone_cdf μ hx).trans hle
    rw [sdiff_eq_empty.mpr hsub, measure_empty, eq_comm, tsub_eq_zero_iff_le,
      ← ofReal_cdf μ s, ← ofReal_cdf ν t]
    exact ENNReal.ofReal_le_ofReal hle
  · have hsub : cdf μ ⁻¹' Iic (cdf ν t) ⊆ Iic s := by
      intro x hx
      by_contra hnot
      have hsx : s < x := lt_of_not_ge hnot
      exact not_lt_of_ge (hx.trans' (monotone_cdf μ hsx.le)) hlt
    rw [measure_sdiff hsub hB_meas.nullMeasurableSet (measure_ne_top _ _),
      measure_preimage_cdf_Iic μ (cdf_nonneg ν t) (cdf_le_one ν t), ofReal_cdf ν t]

private lemma monotoneTransport_snd_le_fst_gt (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] [IsProbabilityMeasure ν] (s t : ℝ) :
    (μ.map fun x ↦ (x, monotoneTransport μ ν x)) {p : ℝ × ℝ | p.2 ≤ t ∧ s < p.1} =
      ν (Iic t) - μ (Iic s) := by
  have hs : MeasurableSet {p : ℝ × ℝ | p.2 ≤ t ∧ s < p.1} :=
    (measurableSet_le measurable_snd measurable_const).inter
      (measurableSet_lt measurable_const measurable_fst)
  have hmap : Measurable (fun x : ℝ ↦ (x, monotoneTransport μ ν x)) :=
    measurable_id.prodMk (measurable_monotoneTransport μ ν)
  rw [Measure.map_apply hmap hs]
  have hae : (fun x : ℝ ↦ (x, monotoneTransport μ ν x)) ⁻¹' {p : ℝ × ℝ | p.2 ≤ t ∧ s < p.1} =ᵐ[μ]
      ((cdf μ ⁻¹' Iic (cdf ν t)) \ Iic s : Set ℝ) := by
    filter_upwards [ae_cdf_mem_Ioo μ] with x hx
    simp only [mem_preimage, mem_ofPred_eq, Set.mem_sdiff, mem_Iic, not_le]
    exact and_congr_left fun _ ↦ quantile_le_iff_le_cdf ν hx t
  rw [measure_congr hae]
  rcases le_or_gt (cdf ν t) (cdf μ s) with hle | hlt
  · have hsub : (cdf μ ⁻¹' Iic (cdf ν t)) \ Iic s ⊆ (cdf μ ⁻¹' Iic (cdf μ s)) \ Iic s :=
      sdiff_subset_sdiff_left fun x hx ↦ hx.trans hle
    have hAs : Iic s ⊆ cdf μ ⁻¹' Iic (cdf μ s) := fun x hx ↦ monotone_cdf μ hx
    have hzero : μ ((cdf μ ⁻¹' Iic (cdf μ s)) \ Iic s) = 0 := by
      rw [measure_sdiff hAs measurableSet_Iic.nullMeasurableSet (measure_ne_top _ _),
        measure_preimage_cdf_Iic μ (cdf_nonneg μ s) (cdf_le_one μ s), ofReal_cdf μ s, tsub_self]
    have hm0 : μ ((cdf μ ⁻¹' Iic (cdf ν t)) \ Iic s) = 0 :=
      le_antisymm ((measure_mono hsub).trans hzero.le) zero_le
    rw [hm0, eq_comm, tsub_eq_zero_iff_le, ← ofReal_cdf ν t, ← ofReal_cdf μ s]
    exact ENNReal.ofReal_le_ofReal hle
  · have hsub : Iic s ⊆ cdf μ ⁻¹' Iic (cdf ν t) := fun x hx ↦
      (monotone_cdf μ hx).trans hlt.le
    rw [measure_sdiff hsub measurableSet_Iic.nullMeasurableSet (measure_ne_top _ _),
      measure_preimage_cdf_Iic μ (cdf_nonneg ν t) (cdf_le_one ν t), ofReal_cdf ν t]

/-- **Brenier / Monge attainment in 1D:** for any atomless probability measure `μ` and any
probability measure `ν` on `ℝ`, `monotoneTransport μ ν` attains `eWassersteinSq μ ν`. -/
theorem eWassersteinSq_eq_monotoneTransport (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] [IsProbabilityMeasure ν] :
    eWassersteinSq μ ν =
      ∫⁻ x, ENNReal.ofReal ((monotoneTransport μ ν x - x) ^ 2) ∂μ := by
  set πT : Measure (ℝ × ℝ) := μ.map fun x ↦ (x, monotoneTransport μ ν x)
  have hpair : Measurable (fun x : ℝ ↦ (x, monotoneTransport μ ν x)) :=
    measurable_id.prodMk (measurable_monotoneTransport μ ν)
  have hcoupl : IsCoupling μ ν πT := by
    have h := isCoupling_map_graph μ (measurable_monotoneTransport μ ν)
    rwa [map_monotoneTransport μ ν] at h
  have : IsProbabilityMeasure πT := hcoupl.isProbabilityMeasure
  have : IsProbabilityMeasure (quantileCoupling μ ν) :=
    (isCoupling_quantileCoupling μ ν).isProbabilityMeasure
  have hpiT_eq : ∫⁻ x, ENNReal.ofReal ((monotoneTransport μ ν x - x) ^ 2) ∂μ =
      ∫⁻ p, ENNReal.ofReal ((p.1 - p.2) ^ 2) ∂πT := by
    rw [lintegral_map (by fun_prop) hpair]
    refine lintegral_congr fun x ↦ ?_
    congr 1; ring
  rw [hpiT_eq, eWassersteinSq_eq_quantile μ ν]
  have hq_eq : ∫⁻ u, ENNReal.ofReal ((quantile μ u - quantile ν u) ^ 2) ∂uniform01 =
      ∫⁻ p, ENNReal.ofReal ((p.1 - p.2) ^ 2) ∂(quantileCoupling μ ν) := by
    rw [quantileCoupling, lintegral_map (by fun_prop)
      ((measurable_quantile μ).prodMk (measurable_quantile ν))]
  rw [hq_eq, lintegral_sq_sub_eq_double_lintegral (quantileCoupling μ ν),
    lintegral_sq_sub_eq_double_lintegral πT]
  congr 1; congr 1
  · refine lintegral_congr fun q ↦ ?_
    split_ifs with hq
    · rw [quantileCoupling_fst_le_snd_gt μ ν q.1 q.2,
        monotoneTransport_fst_le_snd_gt μ ν q.1 q.2]
    · rfl
  · refine lintegral_congr fun q ↦ ?_
    split_ifs with hq
    · rw [quantileCoupling_snd_le_fst_gt μ ν q.1 q.2,
        monotoneTransport_snd_le_fst_gt μ ν q.1 q.2]
    · rfl

/-- **1D Monotone Rearrangement (extended-real form):** for any atomless probability measure `μ`
and measurable `f : ℝ → ℝ`, replacing `f` by its monotone rearrangement
`monotoneTransport μ (μ.map f)` preserves the law `μ.map f` and does not increase
`∫⁻ (f x - x)² dμ`. -/
theorem lintegral_sq_sub_monotoneTransport_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {f : ℝ → ℝ} (hf : Measurable f) :
    ∫⁻ x, ENNReal.ofReal ((monotoneTransport μ (μ.map f) x - x) ^ 2) ∂μ ≤
      ∫⁻ x, ENNReal.ofReal ((f x - x) ^ 2) ∂μ := by
  have : IsProbabilityMeasure (μ.map f) :=
    ⟨by simp [Measure.map_apply hf MeasurableSet.univ]⟩
  rw [← eWassersteinSq_eq_monotoneTransport μ (μ.map f)]
  refine (eWassersteinSq_le μ (μ.map f) (isCoupling_map_graph μ hf)).trans_eq ?_
  rw [lintegral_map (by fun_prop) (by fun_prop : Measurable fun x : ℝ ↦ (x, f x))]
  refine lintegral_congr fun x ↦ ?_
  congr 1; ring

lemma eWassersteinSq_lt_top {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) :
    eWassersteinSq μ ν < ⊤ := by
  refine lt_of_le_of_lt (eWassersteinSq_le μ ν (isCoupling_prod μ ν)) ?_
  have hint : Integrable (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2) (μ.prod ν) :=
    ((hμ.comp_fst ν).sub (hν.comp_snd μ)).integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)]
  exact ENNReal.ofReal_lt_top

lemma ofReal_wassersteinSq {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) :
    ENNReal.ofReal (wassersteinSq μ ν) = eWassersteinSq μ ν :=
  ENNReal.ofReal_toReal (eWassersteinSq_lt_top hμ hν).ne

/-- Definiteness of real-valued 1D Wasserstein-2 distance on `L²` probability measures:
`wassersteinSq μ ν = 0 ↔ μ = ν`. -/
theorem wassersteinSq_eq_zero_iff {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) :
    wassersteinSq μ ν = 0 ↔ μ = ν := by
  rw [← eWassersteinSq_eq_zero_iff μ ν, ← ofReal_wassersteinSq hμ hν, ENNReal.ofReal_eq_zero]
  exact ⟨fun h ↦ h.le, fun h ↦ le_antisymm h (wassersteinSq_nonneg μ ν)⟩

/-- Real-valued Brenier / Monge formula: for atomless `μ` and any probability measure `ν`,
`W₂²(μ, ν) = ∫ (monotoneTransport μ ν x - x)² dμ`. Following Mathlib's `ENNReal.toReal` / Bochner
convention, both sides equal `0` if `eWassersteinSq μ ν = ⊤`, and give the genuine finite quadratic
transport cost whenever `μ, ν ∈ L²` (see `eWassersteinSq_lt_top`). -/
theorem wassersteinSq_eq_integral_monotoneTransport (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] [IsProbabilityMeasure ν] :
    wassersteinSq μ ν = ∫ x, (monotoneTransport μ ν x - x) ^ 2 ∂μ := by
  rw [wassersteinSq, eWassersteinSq_eq_monotoneTransport μ ν,
    ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) (by fun_prop)]

/-- **1D Monotone Rearrangement (`L²` Bochner form):** for atomless `μ ∈ L²` and measurable
`f ∈ L²(μ)`, the monotone rearrangement `f* = monotoneTransport μ (μ.map f)` satisfies
`∫ (f* x - x)² dμ ≤ ∫ (f x - x)² dμ`. -/
theorem integral_sq_sub_monotoneTransport_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hμ : MemLp id 2 μ) {f : ℝ → ℝ} (hfm : Measurable f)
    (hf : MemLp f 2 μ) :
    ∫ x, (monotoneTransport μ (μ.map f) x - x) ^ 2 ∂μ ≤ ∫ x, (f x - x) ^ 2 ∂μ := by
  have hint_f : Integrable (fun x : ℝ ↦ (f x - x) ^ 2) μ := (hf.sub hμ).integrable_sq
  have hle := lintegral_sq_sub_monotoneTransport_le μ hfm
  rw [← ofReal_integral_eq_lintegral_ofReal hint_f (ae_of_all _ fun _ ↦ sq_nonneg _)] at hle
  have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _),
    ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) (by fun_prop)] at h1
  exact h1

/-- **Hardy–Littlewood Rearrangement Inequality (inner-product form):** for atomless `μ ∈ L²`
and measurable `f ∈ L²(μ)`,
`∫ x * f x dμ ≤ ∫ x * monotoneTransport μ (μ.map f) x dμ`. -/
theorem integral_mul_le_monotoneTransport (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hμ : MemLp id 2 μ) {f : ℝ → ℝ} (hfm : Measurable f)
    (hf : MemLp f 2 μ) :
    ∫ x, x * f x ∂μ ≤ ∫ x, x * monotoneTransport μ (μ.map f) x ∂μ := by
  set fstar := monotoneTransport μ (μ.map f)
  have : IsProbabilityMeasure (μ.map f) :=
    ⟨by simp [Measure.map_apply hfm MeasurableSet.univ]⟩
  have hmap_eq : μ.map fstar = μ.map f := map_monotoneTransport μ (μ.map f)
  have hf_map : MemLp id 2 (μ.map f) :=
    (memLp_map_measure_iff (by fun_prop) hfm.aemeasurable).mpr hf
  have hfstar : MemLp fstar 2 μ :=
    (memLp_map_measure_iff (g := id) (f := fstar) (by fun_prop)
      (measurable_monotoneTransport μ _).aemeasurable).mp (hmap_eq.symm ▸ hf_map)
  have hsq_eq : ∫ x, (fstar x) ^ 2 ∂μ = ∫ x, (f x) ^ 2 ∂μ := by
    have h1 : ∫ x, (fstar x) ^ 2 ∂μ = ∫ y, y ^ 2 ∂(μ.map fstar) :=
      (integral_map (f := fun y : ℝ ↦ y ^ 2)
        (measurable_monotoneTransport μ _).aemeasurable (by fun_prop)).symm
    have h2 : ∫ x, (f x) ^ 2 ∂μ = ∫ y, y ^ 2 ∂(μ.map f) :=
      (integral_map (f := fun y : ℝ ↦ y ^ 2) hfm.aemeasurable (by fun_prop)).symm
    rw [h1, h2, hmap_eq]
  have hle := integral_sq_sub_monotoneTransport_le μ hμ hfm hf
  have hexp_star : ∫ x, (fstar x - x) ^ 2 ∂μ =
      (∫ x, (fstar x) ^ 2 ∂μ) - 2 * (∫ x, x * fstar x ∂μ) + ∫ x, x ^ 2 ∂μ := by
    have h1 : Integrable (fun x : ℝ ↦ (fstar x) ^ 2) μ := hfstar.integrable_sq
    have h2 : Integrable (fun x : ℝ ↦ 2 * (x * fstar x)) μ :=
      (memLp_one_iff_integrable.mp (hμ.mul hfstar)).const_mul 2
    have h3 : Integrable (fun x : ℝ ↦ x ^ 2) μ := hμ.integrable_sq
    have h12 : Integrable (fun x : ℝ ↦ (fstar x) ^ 2 - 2 * (x * fstar x)) μ := h1.sub h2
    have heq : (fun x : ℝ ↦ (fstar x - x) ^ 2) =
        fun x ↦ (fstar x) ^ 2 - 2 * (x * fstar x) + x ^ 2 := by ext x; ring
    rw [heq, integral_add h12 h3, integral_sub h1 h2, integral_const_mul]
  have hexp_f : ∫ x, (f x - x) ^ 2 ∂μ =
      (∫ x, (f x) ^ 2 ∂μ) - 2 * (∫ x, x * f x ∂μ) + ∫ x, x ^ 2 ∂μ := by
    have h1 : Integrable (fun x : ℝ ↦ (f x) ^ 2) μ := hf.integrable_sq
    have h2 : Integrable (fun x : ℝ ↦ 2 * (x * f x)) μ :=
      (memLp_one_iff_integrable.mp (hμ.mul hf)).const_mul 2
    have h3 : Integrable (fun x : ℝ ↦ x ^ 2) μ := hμ.integrable_sq
    have h12 : Integrable (fun x : ℝ ↦ (f x) ^ 2 - 2 * (x * f x)) μ := h1.sub h2
    have heq : (fun x : ℝ ↦ (f x - x) ^ 2) =
        fun x ↦ (f x) ^ 2 - 2 * (x * f x) + x ^ 2 := by ext x; ring
    rw [heq, integral_add h12 h3, integral_sub h1 h2, integral_const_mul]
  change ∫ x, (fstar x - x) ^ 2 ∂μ ≤ ∫ x, (f x - x) ^ 2 ∂μ at hle
  rw [hexp_star, hexp_f, hsq_eq] at hle
  linarith

/-! ### Weak Convergence of Quantiles, Lower Semicontinuity, and Compactness in 1D -/

section WeakConvergenceAndCompactness

private lemma measure_singleton_eq_zero_of_continuousAt_cdf (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {x : ℝ} (hx : ContinuousAt (cdf μ) x) :
    μ {x} = 0 := by
  have hlr : Function.leftLim (cdf μ) x = Function.rightLim (cdf μ) x :=
    (monotone_cdf μ).continuousAt_iff_leftLim_eq_rightLim.mp hx
  have hright : Function.rightLim (cdf μ) x = cdf μ x :=
    (monotone_cdf μ).continuousWithinAt_Ioi_iff_rightLim_eq.mp
      (((cdf μ).right_continuous x).mono Ioi_subset_Ici_self)
  rw [← measure_cdf μ, StieltjesFunction.measure_singleton, hlr, hright, sub_self,
    ENNReal.ofReal_zero]

private lemma exists_mem_Ioo_continuousAt_cdf (μ : Measure ℝ) {a b : ℝ} (hab : a < b) :
    ∃ x ∈ Ioo a b, ContinuousAt (cdf μ) x := by
  set D : Set ℝ := {x : ℝ | ¬ ContinuousAt (cdf μ) x}
  have hD_zero : volume D = 0 := (monotone_cdf μ).countable_not_continuousAt.measure_zero volume
  have hpos : 0 < volume (Ioo a b \ D) := by
    rw [measure_sdiff_null hD_zero, Real.volume_Ioo, ENNReal.ofReal_pos]
    linarith
  obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero hpos.ne'
  exact ⟨x, hx.1, not_not.mp hx.2⟩

/-- Portmanteau convergence of CDFs along any filter at every continuity point (`ν {x} = 0`). -/
theorem tendsto_cdf_of_tendsto_probabilityMeasure {ι : Type*} {L : Filter ι}
    {νs : ι → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ} (hν : Tendsto νs L (𝓝 ν))
    {x : ℝ} (hx : (ν : Measure ℝ) {x} = 0) :
    Tendsto (fun i ↦ cdf (νs i : Measure ℝ) x) L (𝓝 (cdf (ν : Measure ℝ) x)) := by
  have hmeas : Tendsto (fun i ↦ (νs i : Measure ℝ) (Iic x)) L
      (𝓝 ((ν : Measure ℝ) (Iic x))) :=
    ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hν (by rwa [frontier_Iic])
  have htoReal : ∀ μ : ProbabilityMeasure ℝ,
      ((μ : Measure ℝ) (Iic x)).toReal = cdf (μ : Measure ℝ) x := by
    intro μ
    rw [← ofReal_cdf (μ : Measure ℝ) x, ENNReal.toReal_ofReal (cdf_nonneg _ _)]
  have ht := (ENNReal.tendsto_toReal (measure_ne_top (ν : Measure ℝ) (Iic x))).comp hmeas
  simpa only [Function.comp_def, htoReal] using ht

/-- **1D Skorokhod quantile convergence (pointwise):** if `νs → ν` weakly in `ProbabilityMeasure ℝ`
along any filter `L`, then `quantile (νs i) u → quantile ν u` at every continuity point
`u ∈ (0, 1)` of `quantile ν`. -/
theorem tendsto_quantile_of_tendsto_probabilityMeasure {ι : Type*} {L : Filter ι}
    {νs : ι → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ} (hν : Tendsto νs L (𝓝 ν))
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hcont : ContinuousAt (quantile (ν : Measure ℝ)) u) :
    Tendsto (fun i ↦ quantile (νs i : Measure ℝ) u) L (𝓝 (quantile (ν : Measure ℝ) u)) := by
  set q₀ := quantile (ν : Measure ℝ) u
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- Pick `u₁ < u < u₂` in `(0, 1)` where `quantile ν` stays within `ε / 2` of `q₀`
  have hball : ∀ᶠ v in 𝓝 u, v ∈ Ioo (0 : ℝ) 1 ∧ |quantile (ν : Measure ℝ) v - q₀| < ε / 2 :=
    Filter.Eventually.and (isOpen_Ioo.mem_nhds hu)
      (Metric.tendsto_nhds.mp hcont.tendsto (ε / 2) (half_pos hε))
  rcases Metric.eventually_nhds_iff.mp hball with ⟨δ, hδ, hδ_prop⟩
  set u₁ := u - δ / 2
  set u₂ := u + δ / 2
  have hu₁ : u₁ ∈ Ioo (0 : ℝ) 1 ∧ |quantile (ν : Measure ℝ) u₁ - q₀| < ε / 2 := by
    refine hδ_prop ?_
    rw [Real.dist_eq, show u₁ - u = -(δ / 2) by ring, abs_neg, abs_of_pos (half_pos hδ)]
    linarith
  have hu₂ : u₂ ∈ Ioo (0 : ℝ) 1 ∧ |quantile (ν : Measure ℝ) u₂ - q₀| < ε / 2 := by
    refine hδ_prop ?_
    rw [Real.dist_eq, show u₂ - u = δ / 2 by ring, abs_of_pos (half_pos hδ)]
    linarith
  -- Upper bound: pick a continuity point `x₂ ∈ (q₀ + ε/2, q₀ + ε)` of `cdf ν`
  obtain ⟨x₂, hx₂_mem, hx₂_cont⟩ := exists_mem_Ioo_continuousAt_cdf (ν : Measure ℝ)
    (a := q₀ + ε / 2) (b := q₀ + ε) (by linarith)
  have hu_lt_cdf₂ : u < cdf (ν : Measure ℝ) x₂ := by
    have hq₂ : quantile (ν : Measure ℝ) u₂ ≤ x₂ := by
      have := (abs_lt.mp hu₂.2).2
      linarith [hx₂_mem.1]
    have hu₂_le : u₂ ≤ cdf (ν : Measure ℝ) x₂ :=
      (quantile_le_iff_le_cdf (ν : Measure ℝ) hu₂.1 x₂).mp hq₂
    dsimp only [u₂] at hu₂_le
    linarith
  have hev_upper : ∀ᶠ i in L, quantile (νs i : Measure ℝ) u < q₀ + ε := by
    have hcdf₂ := tendsto_cdf_of_tendsto_probabilityMeasure hν
      (measure_singleton_eq_zero_of_continuousAt_cdf (ν : Measure ℝ) hx₂_cont)
    filter_upwards [hcdf₂.eventually (Ioi_mem_nhds hu_lt_cdf₂)] with i hi
    have hle : quantile (νs i : Measure ℝ) u ≤ x₂ :=
      (quantile_le_iff_le_cdf (νs i : Measure ℝ) hu x₂).mpr hi.le
    exact lt_of_le_of_lt hle hx₂_mem.2
  -- Lower bound: pick a continuity point `x₁ ∈ (q₀ - ε, q₀ - ε/2)` of `cdf ν`
  obtain ⟨x₁, hx₁_mem, hx₁_cont⟩ := exists_mem_Ioo_continuousAt_cdf (ν : Measure ℝ)
    (a := q₀ - ε) (b := q₀ - ε / 2) (by linarith)
  have hcdf₁_lt_u : cdf (ν : Measure ℝ) x₁ < u := by
    have hq₁ : x₁ < quantile (ν : Measure ℝ) u₁ := by
      have := (abs_lt.mp hu₁.2).1
      linarith [hx₁_mem.2]
    have hlt : cdf (ν : Measure ℝ) x₁ < u₁ :=
      (lt_quantile_iff_cdf_lt (ν : Measure ℝ) hu₁.1 x₁).mp hq₁
    dsimp only [u₁] at hlt
    linarith
  have hev_lower : ∀ᶠ i in L, q₀ - ε < quantile (νs i : Measure ℝ) u := by
    have hcdf₁ := tendsto_cdf_of_tendsto_probabilityMeasure hν
      (measure_singleton_eq_zero_of_continuousAt_cdf (ν : Measure ℝ) hx₁_cont)
    filter_upwards [hcdf₁.eventually (Iio_mem_nhds hcdf₁_lt_u)] with i hi
    have hlt : x₁ < quantile (νs i : Measure ℝ) u :=
      (lt_quantile_iff_cdf_lt (νs i : Measure ℝ) hu x₁).mpr hi
    exact hx₁_mem.1.trans hlt
  filter_upwards [hev_lower, hev_upper] with i hl hu'
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **1D Skorokhod representation (a.e. form):** if `νs → ν` weakly in `ProbabilityMeasure ℝ`
along any filter `L`, then `quantile (νs i) → quantile ν` `uniform01`-almost everywhere. -/
theorem ae_tendsto_quantile_of_tendsto_probabilityMeasure {ι : Type*} {L : Filter ι}
    {νs : ι → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ} (hν : Tendsto νs L (𝓝 ν)) :
    ∀ᵐ u ∂uniform01,
      Tendsto (fun i ↦ quantile (νs i : Measure ℝ) u) L (𝓝 (quantile (ν : Measure ℝ) u)) := by
  set D : Set ℝ :=
    {u ∈ Ioo (0 : ℝ) 1 | ¬ ContinuousWithinAt (quantile (ν : Measure ℝ)) (Ioo 0 1) u}
  have hD_count : D.Countable :=
    (monotoneOn_quantile (ν : Measure ℝ)).countable_not_continuousWithinAt
  have hD_zero : uniform01 D = 0 := by
    refine le_antisymm ?_ zero_le
    calc
      uniform01 D ≤ volume D := Measure.restrict_apply_le _ _
      _ = 0 := hD_count.measure_zero volume
  have hae_Ioo : ∀ᵐ u ∂uniform01, u ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have hae_notD : ∀ᵐ u ∂uniform01, u ∉ D := by
    rw [ae_iff]
    simpa [not_not] using hD_zero
  filter_upwards [hae_Ioo, hae_notD] with u hu hnotD
  have hcwa : ContinuousWithinAt (quantile (ν : Measure ℝ)) (Ioo 0 1) u := by
    by_contra h
    exact hnotD ⟨hu, h⟩
  exact tendsto_quantile_of_tendsto_probabilityMeasure hν hu
    (hcwa.continuousAt (isOpen_Ioo.mem_nhds hu))

private lemma eWassersteinSq_le_liminf_seq_prod {μs νs : ℕ → ProbabilityMeasure ℝ}
    {μ ν : ProbabilityMeasure ℝ}
    (hμ : Tendsto μs atTop (𝓝 μ)) (hν : Tendsto νs atTop (𝓝 ν)) :
    eWassersteinSq (μ : Measure ℝ) (ν : Measure ℝ) ≤
      liminf (fun n ↦ eWassersteinSq (μs n : Measure ℝ) (νs n : Measure ℝ)) atTop := by
  calc
    eWassersteinSq (μ : Measure ℝ) (ν : Measure ℝ)
      = ∫⁻ u, ENNReal.ofReal ((quantile (μ : Measure ℝ) u - quantile (ν : Measure ℝ) u) ^ 2)
          ∂uniform01 :=
        eWassersteinSq_eq_quantile (μ : Measure ℝ) (ν : Measure ℝ)
    _ = ∫⁻ u, liminf (fun n ↦
          ENNReal.ofReal ((quantile (μs n : Measure ℝ) u - quantile (νs n : Measure ℝ) u) ^ 2))
          atTop ∂uniform01 := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_tendsto_quantile_of_tendsto_probabilityMeasure hμ,
          ae_tendsto_quantile_of_tendsto_probabilityMeasure hν] with u hμu hνu
        exact ((ENNReal.continuous_ofReal.tendsto _).comp
          ((hμu.sub hνu).pow 2)).liminf_eq.symm
    _ ≤ liminf (fun n ↦ ∫⁻ u,
          ENNReal.ofReal ((quantile (μs n : Measure ℝ) u - quantile (νs n : Measure ℝ) u) ^ 2)
          ∂uniform01) atTop :=
        lintegral_liminf_le fun n ↦ by fun_prop
    _ = liminf (fun n ↦ eWassersteinSq (μs n : Measure ℝ) (νs n : Measure ℝ)) atTop := by
        simp_rw [← eWassersteinSq_eq_quantile]

/-- **Joint weak lower semicontinuity of 1D Wasserstein-2 distance squared:**
`(μ, ν) ↦ eWassersteinSq μ ν` is lower semicontinuous on
`ProbabilityMeasure ℝ × ProbabilityMeasure ℝ`. -/
theorem lowerSemicontinuous_eWassersteinSq_uncurry :
    LowerSemicontinuous
      (fun p : ProbabilityMeasure ℝ × ProbabilityMeasure ℝ ↦
        eWassersteinSq (p.1 : Measure ℝ) (p.2 : Measure ℝ)) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  refine IsSeqClosed.isClosed fun ps p hmem hlim ↦ ?_
  have h1 : Tendsto (fun n ↦ (ps n).1) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hlim
  have h2 : Tendsto (fun n ↦ (ps n).2) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hlim
  refine (eWassersteinSq_le_liminf_seq_prod h1 h2).trans ?_
  exact liminf_le_of_le (by isBoundedDefault) fun b hb ↦ (hb.exists.choose_spec).trans (hmem _)

/-- Topological weak lower semicontinuity of `ν ↦ eWassersteinSq μ ν` on `ProbabilityMeasure ℝ`. -/
theorem lowerSemicontinuous_eWassersteinSq (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    LowerSemicontinuous (fun ν : ProbabilityMeasure ℝ ↦ eWassersteinSq μ (ν : Measure ℝ)) :=
  lowerSemicontinuous_eWassersteinSq_uncurry.comp
    ((continuous_const (y := μ.toProbabilityMeasure)).prodMk continuous_id)

/-- **Weak lower semicontinuity of 1D Wasserstein-2 distance squared (filter form):** for any
probability measure `μ` on `ℝ`, if `νs → ν` weakly in `ProbabilityMeasure ℝ` along any filter `L`,
then `eWassersteinSq μ ν ≤ liminf_i eWassersteinSq μ (νs i)`. -/
theorem eWassersteinSq_le_liminf (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {ι : Type*} {L : Filter ι} {νs : ι → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    (hν : Tendsto νs L (𝓝 ν)) :
    eWassersteinSq μ (ν : Measure ℝ) ≤
      liminf (fun i ↦ eWassersteinSq μ (νs i : Measure ℝ)) L := by
  refine le_of_forall_lt_imp_le_of_dense fun y hy ↦ ?_
  have hev : ∀ᶠ i in L, y < eWassersteinSq μ (νs i : Measure ℝ) :=
    hν.eventually (lowerSemicontinuous_eWassersteinSq μ ν y hy)
  exact le_liminf_of_le (by isBoundedDefault) (hev.mono fun _ h ↦ h.le)

/-- Second-moment control by quadratic Wasserstein distance:
`∫⁻ y², dν ≤ 2 · W₂²(μ, ν) + 2 · ∫⁻ x², dμ`. -/
theorem lintegral_sq_le_of_eWassersteinSq (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂ν ≤
      2 * eWassersteinSq μ ν + 2 * ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂μ := by
  have hν_eq : ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂ν =
      ∫⁻ u, ENNReal.ofReal ((quantile ν u) ^ 2) ∂uniform01 := by
    conv_lhs => rw [← map_quantile_uniform01 ν]
    rw [lintegral_map (by fun_prop) (measurable_quantile ν)]
  have hμ_eq : ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂μ =
      ∫⁻ u, ENNReal.ofReal ((quantile μ u) ^ 2) ∂uniform01 := by
    conv_lhs => rw [← map_quantile_uniform01 μ]
    rw [lintegral_map (by fun_prop) (measurable_quantile μ)]
  rw [hν_eq, hμ_eq, eWassersteinSq_eq_quantile μ ν,
    ← lintegral_const_mul' (2 : ℝ≥0∞) _ (by simp),
    ← lintegral_const_mul' (2 : ℝ≥0∞) _ (by simp),
    ← lintegral_add_left (by fun_prop)]
  refine lintegral_mono fun u ↦ ?_
  have halg : (quantile ν u) ^ 2 ≤
      2 * (quantile μ u - quantile ν u) ^ 2 + 2 * (quantile μ u) ^ 2 := by
    nlinarith [sq_nonneg (2 * quantile μ u - quantile ν u)]
  calc
    ENNReal.ofReal ((quantile ν u) ^ 2)
      ≤ ENNReal.ofReal (2 * (quantile μ u - quantile ν u) ^ 2 + 2 * (quantile μ u) ^ 2) :=
        ENNReal.ofReal_le_ofReal halg
    _ = ENNReal.ofReal (2 * (quantile μ u - quantile ν u) ^ 2) +
          ENNReal.ofReal (2 * (quantile μ u) ^ 2) :=
        ENNReal.ofReal_add (by positivity) (by positivity)
    _ = 2 * ENNReal.ofReal ((quantile μ u - quantile ν u) ^ 2) +
          2 * ENNReal.ofReal ((quantile μ u) ^ 2) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_ofNat]

/-- If `μ ∈ L²` and `W₂²(μ, ν) < ∞`, then `ν ∈ L²`. -/
theorem memLp_id_of_eWassersteinSq_lt_top {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp id 2 μ) (hW : eWassersteinSq μ ν < ⊤) :
    MemLp id 2 ν := by
  have hμ2 : ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂μ < ⊤ := by
    have hsq : Integrable (fun x : ℝ ↦ x ^ 2) μ := hμ.integrable_sq
    rw [← ofReal_integral_eq_lintegral_ofReal hsq (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_lt_top
  have hν2 : ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂ν < ⊤ :=
    lt_of_le_of_lt (lintegral_sq_le_of_eWassersteinSq μ ν)
      (ENNReal.add_lt_top.mpr
        ⟨ENNReal.mul_lt_top (by simp) hW, ENNReal.mul_lt_top (by simp) hμ2⟩)
  have hint : Integrable (fun y : ℝ ↦ y ^ 2) ν := by
    refine ⟨(by fun_prop : Measurable fun y : ℝ ↦ y ^ 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have heq : (fun y : ℝ ↦ ‖y ^ 2‖ₑ) = fun y ↦ ENNReal.ofReal (y ^ 2) := by
      ext y; rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
    rwa [heq]
  exact (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr hint

/-- Uniform second-moment bound implies tightness on `ℝ` via Markov's inequality. -/
theorem isTightMeasureSet_of_lintegral_sq_le {S : Set (Measure ℝ)} {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hS : ∀ μ ∈ S, ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂μ ≤ M) :
    IsTightMeasureSet S := by
  refine isTightMeasureSet_of_tendsto_measure_norm_gt ?_
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hε_top
  · exact ⟨0, fun _ _ ↦ le_top⟩
  have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
  refine ⟨√(M.toReal / ε.toReal) + 1, fun r hr ↦ ?_⟩
  have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hr2_gt : M.toReal / ε.toReal < r ^ 2 := by
    have h1 : √(M.toReal / ε.toReal) < r := by linarith
    have h2 := pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt (by positivity)] at h2
  have hM_le : M ≤ ε * ENNReal.ofReal (r ^ 2) := by
    rw [← ENNReal.ofReal_toReal hM, ← ENNReal.ofReal_toReal hε_top,
      ← ENNReal.ofReal_mul hε_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hmul := (div_lt_iff₀ hε_pos).mp hr2_gt
    linarith
  refine iSup₂_le fun μ hμ ↦ ?_
  have hmarkov : ENNReal.ofReal (r ^ 2) * μ {x : ℝ | r < ‖x‖} ≤ M := by
    have hsub : {x : ℝ | r < ‖x‖} ⊆ {x : ℝ | ENNReal.ofReal (r ^ 2) ≤ ENNReal.ofReal (x ^ 2)} := by
      intro x hx
      simp only [mem_ofPred_eq, Real.norm_eq_abs] at hx ⊢
      refine ENNReal.ofReal_le_ofReal ?_
      have hsq := pow_le_pow_left₀ hr_pos.le hx.le 2
      rwa [sq_abs] at hsq
    calc
      ENNReal.ofReal (r ^ 2) * μ {x : ℝ | r < ‖x‖}
        ≤ ENNReal.ofReal (r ^ 2) * μ {x : ℝ | ENNReal.ofReal (r ^ 2) ≤ ENNReal.ofReal (x ^ 2)} :=
          mul_le_mul' le_rfl (measure_mono hsub)
      _ ≤ ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂μ :=
          mul_meas_ge_le_lintegral₀ (by fun_prop) _
      _ ≤ M := hS μ hμ
  have hr2_ne0 : ENNReal.ofReal (r ^ 2) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hr_pos)).ne'
  have hle_mul : ENNReal.ofReal (r ^ 2) * μ {x : ℝ | r < ‖x‖} ≤ ENNReal.ofReal (r ^ 2) * ε := by
    rw [mul_comm (ENNReal.ofReal (r ^ 2)) ε]
    exact hmarkov.trans hM_le
  exact (ENNReal.mul_le_mul_iff_right hr2_ne0 ENNReal.ofReal_ne_top).mp hle_mul

/-- **Weak compactness of 1D Wasserstein-2 sublevel sets:** for any `μ ∈ L²` and `C < ∞`,
the sublevel set `{ν : ProbabilityMeasure ℝ | eWassersteinSq μ ν ≤ C}` is compact in the weak
topology. -/
theorem isCompact_setOf_eWassersteinSq_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) {C : ℝ≥0∞} (hC : C ≠ ⊤) :
    IsCompact {ν : ProbabilityMeasure ℝ | eWassersteinSq μ (ν : Measure ℝ) ≤ C} := by
  have hμ2 : ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂μ ≠ ⊤ := by
    have hsq : Integrable (fun x : ℝ ↦ x ^ 2) μ := hμ.integrable_sq
    rw [← ofReal_integral_eq_lintegral_ofReal hsq (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_ne_top
  set S : Set (ProbabilityMeasure ℝ) :=
    {ν : ProbabilityMeasure ℝ | eWassersteinSq μ (ν : Measure ℝ) ≤ C}
  set M : ℝ≥0∞ := 2 * C + 2 * ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂μ
  have hM : M ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top (by simp) hC, ENNReal.mul_ne_top (by simp) hμ2⟩
  have htight : IsTightMeasureSet {((ν : ProbabilityMeasure ℝ) : Measure ℝ) | ν ∈ S} := by
    refine isTightMeasureSet_of_lintegral_sq_le hM ?_
    rintro _ ⟨ν, hν, rfl⟩
    refine (lintegral_sq_le_of_eWassersteinSq μ (ν : Measure ℝ)).trans ?_
    dsimp only [M]
    gcongr
    exact hν
  have hclosed : IsClosed S :=
    (lowerSemicontinuous_iff_isClosed_preimage.mp (lowerSemicontinuous_eWassersteinSq μ)) C
  simpa only [hclosed.closure_eq] using isCompact_closure_of_isTightMeasureSet htight

/-- **Sequential compactness of 1D Wasserstein-2 sublevel sets:** if `μ ∈ L²` and a sequence
`νs : ℕ → ProbabilityMeasure ℝ` satisfies `eWassersteinSq μ (νs n) ≤ C < ∞`, then `νs` has a
weakly convergent subsequence `νs ∘ φ → ν` with `eWassersteinSq μ ν ≤ C` and `MemLp id 2 ν`. -/
theorem exists_subseq_tendsto_of_eWassersteinSq_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) {νs : ℕ → ProbabilityMeasure ℝ} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hbound : ∀ n, eWassersteinSq μ (νs n : Measure ℝ) ≤ C) :
    ∃ (ν : ProbabilityMeasure ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (νs ∘ φ) atTop (𝓝 ν) ∧
        eWassersteinSq μ (ν : Measure ℝ) ≤ C ∧ MemLp id 2 (ν : Measure ℝ) := by
  obtain ⟨ν, hν_mem, φ, hφ_mono, hφ_tendsto⟩ :=
    (isCompact_setOf_eWassersteinSq_le μ hμ hC).isSeqCompact hbound
  exact ⟨ν, φ, hφ_mono, hφ_tendsto, hν_mem,
    memLp_id_of_eWassersteinSq_lt_top hμ (lt_of_le_of_lt hν_mem (lt_top_iff_ne_top.mpr hC))⟩

end WeakConvergenceAndCompactness

end ProbabilityTheory
