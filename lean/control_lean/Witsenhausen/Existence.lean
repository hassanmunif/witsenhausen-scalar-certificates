/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.Semicontinuity.Defs
public import control_lean.Witsenhausen.Monotonicity

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Witsenhausen's Counterexample: Existence of Global Optimal Policies and Distributions

This file proves the existence of global optimizers for Witsenhausen's (1968) two-stage stochastic
control problem across all parameter values `k, σ : ℝ`, in both the Wu–Verdú distributional
formulation and the original Stage 1 / Stage 2 policy formulation, together with compactness of
sublevel sets and optimal-distribution sets for `k ≠ 0`.

## Proof Strategy

1. **Weak Lower Semicontinuity of the Wu–Verdú Objective:**
   On `ProbabilityMeasure ℝ` equipped with the topology of weak convergence,
   `Q ↦ eWassersteinSq (stateMeasure σ) Q` is lower semicontinuous
   (`lowerSemicontinuous_eWassersteinSq`) and `Q ↦ gaussianEMMSE Q` is continuous
   (`continuous_gaussianEMMSE`, Wu–Verdú 2012 Theorem 1). Hence
   `Q ↦ wuVerduEObj k σ Q = k² · W₂²(N(0, σ²), Q) + emmse(Q)` is weakly lower semicontinuous.
2. **Compactness of Sublevel Sets and Optimal Distributions:**
   For `k ≠ 0` and any finite `C < ∞`, any `Q` with `wuVerduEObj k σ Q ≤ C` satisfies
   `eWassersteinSq (stateMeasure σ) Q ≤ C / ofReal (k²) < ∞`. Hence the sublevel set
   `{Q : ProbabilityMeasure ℝ | wuVerduEObj k σ Q ≤ C}` is a closed subset of a weakly compact
   `W₂²` ball (`isCompact_setOf_eWassersteinSq_le`), hence weakly compact. Testing
   `Q₀ = stateMeasure σ` (which has `wuVerduEObj k σ Q₀ ≤ 1`) and applying Weierstrass's theorem
   (`LowerSemicontinuousOn.exists_isMinOn`) yields a global minimizer `Q*` with `MemLp id 2 Q*`,
   compactness of the set of all optimal distributions, and subsequential weak convergence of
   every minimizing sequence.
3. **Optimal Monotone Policy and Optimal Policy Pair:**
   For `σ ≠ 0`, setting `f* = monotoneTransport (stateMeasure σ) Q*` yields a globally `Monotone`,
   `L²(N(0, σ²))` Stage 1 policy whose pushforward law is `Q*` and which attains
   `reducedCost k σ f* = wuVerduObj k σ Q* = optimalCost k σ`, paired with its Bayes estimator
   `g* = gaussianBayesEstimator Q*`. The degenerate cases `k = 0` or `σ = 0` are attained by
   `f* = 0`, `g* = 0`, `Q* = Measure.dirac 0`.

## Main Results

- `Witsenhausen.lowerSemicontinuous_wuVerduEObj`, `Witsenhausen.wuVerduEObj_le_liminf`:
  weak lower semicontinuity of `Q ↦ wuVerduEObj k σ Q` on `ProbabilityMeasure ℝ`.
- `Witsenhausen.isCompact_setOf_wuVerduEObj_le`,
  `Witsenhausen.isCompact_setOf_optimal_distribution`,
  `Witsenhausen.exists_subseq_tendsto_optimal_distribution`:
  weak compactness of Wu–Verdú sublevel sets and global optimizer sets for `k ≠ 0`, and
  subsequential weak convergence of every minimizing sequence.
- `Witsenhausen.exists_optimal_distribution`:
  for all `k, σ : ℝ`, existence of a Borel probability measure `Q* ∈ L²` attaining
  `wuVerduEObj k σ Q* = optimalECost k σ` and `wuVerduObj k σ Q* = optimalCost k σ`.
- `Witsenhausen.exists_optimal_monotone_policy`:
  for all `k, σ : ℝ`, existence of a globally `Monotone`, `L²(N(0, σ²))` Stage 1 policy `f*`
  attaining `reducedECost k σ f* = optimalECost k σ` and `reducedCost k σ f* = optimalCost k σ`.
- `Witsenhausen.exists_optimal_policy_pair`:
  for all `k, σ : ℝ`, existence of a globally optimal pair `(f*, g*)` with `f*` globally `Monotone`
  and `L²`, `g*` measurable with `g*(f*(X₀) + V) ∈ L²`, attaining `optimalECost` and `optimalCost`.
- `Witsenhausen.exists_optimal_monotone_policy_and_distribution`:
  unified existence linking `f*`, `Q* = (stateMeasure σ).map f*`, and
  `g* = gaussianBayesEstimator Q*`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace Witsenhausen

/-! ### Weak Lower Semicontinuity and Compactness of Wu–Verdú Sublevel Sets -/

/-- The extended Wu–Verdú objective `Q ↦ k² · W₂²(N(0, σ²), Q) + emmse(Q)` is lower semicontinuous
on `ProbabilityMeasure ℝ` with the topology of weak convergence. -/
theorem lowerSemicontinuous_wuVerduEObj (k σ : ℝ) :
    LowerSemicontinuous (fun Q : ProbabilityMeasure ℝ ↦ wuVerduEObj k σ (Q : Measure ℝ)) := by
  have hmul : LowerSemicontinuous
      (fun Q : ProbabilityMeasure ℝ ↦
        ENNReal.ofReal (k ^ 2) * eWassersteinSq (stateMeasure σ) (Q : Measure ℝ)) := by
    intro Q y hy
    by_cases hk : k = 0
    · subst hk
      simp at hy
    · have hc0 : ENNReal.ofReal (k ^ 2) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero hk)).ne'
      have hlt : y / ENNReal.ofReal (k ^ 2) <
          eWassersteinSq (stateMeasure σ) (Q : Measure ℝ) :=
        (ENNReal.div_lt_iff (Or.inl hc0) (Or.inl ENNReal.ofReal_ne_top)).mpr
          (by simpa only [mul_comm] using hy)
      filter_upwards [lowerSemicontinuous_eWassersteinSq (stateMeasure σ) Q _ hlt] with Q' hQ'
      simpa only [mul_comm] using
        (ENNReal.div_lt_iff (Or.inl hc0) (Or.inl ENNReal.ofReal_ne_top)).mp hQ'
  exact hmul.add continuous_gaussianEMMSE.lowerSemicontinuous

/-- Weak lower semicontinuity of the extended Wu–Verdú objective along any filter. -/
theorem wuVerduEObj_le_liminf (k σ : ℝ) {ι : Type*} {L : Filter ι}
    {Qs : ι → ProbabilityMeasure ℝ} {Q : ProbabilityMeasure ℝ} (hQ : Tendsto Qs L (𝓝 Q)) :
    wuVerduEObj k σ (Q : Measure ℝ) ≤
      liminf (fun i ↦ wuVerduEObj k σ (Qs i : Measure ℝ)) L := by
  refine le_of_forall_lt_imp_le_of_dense fun y hy ↦ ?_
  have hev : ∀ᶠ i in L, y < wuVerduEObj k σ (Qs i : Measure ℝ) :=
    hQ.eventually (lowerSemicontinuous_wuVerduEObj k σ Q y hy)
  exact le_liminf_of_le (by isBoundedDefault) (hev.mono fun _ h ↦ h.le)

/-- For `k ≠ 0`, a bound `wuVerduEObj k σ Q ≤ C` controls the Wasserstein-2 transport cost:
`eWassersteinSq (stateMeasure σ) Q ≤ C / ofReal (k²)`. -/
lemma eWassersteinSq_le_of_wuVerduEObj_le {k : ℝ} (hk : k ≠ 0) (σ : ℝ) {Q : Measure ℝ}
    {C : ℝ≥0∞} (hQ : wuVerduEObj k σ Q ≤ C) :
    eWassersteinSq (stateMeasure σ) Q ≤ C / ENNReal.ofReal (k ^ 2) := by
  have hk0 : ENNReal.ofReal (k ^ 2) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero hk)).ne'
  rw [ENNReal.le_div_iff_mul_le (Or.inl hk0) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact le_self_add.trans hQ

/-- For `k ≠ 0` and any finite `C < ∞`, the Wu–Verdú sublevel set
`{Q : ProbabilityMeasure ℝ | wuVerduEObj k σ Q ≤ C}` is compact in the weak topology. -/
theorem isCompact_setOf_wuVerduEObj_le {k : ℝ} (hk : k ≠ 0) (σ : ℝ) {C : ℝ≥0∞} (hC : C ≠ ⊤) :
    IsCompact {Q : ProbabilityMeasure ℝ | wuVerduEObj k σ (Q : Measure ℝ) ≤ C} := by
  have hk0 : ENNReal.ofReal (k ^ 2) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero hk)).ne'
  have hdiv_ne_top : C / ENNReal.ofReal (k ^ 2) ≠ ⊤ :=
    ENNReal.div_ne_top hC hk0
  have hcomp_ball : IsCompact
      {Q : ProbabilityMeasure ℝ |
        eWassersteinSq (stateMeasure σ) (Q : Measure ℝ) ≤ C / ENNReal.ofReal (k ^ 2)} :=
    isCompact_setOf_eWassersteinSq_le (stateMeasure σ) (memLp_id_stateMeasure σ 2) hdiv_ne_top
  have hclosed : IsClosed {Q : ProbabilityMeasure ℝ | wuVerduEObj k σ (Q : Measure ℝ) ≤ C} :=
    (lowerSemicontinuous_iff_isClosed_preimage.mp (lowerSemicontinuous_wuVerduEObj k σ)) C
  have hsub : {Q : ProbabilityMeasure ℝ | wuVerduEObj k σ (Q : Measure ℝ) ≤ C} ⊆
      {Q : ProbabilityMeasure ℝ |
        eWassersteinSq (stateMeasure σ) (Q : Measure ℝ) ≤ C / ENNReal.ofReal (k ^ 2)} :=
    fun _ hQ ↦ eWassersteinSq_le_of_wuVerduEObj_le hk σ hQ
  exact hcomp_ball.of_isClosed_subset hclosed hsub

/-- For `k ≠ 0`, the set of globally optimal Wu–Verdú distributions
`{Q : ProbabilityMeasure ℝ | wuVerduEObj k σ Q = optimalECost k σ}` is weakly compact. -/
theorem isCompact_setOf_optimal_distribution {k : ℝ} (hk : k ≠ 0) (σ : ℝ) :
    IsCompact {Q : ProbabilityMeasure ℝ | wuVerduEObj k σ (Q : Measure ℝ) = optimalECost k σ} := by
  have heq : {Q : ProbabilityMeasure ℝ | wuVerduEObj k σ (Q : Measure ℝ) = optimalECost k σ} =
      {Q : ProbabilityMeasure ℝ | wuVerduEObj k σ (Q : Measure ℝ) ≤ optimalECost k σ} := by
    ext Q
    simp only [mem_ofPred_eq]
    constructor
    · exact le_of_eq
    · intro hle
      refine le_antisymm hle ?_
      rw [optimalECost_eq_iInf_wuVerduEObj]
      exact iInf₂_le (Q : Measure ℝ) Q.prop
  rw [heq]
  exact isCompact_setOf_wuVerduEObj_le hk σ (optimalECost_lt_top k σ).ne

/-- For `k ≠ 0`, every minimizing sequence `Qs` for `wuVerduEObj k σ` admits a weakly convergent
subsequence whose limit is a globally optimal `L²` distribution. -/
theorem exists_subseq_tendsto_optimal_distribution {k : ℝ} (hk : k ≠ 0) (σ : ℝ)
    {Qs : ℕ → ProbabilityMeasure ℝ}
    (hmin : Tendsto (fun n ↦ wuVerduEObj k σ (Qs n : Measure ℝ)) atTop (𝓝 (optimalECost k σ))) :
    ∃ (Q : ProbabilityMeasure ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (Qs ∘ φ) atTop (𝓝 Q) ∧
        MemLp id 2 (Q : Measure ℝ) ∧
        wuVerduEObj k σ (Q : Measure ℝ) = optimalECost k σ ∧
        wuVerduObj k σ (Q : Measure ℝ) = optimalCost k σ := by
  have hopt_ne_top : optimalECost k σ ≠ ⊤ := (optimalECost_lt_top k σ).ne
  set C : ℝ≥0∞ := optimalECost k σ + 1
  have hC_ne_top : C ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hopt_ne_top, ENNReal.one_ne_top⟩
  have hlt : optimalECost k σ < C := ENNReal.lt_add_right hopt_ne_top one_ne_zero
  obtain ⟨N, hN⟩ := (hmin.eventually (Iio_mem_nhds hlt)).exists_forall_of_atTop
  have hcomp : IsCompact {Q : ProbabilityMeasure ℝ | wuVerduEObj k σ (Q : Measure ℝ) ≤ C} :=
    isCompact_setOf_wuVerduEObj_le hk σ hC_ne_top
  obtain ⟨Qstar, hQstar_mem, ψ, hψ_mono, hψ_tendsto⟩ :=
    hcomp.isSeqCompact (x := fun n ↦ Qs (n + N)) fun n ↦ (hN (n + N) (Nat.le_add_left N n)).le
  set φ : ℕ → ℕ := fun n ↦ ψ n + N
  have hφ_mono : StrictMono φ := fun _ _ h ↦ Nat.add_lt_add_right (hψ_mono h) N
  have hφ_tendsto : Tendsto (Qs ∘ φ) atTop (𝓝 Qstar) := hψ_tendsto
  have hQstar_le : wuVerduEObj k σ (Qstar : Measure ℝ) ≤ optimalECost k σ := by
    have hlim_sub : Tendsto (fun n ↦ wuVerduEObj k σ ((Qs ∘ φ) n : Measure ℝ)) atTop
        (𝓝 (optimalECost k σ)) := hmin.comp hφ_mono.tendsto_atTop
    simpa only [hlim_sub.liminf_eq] using wuVerduEObj_le_liminf k σ hφ_tendsto
  have hQstar_E : wuVerduEObj k σ (Qstar : Measure ℝ) = optimalECost k σ := by
    refine le_antisymm hQstar_le ?_
    rw [optimalECost_eq_iInf_wuVerduEObj]
    exact iInf₂_le (Qstar : Measure ℝ) Qstar.prop
  have hk0 : ENNReal.ofReal (k ^ 2) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero hk)).ne'
  have hQstar_L2 : MemLp id 2 (Qstar : Measure ℝ) :=
    memLp_id_of_eWassersteinSq_lt_top (memLp_id_stateMeasure σ 2)
      (lt_of_le_of_lt (eWassersteinSq_le_of_wuVerduEObj_le hk σ hQstar_mem)
        (lt_top_iff_ne_top.mpr (ENNReal.div_ne_top hC_ne_top hk0)))
  exact ⟨Qstar, φ, hφ_mono, hφ_tendsto, hQstar_L2, hQstar_E,
    by rw [wuVerduObj, optimalCost, hQstar_E]⟩

/-! ### Existence of Global Optimal Distributions and Policies -/

private lemma memLp_id_dirac_zero : MemLp (id : ℝ → ℝ) 2 (Measure.dirac 0) :=
  (memLp_top_of_bound measurable_id.aestronglyMeasurable 0 (by simp)).mono_exponent le_top

/-- For any measurable `L²` Stage 1 policy `f`, its Gaussian Bayes estimator composed with
`Y = f(X₀) + V` belongs to `L²(jointMeasure σ)`. -/
lemma memLp_bayesEstimator_observation (σ : ℝ) {f : ℝ → ℝ}
    (hfm : Measurable f) (hf : MemLp f 2 (stateMeasure σ)) :
    MemLp (fun p ↦ gaussianBayesEstimator ((stateMeasure σ).map f) (observation f p)) 2
      (jointMeasure σ) := by
  have : IsProbabilityMeasure ((stateMeasure σ).map f) :=
    ⟨by simp [Measure.map_apply hfm MeasurableSet.univ]⟩
  exact (memLp_of_witsenhausenECost_ne_top (k := 1) one_ne_zero hfm
    (measurable_gaussianBayesEstimator _)
    (by rw [← reducedECost_eq_bayesEstimator 1 σ hfm hf]
        exact (reducedECost_lt_top 1 σ hfm hf).ne)).2

/-- **Existence of an Optimal Stage 1 Distribution (Wu–Verdú form):** for all `k, σ : ℝ`,
there exists a Borel probability measure `Q*` on `ℝ` with `MemLp id 2 Q*` attaining both
`wuVerduEObj k σ Q* = optimalECost k σ` and `wuVerduObj k σ Q* = optimalCost k σ`. -/
theorem exists_optimal_distribution (k σ : ℝ) :
    ∃ Q : Measure ℝ, IsProbabilityMeasure Q ∧ MemLp id 2 Q ∧
      wuVerduEObj k σ Q = optimalECost k σ ∧
      wuVerduObj k σ Q = optimalCost k σ := by
  by_cases hk : k = 0
  · subst hk
    refine ⟨Measure.dirac 0, inferInstance, memLp_id_dirac_zero, ?_, ?_⟩
    · simp [wuVerduEObj]
    · simp [wuVerduObj, wuVerduEObj]
  · set K : Set (ProbabilityMeasure ℝ) :=
      {Q : ProbabilityMeasure ℝ | wuVerduEObj k σ (Q : Measure ℝ) ≤ 1}
    set Q₀ : ProbabilityMeasure ℝ := (stateMeasure σ).toProbabilityMeasure
    have hQ₀_mem : Q₀ ∈ K := by
      change ENNReal.ofReal (k ^ 2) * eWassersteinSq (stateMeasure σ) (stateMeasure σ) +
          gaussianEMMSE (stateMeasure σ) ≤ 1
      simpa using gaussianEMMSEWithVar_le_var (stateMeasure σ) 1
    have hK_compact : IsCompact K :=
      isCompact_setOf_wuVerduEObj_le hk σ ENNReal.one_ne_top
    have hlsc : LowerSemicontinuousOn
        (fun Q : ProbabilityMeasure ℝ ↦ wuVerduEObj k σ (Q : Measure ℝ)) K :=
      (lowerSemicontinuous_wuVerduEObj k σ).lowerSemicontinuousOn K
    obtain ⟨Qstar, hQstar_mem, hQstar_min⟩ := hlsc.exists_isMinOn ⟨Q₀, hQ₀_mem⟩ hK_compact
    have hQstar_global : ∀ Q : ProbabilityMeasure ℝ,
        wuVerduEObj k σ (Qstar : Measure ℝ) ≤ wuVerduEObj k σ (Q : Measure ℝ) := by
      intro Q
      by_cases hQK : Q ∈ K
      · exact hQstar_min hQK
      · exact (hQstar_min hQ₀_mem).trans (hQ₀_mem.trans (le_of_not_ge hQK))
    have hQstar_E : wuVerduEObj k σ (Qstar : Measure ℝ) = optimalECost k σ := by
      rw [optimalECost_eq_iInf_wuVerduEObj]
      apply le_antisymm
      · exact le_iInf₂ fun Q hQ ↦ hQstar_global ⟨Q, hQ⟩
      · exact iInf₂_le (Qstar : Measure ℝ) Qstar.prop
    have hk0 : ENNReal.ofReal (k ^ 2) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero hk)).ne'
    have hQstar_L2 : MemLp id 2 (Qstar : Measure ℝ) :=
      memLp_id_of_eWassersteinSq_lt_top (memLp_id_stateMeasure σ 2)
        (lt_of_le_of_lt (eWassersteinSq_le_of_wuVerduEObj_le hk σ hQstar_mem)
          (lt_top_iff_ne_top.mpr (ENNReal.div_ne_top ENNReal.one_ne_top hk0)))
    exact ⟨(Qstar : Measure ℝ), Qstar.prop, hQstar_L2, hQstar_E,
      by rw [wuVerduObj, optimalCost, hQstar_E]⟩

/-- **Unified Existence of Optimal Monotone Policy, Bayes Estimator, and Stage 1 Distribution:**
for all `k, σ : ℝ`, there exist a globally `Monotone`, `L²(N(0, σ²))` Stage 1 policy `f*`,
a Borel probability measure `Q* = (stateMeasure σ).map f*` with `MemLp id 2 Q*`, and
its measurable Bayes estimator `g* = gaussianBayesEstimator Q*` (with `g*(f*(X₀) + V) ∈ L²`)
simultaneously attaining `optimalECost k σ` and `optimalCost k σ` in the full, reduced, and
Wu–Verdú formulations. -/
theorem exists_optimal_monotone_policy_and_distribution (k σ : ℝ) :
    ∃ f : ℝ → ℝ, Monotone f ∧ MemLp f 2 (stateMeasure σ) ∧
      let Q := (stateMeasure σ).map f
      let g := gaussianBayesEstimator Q
      IsProbabilityMeasure Q ∧ MemLp id 2 Q ∧ Measurable g ∧
        MemLp (fun p ↦ g (observation f p)) 2 (jointMeasure σ) ∧
        witsenhausenECost k σ f g = optimalECost k σ ∧
        witsenhausenCost k σ f g = optimalCost k σ ∧
        reducedECost k σ f = optimalECost k σ ∧
        reducedCost k σ f = optimalCost k σ ∧
        wuVerduEObj k σ Q = optimalECost k σ ∧
        wuVerduObj k σ Q = optimalCost k σ := by
  by_cases hσ : σ = 0
  · subst hσ
    have hmap0 : (stateMeasure 0).map (0 : ℝ → ℝ) = Measure.dirac 0 := by
      rw [stateMeasure_zero, Measure.map_dirac' measurable_zero]
      rfl
    have hQprob : IsProbabilityMeasure ((stateMeasure 0).map (0 : ℝ → ℝ)) := by
      rw [hmap0]; infer_instance
    have hQL2 : MemLp id 2 ((stateMeasure 0).map (0 : ℝ → ℝ)) := by
      rw [hmap0]; exact memLp_id_dirac_zero
    have hfL2 : MemLp (0 : ℝ → ℝ) 2 (stateMeasure 0) := MemLp.zero
    have hredE : reducedECost k 0 0 = optimalECost k 0 := by
      rw [optimalECost_zero_right]
      exact le_antisymm ((reducedECost_le k 0 0 measurable_zero).trans_eq (by simp)) zero_le
    have hredR : reducedCost k 0 0 = optimalCost k 0 := by
      rw [reducedCost, optimalCost, hredE]
    have hwuE : wuVerduEObj k 0 ((stateMeasure 0).map (0 : ℝ → ℝ)) = optimalECost k 0 := by
      rw [hmap0, optimalECost_zero_right, wuVerduEObj, stateMeasure_zero]
      simp
    have hwuR : wuVerduObj k 0 ((stateMeasure 0).map (0 : ℝ → ℝ)) = optimalCost k 0 := by
      rw [wuVerduObj, optimalCost, hwuE]
    refine ⟨0, monotone_const, hfL2, hQprob, hQL2, measurable_gaussianBayesEstimator _,
      memLp_bayesEstimator_observation 0 measurable_zero hfL2, ?_, ?_, hredE, hredR, hwuE, hwuR⟩
    · rw [← reducedECost_eq_bayesEstimator k 0 measurable_zero hfL2, hredE]
    · rw [← reducedCost_eq_bayesEstimator k 0 measurable_zero hfL2, hredR]
  · obtain ⟨Q, hQprob, hQL2, hQE, hQR⟩ := exists_optimal_distribution k σ
    set f : ℝ → ℝ := monotoneTransport (stateMeasure σ) Q
    have hf_mono : Monotone f :=
      monotone_monotoneTransport (stateMeasure σ) Q (cdf_stateMeasure_mem_Ioo hσ)
    have hf_meas : Measurable f := hf_mono.measurable
    have hmap : (stateMeasure σ).map f = Q := by
      have : NullSingletonClass (stateMeasure σ) := nullSingletonClass_stateMeasure hσ
      exact map_monotoneTransport (stateMeasure σ) Q
    have hf_L2 : MemLp f 2 (stateMeasure σ) :=
      (memLp_map_measure_iff (g := id) (f := f) (by fun_prop) hf_meas.aemeasurable).mp
        (hmap.symm ▸ hQL2)
    have hredE : reducedECost k σ f = optimalECost k σ := by
      rw [reducedECost_monotoneTransport k hσ Q, hQE]
    have hredR : reducedCost k σ f = optimalCost k σ := by
      rw [reducedCost_monotoneTransport k hσ Q, hQR]
    refine ⟨f, hf_mono, hf_L2, hmap.symm ▸ hQprob, hmap.symm ▸ hQL2,
      measurable_gaussianBayesEstimator _,
      memLp_bayesEstimator_observation σ hf_meas hf_L2, ?_, ?_, hredE, hredR,
      hmap.symm ▸ hQE, hmap.symm ▸ hQR⟩
    · rw [← reducedECost_eq_bayesEstimator k σ hf_meas hf_L2, hredE]
    · rw [← reducedCost_eq_bayesEstimator k σ hf_meas hf_L2, hredR]

/-- **Existence of a Globally Optimal Monotone Policy (Witsenhausen 1968, Theorem 1):**
for all `k, σ : ℝ`, there exists a globally `Monotone`, square-integrable Stage 1 policy
`f* : ℝ → ℝ` (`MemLp f* 2 (stateMeasure σ)`) attaining both
`reducedECost k σ f* = optimalECost k σ` and `reducedCost k σ f* = optimalCost k σ`. -/
theorem exists_optimal_monotone_policy (k σ : ℝ) :
    ∃ f : ℝ → ℝ, Monotone f ∧ MemLp f 2 (stateMeasure σ) ∧
      reducedECost k σ f = optimalECost k σ ∧
      reducedCost k σ f = optimalCost k σ := by
  obtain ⟨f, hf_mono, hf_L2, _, _, _, _, _, _, hredE, hredR, _, _⟩ :=
    exists_optimal_monotone_policy_and_distribution k σ
  exact ⟨f, hf_mono, hf_L2, hredE, hredR⟩

/-- **Existence of a Globally Optimal Policy Pair:** for all `k, σ : ℝ`, there exist
a globally `Monotone`, `L²(N(0, σ²))` Stage 1 policy `f*` and a measurable Stage 2 policy `g*`
with `g*(f*(X₀) + V) ∈ L²(jointMeasure σ)` attaining both
`witsenhausenECost k σ f* g* = optimalECost k σ` and
`witsenhausenCost k σ f* g* = optimalCost k σ`. -/
theorem exists_optimal_policy_pair (k σ : ℝ) :
    ∃ f g : ℝ → ℝ, Monotone f ∧ MemLp f 2 (stateMeasure σ) ∧ Measurable g ∧
      MemLp (fun p ↦ g (observation f p)) 2 (jointMeasure σ) ∧
      witsenhausenECost k σ f g = optimalECost k σ ∧
      witsenhausenCost k σ f g = optimalCost k σ := by
  obtain ⟨f, hf_mono, hf_L2, _, _, hgm, hg_L2, hwE, hwR, _, _, _, _⟩ :=
    exists_optimal_monotone_policy_and_distribution k σ
  exact ⟨f, gaussianBayesEstimator ((stateMeasure σ).map f), hf_mono, hf_L2, hgm, hg_L2, hwE, hwR⟩

end Witsenhausen
