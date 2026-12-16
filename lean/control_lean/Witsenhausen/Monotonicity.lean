/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import control_lean.Probability.OptimalTransport1D
public import control_lean.Witsenhausen.Model

import Mathlib.MeasureTheory.Function.L2Space

/-!
# Witsenhausen's Counterexample: Monotone Rearrangement and Wu–Verdú Reformulation

Using 1D quadratic optimal transport (`Probability/OptimalTransport1D.lean`), this file proves:

1. **Monotone Rearrangement Theorem:** For any `σ ≠ 0` and any measurable Stage 1 policy
   `f : ℝ → ℝ`, its monotone rearrangement `monotoneRearrangement σ f` is globally `Monotone` on
   `ℝ`, induces the exact same Stage 1 state distribution `(stateMeasure σ).map f`, leaves Stage 2
   cost completely unchanged for every measurable Stage 2 policy `g`, and does not increase Stage 1
   cost or reduced cost. Consequently, restricting the Stage 1 optimization to nondecreasing
   policies incurs zero loss of optimality.
2. **Wu–Verdú Wasserstein–MMSE Reformulation:**
   `J*(k, σ) = inf_Q { k² · W₂²(N(0, σ²), Q) + mmse(Q) }`
   both in `ℝ≥0∞` (over all Borel probability measures `Q` on `ℝ`) and in `ℝ` (over all `L²`
   probability measures `Q` on `ℝ`).

## Main Results

- `Witsenhausen.monotoneRearrangement`: nondecreasing rearrangement of a Stage 1 policy `f`.
- `Witsenhausen.monotone_monotoneRearrangement`: `Monotone (monotoneRearrangement σ f)` for `σ ≠ 0`.
- `Witsenhausen.witsenhausenECost_monotoneRearrangement_le`,
  `Witsenhausen.witsenhausenCost_monotoneRearrangement_le`: monotone rearrangement preserves Stage 2
  cost for any `g` and weakens total cost.
- `Witsenhausen.reducedECost_monotoneRearrangement_le`,
  `Witsenhausen.reducedCost_monotoneRearrangement_le`: monotone rearrangement weakens reduced cost.
- `Witsenhausen.optimalECost_eq_iInf_monotone`,
  `Witsenhausen.optimalCost_eq_iInf_monotone`: no optimality loss from restricting to `Monotone`
  Stage 1 policies.
- `Witsenhausen.optimalECost_eq_iInf_wuVerduEObj`,
  `Witsenhausen.optimalCost_eq_iInf_wuVerduObj`: Wu–Verdú Wasserstein–MMSE reformulation.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Witsenhausen

/-! ### Nondegenerate Gaussian CDF Properties -/

lemma nullSingletonClass_stateMeasure {σ : ℝ} (hσ : σ ≠ 0) :
    NullSingletonClass (stateMeasure σ) := by
  have hv : (NNReal.mk (σ ^ 2) (sq_nonneg σ)) ≠ 0 := by
    intro h
    have : σ ^ 2 = 0 := congr_arg NNReal.toReal h
    exact hσ (sq_eq_zero_iff.mp this)
  exact nullSingletonClass_gaussianReal hv

/-- For `σ ≠ 0`, the CDF of `stateMeasure σ = N(0, σ²)` takes values strictly inside `(0, 1)`. -/
lemma cdf_stateMeasure_mem_Ioo {σ : ℝ} (hσ : σ ≠ 0) (x : ℝ) :
    cdf (stateMeasure σ) x ∈ Ioo (0 : ℝ) 1 := by
  have hv : (NNReal.mk (σ ^ 2) (sq_nonneg σ)) ≠ 0 := by
    intro h
    have : σ ^ 2 = 0 := congr_arg NNReal.toReal h
    exact hσ (sq_eq_zero_iff.mp this)
  have hac : volume ≪ stateMeasure σ := gaussianReal_absolutelyContinuous' 0 hv
  constructor
  · have hvol : volume (Iic x) ≠ 0 := by
      rw [Real.volume_Iic]
      exact ENNReal.top_ne_zero
    have hpos : stateMeasure σ (Iic x) ≠ 0 := fun h0 ↦ hvol (hac h0)
    rw [← ofReal_cdf] at hpos
    exact ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hpos)
  · have hvol : volume (Ioi x) ≠ 0 := by
      rw [Real.volume_Ioi]
      exact ENNReal.top_ne_zero
    have hpos : 0 < stateMeasure σ (Ioi x) :=
      pos_iff_ne_zero.mpr fun h0 ↦ hvol (hac h0)
    have hsum : stateMeasure σ (Iic x) + stateMeasure σ (Ioi x) = 1 := by
      have hdisj : Disjoint (Iic x) (Ioi x) := Iic_disjoint_Ioi le_rfl
      have hunion : Iic x ∪ Ioi x = Set.univ := Iic_union_Ioi
      rw [← measure_union hdisj measurableSet_Ioi, hunion, measure_univ]
    have hlt : stateMeasure σ (Iic x) < 1 := by
      rw [← hsum]
      exact ENNReal.lt_add_right (measure_ne_top _ _) hpos.ne'
    rw [← ofReal_cdf, ← ENNReal.ofReal_one] at hlt
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp hlt

/-! ### Monotone Rearrangement of Witsenhausen Policies -/

/-- The nondecreasing rearrangement of a Stage 1 policy `f : ℝ → ℝ` with respect to
`stateMeasure σ = N(0, σ²)`. -/
noncomputable def monotoneRearrangement (σ : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  monotoneTransport (stateMeasure σ) ((stateMeasure σ).map f)

@[fun_prop]
lemma measurable_monotoneRearrangement (σ : ℝ) (f : ℝ → ℝ) :
    Measurable (monotoneRearrangement σ f) :=
  measurable_monotoneTransport (stateMeasure σ) ((stateMeasure σ).map f)

/-- For `σ ≠ 0`, `monotoneRearrangement σ f` is globally nondecreasing on `ℝ`. -/
theorem monotone_monotoneRearrangement {σ : ℝ} (hσ : σ ≠ 0) (f : ℝ → ℝ) :
    Monotone (monotoneRearrangement σ f) :=
  monotone_monotoneTransport (stateMeasure σ) ((stateMeasure σ).map f)
    (cdf_stateMeasure_mem_Ioo hσ)

/-- Monotone rearrangement preserves the Stage 1 state distribution `(stateMeasure σ).map f`. -/
theorem map_monotoneRearrangement {σ : ℝ} (hσ : σ ≠ 0) {f : ℝ → ℝ} (hf : Measurable f) :
    (stateMeasure σ).map (monotoneRearrangement σ f) = (stateMeasure σ).map f := by
  have : NullSingletonClass (stateMeasure σ) := nullSingletonClass_stateMeasure hσ
  have : IsProbabilityMeasure ((stateMeasure σ).map f) :=
    ⟨by simp [Measure.map_apply hf MeasurableSet.univ]⟩
  exact map_monotoneTransport (stateMeasure σ) ((stateMeasure σ).map f)

lemma memLp_monotoneRearrangement {σ : ℝ} (hσ : σ ≠ 0) {f : ℝ → ℝ} (hfm : Measurable f)
    (hf : MemLp f 2 (stateMeasure σ)) :
    MemLp (monotoneRearrangement σ f) 2 (stateMeasure σ) := by
  have hmap := map_monotoneRearrangement hσ hfm
  have hf_map : MemLp id 2 ((stateMeasure σ).map f) :=
    (memLp_map_measure_iff (by fun_prop) hfm.aemeasurable).mpr hf
  exact (memLp_map_measure_iff (g := id) (f := monotoneRearrangement σ f) (by fun_prop)
    (measurable_monotoneRearrangement σ f).aemeasurable).mp (hmap.symm ▸ hf_map)

/-- Monotone rearrangement does not increase extended Stage 1 cost. -/
theorem stage1ECost_monotoneRearrangement_le (k : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    {f : ℝ → ℝ} (hf : Measurable f) :
    stage1ECost k σ (monotoneRearrangement σ f) ≤ stage1ECost k σ f := by
  have : NullSingletonClass (stateMeasure σ) := nullSingletonClass_stateMeasure hσ
  rw [stage1ECost_eq_mul, stage1ECost_eq_mul]
  exact mul_le_mul' le_rfl (lintegral_sq_sub_monotoneTransport_le (stateMeasure σ) hf)

/-- Monotone rearrangement does not increase real-valued Stage 1 cost for `f ∈ L²`. -/
theorem stage1Cost_monotoneRearrangement_le (k : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    {f : ℝ → ℝ} (hfm : Measurable f) (hf : MemLp f 2 (stateMeasure σ)) :
    stage1Cost k σ (monotoneRearrangement σ f) ≤ stage1Cost k σ f :=
  ENNReal.toReal_mono (stage1ECost_lt_top k σ hf).ne
    (stage1ECost_monotoneRearrangement_le k hσ hfm)

/-- Monotone rearrangement leaves extended Stage 2 cost invariant for EVERY measurable Stage 2
policy `g`, because `(f*(X₀), V)` and `(f(X₀), V)` have identical joint distributions. -/
theorem stage2ECost_monotoneRearrangement_eq {σ : ℝ} (hσ : σ ≠ 0)
    {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    stage2ECost σ (monotoneRearrangement σ f) g = stage2ECost σ f g := by
  have hlaw : ∀ h : ℝ → ℝ, Measurable h →
      stage2ECost σ h g =
        ∫⁻ p, ENNReal.ofReal ((p.1 - g (p.1 + p.2)) ^ 2)
          ∂(((stateMeasure σ).map h).prod noiseMeasure) := by
    intro h hh
    have hprod : ((stateMeasure σ).map h).prod noiseMeasure =
        (jointMeasure σ).map (Prod.map h id) := by
      rw [jointMeasure, ← Measure.map_prod_map (stateMeasure σ) noiseMeasure hh measurable_id,
        Measure.map_id]
    rw [hprod, lintegral_map (by fun_prop) (by fun_prop)]
    rfl
  rw [hlaw _ (measurable_monotoneRearrangement σ f), hlaw _ hf,
    map_monotoneRearrangement hσ hf]

/-- Monotone rearrangement leaves real-valued Stage 2 cost invariant for every measurable `g`. -/
theorem stage2Cost_monotoneRearrangement_eq {σ : ℝ} (hσ : σ ≠ 0)
    {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    stage2Cost σ (monotoneRearrangement σ f) g = stage2Cost σ f g := by
  simp only [stage2Cost, stage2ECost_monotoneRearrangement_eq hσ hf hg]

/-- Monotone rearrangement does not increase extended total Witsenhausen cost for any fixed
measurable Stage 2 policy `g`. -/
theorem witsenhausenECost_monotoneRearrangement_le (k : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    witsenhausenECost k σ (monotoneRearrangement σ f) g ≤ witsenhausenECost k σ f g := by
  rw [witsenhausenECost_eq_add k σ (measurable_monotoneRearrangement σ f) g,
    witsenhausenECost_eq_add k σ hf g, stage2ECost_monotoneRearrangement_eq hσ hf hg]
  gcongr
  exact stage1ECost_monotoneRearrangement_le k hσ hf

/-- Monotone rearrangement does not increase real-valued total Witsenhausen cost for any
finite-cost measurable pair `(f, g)`. -/
theorem witsenhausenCost_monotoneRearrangement_le (k : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfin : witsenhausenECost k σ f g ≠ ⊤) :
    witsenhausenCost k σ (monotoneRearrangement σ f) g ≤ witsenhausenCost k σ f g :=
  ENNReal.toReal_mono hfin (witsenhausenECost_monotoneRearrangement_le k hσ hf hg)

/-- Monotone rearrangement does not increase extended reduced cost `reducedECost`. -/
theorem reducedECost_monotoneRearrangement_le (k : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    {f : ℝ → ℝ} (hf : Measurable f) :
    reducedECost k σ (monotoneRearrangement σ f) ≤ reducedECost k σ f := by
  rw [reducedECost_eq_add_gaussianEMMSE k σ (measurable_monotoneRearrangement σ f),
    reducedECost_eq_add_gaussianEMMSE k σ hf, map_monotoneRearrangement hσ hf]
  gcongr
  exact stage1ECost_monotoneRearrangement_le k hσ hf

/-- Monotone rearrangement does not increase real-valued reduced cost for `f ∈ L²`. -/
theorem reducedCost_monotoneRearrangement_le (k : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    {f : ℝ → ℝ} (hfm : Measurable f) (hf : MemLp f 2 (stateMeasure σ)) :
    reducedCost k σ (monotoneRearrangement σ f) ≤ reducedCost k σ f :=
  ENNReal.toReal_mono (reducedECost_lt_top k σ hfm hf).ne
    (reducedECost_monotoneRearrangement_le k hσ hfm)

/-- **Policy Monotonicity Theorem:** for `σ ≠ 0` and any finite-cost measurable policy pair
`(f, g)`, there exists a nondecreasing (`Monotone`) Stage 1 policy `f*` achieving equal or smaller
total cost against `g` (in both `ℝ≥0∞` and `ℝ`) as well as equal or smaller reduced cost. -/
theorem exists_monotone_le_witsenhausenCost (k : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfin : witsenhausenECost k σ f g ≠ ⊤) :
    ∃ fstar : ℝ → ℝ, Monotone fstar ∧
      witsenhausenECost k σ fstar g ≤ witsenhausenECost k σ f g ∧
      witsenhausenCost k σ fstar g ≤ witsenhausenCost k σ f g ∧
      reducedECost k σ fstar ≤ reducedECost k σ f :=
  ⟨monotoneRearrangement σ f, monotone_monotoneRearrangement hσ f,
    witsenhausenECost_monotoneRearrangement_le k hσ hf hg,
    witsenhausenCost_monotoneRearrangement_le k hσ hf hg hfin,
    reducedECost_monotoneRearrangement_le k hσ hf⟩

/-- Restricting Stage 1 policies to globally `Monotone` functions does not change `optimalECost`. -/
theorem optimalECost_eq_iInf_monotone (k σ : ℝ) :
    optimalECost k σ = ⨅ (f : ℝ → ℝ) (_ : Monotone f), reducedECost k σ f := by
  by_cases hσ : σ = 0
  · subst hσ
    rw [optimalECost_zero_right]
    refine le_antisymm zero_le ?_
    refine iInf₂_le_of_le (0 : ℝ → ℝ) monotone_const ?_
    exact (reducedECost_le k 0 0 measurable_zero).trans_eq (by simp)
  · apply le_antisymm
    · exact le_iInf₂ fun f hf ↦ optimalECost_le_reducedECost k σ hf.measurable
    · refine le_iInf₂ fun f hf ↦ ?_
      refine le_trans (iInf₂_le (monotoneRearrangement σ f)
        (monotone_monotoneRearrangement hσ f)) ?_
      exact reducedECost_monotoneRearrangement_le k hσ hf

/-- Restricting Stage 1 policies to `L²` globally `Monotone` functions does not change
`optimalCost k σ`. -/
theorem optimalCost_eq_iInf_monotone (k σ : ℝ) :
    optimalCost k σ =
      ⨅ f : { f : ℝ → ℝ // Monotone f ∧ MemLp f 2 (stateMeasure σ) }, reducedCost k σ f.1 := by
  let S := { f : ℝ → ℝ // Monotone f ∧ MemLp f 2 (stateMeasure σ) }
  have : Nonempty S := ⟨⟨0, monotone_const, MemLp.zero⟩⟩
  have hbdd : BddBelow (Set.range fun f : S ↦ reducedCost k σ f.1) :=
    ⟨0, fun _ ⟨f, hf⟩ ↦ hf ▸ reducedCost_nonneg k σ f.1⟩
  apply le_antisymm
  · refine le_ciInf fun f ↦ ?_
    exact ENNReal.toReal_mono (reducedECost_lt_top k σ f.2.1.measurable f.2.2).ne
      (optimalECost_le_reducedECost k σ f.2.1.measurable)
  · by_cases hk : k = 0
    · subst hk
      have h0 : reducedECost 0 σ 0 = 0 := by
        refine le_antisymm ?_ zero_le
        refine (reducedECost_le 0 σ 0 measurable_zero).trans_eq ?_
        simp
      have hle : (⨅ f : S, reducedCost 0 σ f.1) ≤ reducedCost 0 σ 0 :=
        ciInf_le hbdd ⟨0, monotone_const, MemLp.zero⟩
      have hrc0 : reducedCost 0 σ 0 = 0 := by simp [reducedCost, h0]
      linarith [optimalCost_nonneg 0 σ]
    · rw [← ENNReal.ofReal_le_ofReal_iff (optimalCost_nonneg k σ), ofReal_optimalCost,
        optimalECost_eq_iInf_monotone k σ]
      refine le_iInf₂ fun f hfm ↦ ?_
      by_cases hfin : reducedECost k σ f = ⊤
      · rw [hfin]; exact le_top
      · have h1fin : stage1ECost k σ f ≠ ⊤ := by
          rw [reducedECost_eq_add_gaussianEMMSE k σ hfm.measurable] at hfin
          exact (ENNReal.add_ne_top.mp hfin).1
        have hfL2 : MemLp f 2 (stateMeasure σ) :=
          memLp_of_stage1ECost_ne_top hk hfm.measurable h1fin
        have hci : (⨅ g : S, reducedCost k σ g.1) ≤ reducedCost k σ f :=
          ciInf_le hbdd ⟨f, hfm, hfL2⟩
        calc
          ENNReal.ofReal (⨅ g : S, reducedCost k σ g.1)
            ≤ ENNReal.ofReal (reducedCost k σ f) := ENNReal.ofReal_le_ofReal hci
          _ = reducedECost k σ f := ENNReal.ofReal_toReal hfin

/-! ### Wu–Verdú Wasserstein–MMSE Reformulation -/

/-- Extended Wu–Verdú Wasserstein–MMSE objective for a target distribution `Q : Measure ℝ`:
`k² · W₂²(N(0, σ²), Q) + mmse(Q)` in `ℝ≥0∞`. -/
noncomputable def wuVerduEObj (k σ : ℝ) (Q : Measure ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (k ^ 2) * eWassersteinSq (stateMeasure σ) Q + gaussianEMMSE Q

/-- Real-valued Wu–Verdú Wasserstein–MMSE objective `(wuVerduEObj k σ Q).toReal`.
For every `L²` probability measure `Q` (`MemLp id 2 Q`), this equals
`k² · W₂²(N(0, σ²), Q) + mmse(Q)` (see `wuVerduObj_eq_add`). Defining it as
`(wuVerduEObj k σ Q).toReal` matches `witsenhausenCost` and `reducedCost` in `Model.lean` and
prevents silently dropping only the transport term on non-`L²` laws. -/
noncomputable def wuVerduObj (k σ : ℝ) (Q : Measure ℝ) : ℝ :=
  (wuVerduEObj k σ Q).toReal

lemma wuVerduObj_nonneg (k σ : ℝ) (Q : Measure ℝ) : 0 ≤ wuVerduObj k σ Q :=
  ENNReal.toReal_nonneg

lemma wuVerduEObj_lt_top (k σ : ℝ) {Q : Measure ℝ} [IsProbabilityMeasure Q] (hQ : MemLp id 2 Q) :
    wuVerduEObj k σ Q < ⊤ :=
  ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (eWassersteinSq_lt_top (memLp_id_stateMeasure σ 2) hQ),
      gaussianEMMSEWithVar_lt_top Q 1⟩

lemma ofReal_wuVerduObj (k σ : ℝ) {Q : Measure ℝ} [IsProbabilityMeasure Q] (hQ : MemLp id 2 Q) :
    ENNReal.ofReal (wuVerduObj k σ Q) = wuVerduEObj k σ Q :=
  ENNReal.ofReal_toReal (wuVerduEObj_lt_top k σ hQ).ne

lemma wuVerduObj_eq_add (k σ : ℝ) {Q : Measure ℝ} [IsProbabilityMeasure Q] (hQ : MemLp id 2 Q) :
    wuVerduObj k σ Q = k ^ 2 * wassersteinSq (stateMeasure σ) Q + gaussianMMSE Q := by
  have h1 : ENNReal.ofReal (k ^ 2) * eWassersteinSq (stateMeasure σ) Q ≠ ⊤ :=
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (eWassersteinSq_lt_top (memLp_id_stateMeasure σ 2) hQ)).ne
  have h2 : gaussianEMMSE Q ≠ ⊤ := (gaussianEMMSEWithVar_lt_top Q 1).ne
  rw [wuVerduObj, wuVerduEObj, ENNReal.toReal_add h1 h2, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sq_nonneg k)]
  rfl

@[simp]
lemma wuVerduObj_zero_left (σ : ℝ) (Q : Measure ℝ) :
    wuVerduObj 0 σ Q = gaussianMMSE Q := by
  simp [wuVerduObj, wuVerduEObj, gaussianMMSE, gaussianMMSEWithVar]

private lemma wuVerduEObj_dirac_zero (k : ℝ) :
    wuVerduEObj k 0 (Measure.dirac 0) = 0 := by
  have hw : eWassersteinSq (stateMeasure 0) (Measure.dirac 0) = 0 := by
    refine le_antisymm ?_ zero_le
    rw [stateMeasure_zero]
    have hcoupl : IsCoupling (Measure.dirac (0 : ℝ)) (Measure.dirac 0)
        ((Measure.dirac (0 : ℝ)).map fun x ↦ (x, x)) := by
      simpa using isCoupling_map_graph (Measure.dirac (0 : ℝ)) measurable_id
    refine (eWassersteinSq_le _ _ hcoupl).trans_eq ?_
    rw [lintegral_map (by fun_prop) (by fun_prop)]
    simp
  have hm : gaussianEMMSE (Measure.dirac 0) = 0 := by
    refine le_antisymm ?_ zero_le
    refine (gaussianEMMSEWithVar_le (Measure.dirac 0) 1 measurable_zero).trans_eq ?_
    rw [lintegral_prod _ (by fun_prop)]
    simp
  rw [wuVerduEObj, hw, hm]
  simp

/-- For `σ ≠ 0` and any probability measure `Q` on `ℝ`, the monotone transport policy
`monotoneTransport (stateMeasure σ) Q` attains the Wu–Verdú objective `wuVerduEObj k σ Q`. -/
theorem reducedECost_monotoneTransport (k : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (Q : Measure ℝ) [IsProbabilityMeasure Q] :
    reducedECost k σ (monotoneTransport (stateMeasure σ) Q) = wuVerduEObj k σ Q := by
  have : NullSingletonClass (stateMeasure σ) := nullSingletonClass_stateMeasure hσ
  rw [reducedECost_eq_add_gaussianEMMSE k σ (measurable_monotoneTransport _ _),
    map_monotoneTransport (stateMeasure σ) Q, stage1ECost_eq_mul,
    ← eWassersteinSq_eq_monotoneTransport (stateMeasure σ) Q, wuVerduEObj]

/-- For `σ ≠ 0` and any probability measure `Q` on `ℝ`, the monotone transport policy
`monotoneTransport (stateMeasure σ) Q` attains the real-valued Wu–Verdú objective
`wuVerduObj k σ Q`. -/
theorem reducedCost_monotoneTransport (k : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (Q : Measure ℝ) [IsProbabilityMeasure Q] :
    reducedCost k σ (monotoneTransport (stateMeasure σ) Q) = wuVerduObj k σ Q := by
  rw [reducedCost, wuVerduObj, reducedECost_monotoneTransport k hσ Q]

/-- **Wu–Verdú Wasserstein–MMSE Reformulation (extended-real form):** for all `k, σ : ℝ`,
`optimalECost k σ = ⨅ (Q : Measure ℝ) (_ : IsProbabilityMeasure Q), wuVerduEObj k σ Q`. -/
theorem optimalECost_eq_iInf_wuVerduEObj (k σ : ℝ) :
    optimalECost k σ =
      ⨅ (Q : Measure ℝ) (_ : IsProbabilityMeasure Q), wuVerduEObj k σ Q := by
  by_cases hσ : σ = 0
  · subst hσ
    rw [optimalECost_zero_right]
    exact le_antisymm zero_le
      (iInf₂_le_of_le (Measure.dirac 0) inferInstance (wuVerduEObj_dirac_zero k).le)
  · have : NullSingletonClass (stateMeasure σ) := nullSingletonClass_stateMeasure hσ
    apply le_antisymm
    · refine le_iInf₂ fun Q hQ ↦ ?_
      rw [← reducedECost_monotoneTransport k hσ Q]
      exact optimalECost_le_reducedECost k σ (measurable_monotoneTransport _ _)
    · refine le_iInf₂ fun f hf ↦ ?_
      have hprob : IsProbabilityMeasure ((stateMeasure σ).map f) :=
        ⟨by simp [Measure.map_apply hf MeasurableSet.univ]⟩
      refine iInf₂_le_of_le ((stateMeasure σ).map f) hprob ?_
      rw [← reducedECost_monotoneTransport k hσ ((stateMeasure σ).map f)]
      exact reducedECost_monotoneRearrangement_le k hσ hf

/-- **Wu–Verdú Wasserstein–MMSE Reformulation (real-valued `L²` form):** for all `k, σ : ℝ`,
`J*(k, σ) = ⨅ Q ∈ P₂(ℝ), (k² W₂²(N(0, σ²), Q) + mmse(Q))`. -/
theorem optimalCost_eq_iInf_wuVerduObj (k σ : ℝ) :
    optimalCost k σ =
      ⨅ Q : { Q : Measure ℝ // IsProbabilityMeasure Q ∧ MemLp id 2 Q }, wuVerduObj k σ Q.1 := by
  let P2 := { Q : Measure ℝ // IsProbabilityMeasure Q ∧ MemLp id 2 Q }
  have hdirac_prob : IsProbabilityMeasure (Measure.dirac (0 : ℝ)) := inferInstance
  have hdirac_L2 : MemLp (id : ℝ → ℝ) 2 (Measure.dirac 0) := by
    refine (memLp_top_of_bound measurable_id.aestronglyMeasurable 0 ?_).mono_exponent le_top
    simp
  have : Nonempty P2 := ⟨⟨Measure.dirac 0, hdirac_prob, hdirac_L2⟩⟩
  have hbdd : BddBelow (Set.range fun Q : P2 ↦ wuVerduObj k σ Q.1) :=
    ⟨0, fun _ ⟨Q, hQ⟩ ↦ hQ ▸ wuVerduObj_nonneg k σ Q.1⟩
  apply le_antisymm
  · refine le_ciInf fun Q ↦ ?_
    have : IsProbabilityMeasure Q.1 := Q.2.1
    rw [← ENNReal.ofReal_le_ofReal_iff (wuVerduObj_nonneg k σ Q.1), ofReal_optimalCost,
      ofReal_wuVerduObj k σ Q.2.2, optimalECost_eq_iInf_wuVerduEObj k σ]
    exact iInf₂_le Q.1 Q.2.1
  · by_cases hσ : σ = 0
    · subst hσ
      have h0 : wuVerduObj k 0 (Measure.dirac 0) = 0 := by
        simp [wuVerduObj, wuVerduEObj_dirac_zero]
      have hle : (⨅ Q : P2, wuVerduObj k 0 Q.1) ≤ wuVerduObj k 0 (Measure.dirac 0) :=
        ciInf_le hbdd ⟨Measure.dirac 0, hdirac_prob, hdirac_L2⟩
      linarith [optimalCost_nonneg k 0]
    · by_cases hk : k = 0
      · subst hk
        have h0 : wuVerduObj 0 σ (Measure.dirac 0) = 0 := by
          rw [wuVerduObj_zero_left]
          have hle := gaussianMMSE_le_variance (Measure.dirac 0) hdirac_L2
          have hv0 : Var[id; Measure.dirac (0 : ℝ)] = 0 := by simp
          linarith [gaussianMMSE_nonneg (Measure.dirac 0)]
        have hle : (⨅ Q : P2, wuVerduObj 0 σ Q.1) ≤ wuVerduObj 0 σ (Measure.dirac 0) :=
          ciInf_le hbdd ⟨Measure.dirac 0, hdirac_prob, hdirac_L2⟩
        linarith [optimalCost_nonneg 0 σ]
      · rw [← ENNReal.ofReal_le_ofReal_iff (optimalCost_nonneg k σ), ofReal_optimalCost]
        refine le_iInf₂ fun f hf ↦ ?_
        by_cases hfin : reducedECost k σ f = ⊤
        · rw [hfin]; exact le_top
        · have h1fin : stage1ECost k σ f ≠ ⊤ := by
            rw [reducedECost_eq_add_gaussianEMMSE k σ hf] at hfin
            exact (ENNReal.add_ne_top.mp hfin).1
          have hfL2 : MemLp f 2 (stateMeasure σ) := memLp_of_stage1ECost_ne_top hk hf h1fin
          have hprob : IsProbabilityMeasure ((stateMeasure σ).map f) :=
            ⟨by simp [Measure.map_apply hf MeasurableSet.univ]⟩
          have hQL2 : MemLp id 2 ((stateMeasure σ).map f) :=
            (memLp_map_measure_iff (by fun_prop) hf.aemeasurable).mpr hfL2
          have hci : (⨅ Q : P2, wuVerduObj k σ Q.1) ≤ wuVerduObj k σ ((stateMeasure σ).map f) :=
            ciInf_le hbdd ⟨(stateMeasure σ).map f, hprob, hQL2⟩
          calc
            ENNReal.ofReal (⨅ Q : P2, wuVerduObj k σ Q.1)
              ≤ ENNReal.ofReal (wuVerduObj k σ ((stateMeasure σ).map f)) :=
                ENNReal.ofReal_le_ofReal hci
            _ = wuVerduEObj k σ ((stateMeasure σ).map f) := ofReal_wuVerduObj k σ hQL2
            _ = reducedECost k σ (monotoneRearrangement σ f) :=
                (reducedECost_monotoneTransport k hσ ((stateMeasure σ).map f)).symm
            _ ≤ reducedECost k σ f := reducedECost_monotoneRearrangement_le k hσ hf

end Witsenhausen
