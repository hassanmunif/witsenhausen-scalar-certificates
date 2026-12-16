/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import control_lean.Probability.GaussianMMSE

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Witsenhausen's Counterexample: Problem Model

This file defines the mathematical formulation of Witsenhausen's (1968) two-stage stochastic
control problem on the canonical product Gaussian probability space.

## Problem Setup

Let `k, σ : ℝ` (typically `k > 0, σ > 0`). On `ℝ × ℝ` equipped with the product Gaussian measure
`(X₀, V) ~ N(0, σ²) ⊗ N(0, 1)`:
- Controller 1 observes `X₀` and chooses `u₁ = γ₁(X₀)`, yielding `X₁ = X₀ + u₁ = f(X₀)`.
- Controller 2 observes `Y = f(X₀) + V` and chooses `u₂ = g(Y)`, yielding `X₂ = f(X₀) - g(Y)`.
- The expected quadratic cost is
  `J(k, σ, f, g) = E[k² (f(X₀) - X₀)² + (f(X₀) - g(f(X₀) + V))²]`.

## Design Notes

Following Mathlib's `evariance` / `variance` convention, we define the primary cost functionals
in `ℝ≥0∞` via Lebesgue integration (`stage1ECost`, `stage2ECost`, `witsenhausenECost`) and derive
their real-valued counterparts via `ENNReal.toReal`. This ensures non-`L²` policies have extended
cost `⊤` rather than Bochner's default value `0`, keeping all infima (`reducedECost`,
`optimalAffineECost`, `optimalECost`, and their `.toReal` counterparts) faithful without extra
integrability side-conditions.

## Main Definitions

- `Witsenhausen.stateMeasure`, `Witsenhausen.noiseMeasure`, `Witsenhausen.jointMeasure`:
  the Gaussian distributions `N(0, σ²)`, `N(0, 1)`, and their product measure on `ℝ × ℝ`.
- `Witsenhausen.stage1ECost`, `Witsenhausen.stage2ECost`, `Witsenhausen.witsenhausenECost`:
  extended-real (`ℝ≥0∞`) Stage 1, Stage 2, and total expected costs.
- `Witsenhausen.stage1Cost`, `Witsenhausen.stage2Cost`, `Witsenhausen.witsenhausenCost`:
  real-valued (`ℝ`) Stage 1, Stage 2, and total expected costs.
- `Witsenhausen.reducedECost`, `Witsenhausen.reducedCost`:
  the reduced cost `J*(k, σ, f) = inf_{g measurable} J(k, σ, f, g)`.
- `Witsenhausen.IsAffinePolicy`, `Witsenhausen.optimalAffineECost`,
  `Witsenhausen.optimalAffineCost`: affine policies and their optimal cost `J*_aff(k, σ)`.
- `Witsenhausen.optimalECost`, `Witsenhausen.optimalCost`:
  the globally optimal cost `J*(k, σ)` over all measurable policy pairs.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Witsenhausen

/-! ### Gaussian Measures and Canonical Probability Space -/

/-- Distribution of the initial state `X₀ ~ N(0, σ²)`. -/
noncomputable def stateMeasure (σ : ℝ) : Measure ℝ :=
  gaussianReal 0 (.mk (σ ^ 2) (sq_nonneg σ))

/-- Distribution of the standard Gaussian channel noise `V ~ N(0, 1)`. -/
noncomputable def noiseMeasure : Measure ℝ :=
  gaussianReal 0 1

/-- Joint product distribution `(X₀, V) ~ N(0, σ²) ⊗ N(0, 1)` on `ℝ × ℝ`. -/
noncomputable def jointMeasure (σ : ℝ) : Measure (ℝ × ℝ) :=
  (stateMeasure σ).prod noiseMeasure

/-- Stage 2 noisy observation `Y = f(X₀) + V`. -/
abbrev observation (f : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  f p.1 + p.2

instance instIsProbabilityMeasureStateMeasure (σ : ℝ) :
    IsProbabilityMeasure (stateMeasure σ) := by
  unfold stateMeasure
  infer_instance

instance instIsProbabilityMeasureNoiseMeasure :
    IsProbabilityMeasure noiseMeasure := by
  unfold noiseMeasure
  infer_instance

instance instIsProbabilityMeasureJointMeasure (σ : ℝ) :
    IsProbabilityMeasure (jointMeasure σ) := by
  unfold jointMeasure
  infer_instance

@[simp]
lemma stateMeasure_neg (σ : ℝ) : stateMeasure (-σ) = stateMeasure σ := by
  unfold stateMeasure
  congr 2
  ring

@[simp]
lemma stateMeasure_zero : stateMeasure 0 = Measure.dirac 0 := by
  simp [stateMeasure]

@[simp]
lemma jointMeasure_neg (σ : ℝ) : jointMeasure (-σ) = jointMeasure σ := by
  simp [jointMeasure]

@[simp]
lemma integral_id_stateMeasure (σ : ℝ) : ∫ x, x ∂(stateMeasure σ) = 0 := by
  simp [stateMeasure]

@[simp]
lemma variance_id_stateMeasure (σ : ℝ) : Var[id; stateMeasure σ] = σ ^ 2 := by
  simp [stateMeasure]

@[simp]
lemma integral_sq_stateMeasure (σ : ℝ) : ∫ x, x ^ 2 ∂(stateMeasure σ) = σ ^ 2 := by
  have hvar := variance_id_stateMeasure σ
  rw [variance_eq_integral measurable_id.aemeasurable] at hvar
  simpa [integral_id_stateMeasure] using hvar

@[simp]
lemma integral_id_noiseMeasure : ∫ v, v ∂noiseMeasure = 0 := by
  simp [noiseMeasure]

@[simp]
lemma variance_id_noiseMeasure : Var[id; noiseMeasure] = 1 := by
  simp [noiseMeasure]

@[simp]
lemma integral_sq_noiseMeasure : ∫ v, v ^ 2 ∂noiseMeasure = 1 := by
  have hvar := variance_id_noiseMeasure
  rw [variance_eq_integral measurable_id.aemeasurable] at hvar
  simpa [integral_id_noiseMeasure] using hvar

lemma memLp_id_stateMeasure (σ : ℝ) (p : ℝ≥0) : MemLp id p (stateMeasure σ) :=
  memLp_id_gaussianReal p

lemma memLp_id_noiseMeasure (p : ℝ≥0) : MemLp id p noiseMeasure :=
  memLp_id_gaussianReal p

lemma memLp_fst_jointMeasure (σ : ℝ) (p : ℝ≥0) :
    MemLp (Prod.fst : ℝ × ℝ → ℝ) p (jointMeasure σ) :=
  (memLp_id_stateMeasure σ p).comp_fst noiseMeasure

lemma memLp_snd_jointMeasure (σ : ℝ) (p : ℝ≥0) :
    MemLp (Prod.snd : ℝ × ℝ → ℝ) p (jointMeasure σ) :=
  (memLp_id_noiseMeasure p).comp_snd (stateMeasure σ)

lemma indepFun_fst_snd_jointMeasure (σ : ℝ) :
    IndepFun (Prod.fst : ℝ × ℝ → ℝ) (Prod.snd : ℝ × ℝ → ℝ) (jointMeasure σ) :=
  indepFun_prod measurable_id measurable_id

/-! ### Cost Functionals -/

/-- Extended Stage 1 control cost `k² · E[(f(X₀) - X₀)²]` in `ℝ≥0∞`. -/
noncomputable def stage1ECost (k σ : ℝ) (f : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (k ^ 2 * (f x - x) ^ 2) ∂(stateMeasure σ)

/-- Extended Stage 2 estimation cost `E[(f(X₀) - g(f(X₀) + V))²]` in `ℝ≥0∞`. -/
noncomputable def stage2ECost (σ : ℝ) (f g : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal ((f p.1 - g (observation f p)) ^ 2) ∂(jointMeasure σ)

/-- Extended Witsenhausen total expected quadratic cost in `ℝ≥0∞`:
`E[k² (f(X₀) - X₀)² + (f(X₀) - g(f(X₀) + V))²]`. -/
noncomputable def witsenhausenECost (k σ : ℝ) (f g : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal (k ^ 2 * (f p.1 - p.1) ^ 2 + (f p.1 - g (observation f p)) ^ 2)
    ∂(jointMeasure σ)

/-- Real-valued Stage 1 control cost `k² · E[(f(X₀) - X₀)²]`. -/
noncomputable def stage1Cost (k σ : ℝ) (f : ℝ → ℝ) : ℝ :=
  (stage1ECost k σ f).toReal

/-- Real-valued Stage 2 estimation cost `E[(f(X₀) - g(f(X₀) + V))²]`. -/
noncomputable def stage2Cost (σ : ℝ) (f g : ℝ → ℝ) : ℝ :=
  (stage2ECost σ f g).toReal

/-- Real-valued Witsenhausen total expected quadratic cost `J(k, σ, f, g)`. -/
noncomputable def witsenhausenCost (k σ : ℝ) (f g : ℝ → ℝ) : ℝ :=
  (witsenhausenECost k σ f g).toReal

/-- Extended reduced cost `J*(k, σ, f) = inf_{g measurable} J(k, σ, f, g)` in `ℝ≥0∞`. -/
noncomputable def reducedECost (k σ : ℝ) (f : ℝ → ℝ) : ℝ≥0∞ :=
  ⨅ (g : ℝ → ℝ) (_ : Measurable g), witsenhausenECost k σ f g

/-- Real-valued reduced cost `J*(k, σ, f)`. -/
noncomputable def reducedCost (k σ : ℝ) (f : ℝ → ℝ) : ℝ :=
  (reducedECost k σ f).toReal

/-- A policy `f : ℝ → ℝ` is affine if `f x = a * x + b` for some `a, b : ℝ`. -/
def IsAffinePolicy (f : ℝ → ℝ) : Prop :=
  ∃ a b : ℝ, f = fun x ↦ a * x + b

/-- Extended optimal cost over affine policy pairs `(f, g)` in `ℝ≥0∞`. -/
noncomputable def optimalAffineECost (k σ : ℝ) : ℝ≥0∞ :=
  ⨅ (f : ℝ → ℝ) (_ : IsAffinePolicy f) (g : ℝ → ℝ) (_ : IsAffinePolicy g),
    witsenhausenECost k σ f g

/-- Real-valued optimal cost over affine policy pairs `J*_aff(k, σ)`. -/
noncomputable def optimalAffineCost (k σ : ℝ) : ℝ :=
  (optimalAffineECost k σ).toReal

/-- Extended globally optimal cost over all measurable policy pairs `(f, g)` in `ℝ≥0∞`. -/
noncomputable def optimalECost (k σ : ℝ) : ℝ≥0∞ :=
  ⨅ (f : ℝ → ℝ) (_ : Measurable f), reducedECost k σ f

/-- Real-valued globally optimal cost `J*(k, σ)`. -/
noncomputable def optimalCost (k σ : ℝ) : ℝ :=
  (optimalECost k σ).toReal

/-! ### Basic Properties of Costs -/

lemma stage1Cost_nonneg (k σ : ℝ) (f : ℝ → ℝ) : 0 ≤ stage1Cost k σ f :=
  ENNReal.toReal_nonneg

lemma stage2Cost_nonneg (σ : ℝ) (f g : ℝ → ℝ) : 0 ≤ stage2Cost σ f g :=
  ENNReal.toReal_nonneg

lemma witsenhausenCost_nonneg (k σ : ℝ) (f g : ℝ → ℝ) : 0 ≤ witsenhausenCost k σ f g :=
  ENNReal.toReal_nonneg

lemma reducedCost_nonneg (k σ : ℝ) (f : ℝ → ℝ) : 0 ≤ reducedCost k σ f :=
  ENNReal.toReal_nonneg

lemma optimalAffineCost_nonneg (k σ : ℝ) : 0 ≤ optimalAffineCost k σ :=
  ENNReal.toReal_nonneg

lemma optimalCost_nonneg (k σ : ℝ) : 0 ≤ optimalCost k σ :=
  ENNReal.toReal_nonneg

lemma stage1ECost_eq_mul (k σ : ℝ) (f : ℝ → ℝ) :
    stage1ECost k σ f =
      ENNReal.ofReal (k ^ 2) * ∫⁻ x, ENNReal.ofReal ((f x - x) ^ 2) ∂(stateMeasure σ) := by
  simp only [stage1ECost, ENNReal.ofReal_mul (sq_nonneg k)]
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

lemma witsenhausenECost_eq_add (k σ : ℝ) {f : ℝ → ℝ} (hf : Measurable f) (g : ℝ → ℝ) :
    witsenhausenECost k σ f g = stage1ECost k σ f + stage2ECost σ f g := by
  unfold witsenhausenECost stage1ECost stage2ECost
  have h1m : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (k ^ 2 * (f p.1 - p.1) ^ 2) := by
    fun_prop
  calc
    ∫⁻ p, ENNReal.ofReal (k ^ 2 * (f p.1 - p.1) ^ 2 + (f p.1 - g (observation f p)) ^ 2)
        ∂(jointMeasure σ)
      = ∫⁻ p, (ENNReal.ofReal (k ^ 2 * (f p.1 - p.1) ^ 2) +
          ENNReal.ofReal ((f p.1 - g (observation f p)) ^ 2)) ∂(jointMeasure σ) := by
        congr 1; ext p
        exact ENNReal.ofReal_add (by positivity) (by positivity)
    _ = (∫⁻ p, ENNReal.ofReal (k ^ 2 * (f p.1 - p.1) ^ 2) ∂(jointMeasure σ)) +
          ∫⁻ p, ENNReal.ofReal ((f p.1 - g (observation f p)) ^ 2) ∂(jointMeasure σ) :=
        lintegral_add_left h1m _
    _ = (∫⁻ x, ENNReal.ofReal (k ^ 2 * (f x - x) ^ 2) ∂(stateMeasure σ)) +
          ∫⁻ p, ENNReal.ofReal ((f p.1 - g (observation f p)) ^ 2) ∂(jointMeasure σ) := by
        congr 1
        rw [jointMeasure, lintegral_prod _ h1m.aemeasurable]
        simp

lemma stage1Cost_eq_integral (k σ : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    stage1Cost k σ f = k ^ 2 * ∫ x, (f x - x) ^ 2 ∂(stateMeasure σ) := by
  rw [stage1Cost, stage1ECost, ← integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun _ ↦ by positivity) (by fun_prop), integral_const_mul]

lemma stage2Cost_eq_integral (σ : ℝ) {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    stage2Cost σ f g = ∫ p, (f p.1 - g (observation f p)) ^ 2 ∂(jointMeasure σ) := by
  rw [stage2Cost, stage2ECost, ← integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun _ ↦ by positivity) (by fun_prop)]

lemma witsenhausenCost_eq_integral (k σ : ℝ) {f g : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    witsenhausenCost k σ f g =
      ∫ p, (k ^ 2 * (f p.1 - p.1) ^ 2 + (f p.1 - g (observation f p)) ^ 2) ∂(jointMeasure σ) := by
  rw [witsenhausenCost, witsenhausenECost, ← integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun _ ↦ by positivity) (by fun_prop)]

lemma stage1ECost_lt_top (k σ : ℝ) {f : ℝ → ℝ} (hf : MemLp f 2 (stateMeasure σ)) :
    stage1ECost k σ f < ⊤ := by
  have hint : Integrable (fun x ↦ k ^ 2 * (f x - x) ^ 2) (stateMeasure σ) :=
    ((hf.sub (memLp_id_stateMeasure σ 2)).integrable_sq).const_mul (k ^ 2)
  rw [stage1ECost, ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ by positivity)]
  exact ENNReal.ofReal_lt_top

lemma stage2ECost_lt_top (σ : ℝ) {f g : ℝ → ℝ}
    (hf : MemLp f 2 (stateMeasure σ))
    (hg : MemLp (fun p ↦ g (observation f p)) 2 (jointMeasure σ)) :
    stage2ECost σ f g < ⊤ := by
  have hf' : MemLp (fun p : ℝ × ℝ ↦ f p.1) 2 (jointMeasure σ) := hf.comp_fst noiseMeasure
  have hint : Integrable (fun p ↦ (f p.1 - g (observation f p)) ^ 2) (jointMeasure σ) :=
    (hf'.sub hg).integrable_sq
  rw [stage2ECost, ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ by positivity)]
  exact ENNReal.ofReal_lt_top

lemma witsenhausenECost_lt_top (k σ : ℝ) {f g : ℝ → ℝ}
    (hfm : Measurable f) (hf : MemLp f 2 (stateMeasure σ))
    (hg : MemLp (fun p ↦ g (observation f p)) 2 (jointMeasure σ)) :
    witsenhausenECost k σ f g < ⊤ := by
  rw [witsenhausenECost_eq_add k σ hfm g]
  exact ENNReal.add_lt_top.mpr ⟨stage1ECost_lt_top k σ hf, stage2ECost_lt_top σ hf hg⟩

/-- For `k ≠ 0`, finite extended Stage 1 cost forces `f ∈ L²(N(0, σ²))`. -/
lemma memLp_of_stage1ECost_ne_top {k σ : ℝ} (hk : k ≠ 0) {f : ℝ → ℝ} (hf : Measurable f)
    (hfin : stage1ECost k σ f ≠ ⊤) :
    MemLp f 2 (stateMeasure σ) := by
  have hk2 : ENNReal.ofReal (k ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero hk)).ne'
  rw [stage1ECost_eq_mul] at hfin
  have hlt : ∫⁻ x, ENNReal.ofReal ((f x - x) ^ 2) ∂(stateMeasure σ) < ⊤ := by
    by_contra hnot
    have htop : ∫⁻ x, ENNReal.ofReal ((f x - x) ^ 2) ∂(stateMeasure σ) = ⊤ :=
      top_le_iff.mp (not_lt.mp hnot)
    rw [htop, ENNReal.mul_top hk2] at hfin
    exact hfin rfl
  have hsub_int : Integrable (fun x : ℝ ↦ (f x - x) ^ 2) (stateMeasure σ) := by
    refine ⟨(by fun_prop : Measurable fun x : ℝ ↦ (f x - x) ^ 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have heq : (fun x : ℝ ↦ ‖(f x - x) ^ 2‖ₑ) = fun x ↦ ENNReal.ofReal ((f x - x) ^ 2) := by
      ext x; rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
    rwa [heq]
  have hsub_L2 : MemLp (fun x : ℝ ↦ f x - x) 2 (stateMeasure σ) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mpr hsub_int
  have hadd : f = (fun x : ℝ ↦ f x - x) + id := by ext x; simp
  rw [hadd]
  exact hsub_L2.add (memLp_id_stateMeasure σ 2)

/-- For `k ≠ 0`, finite extended total cost forces `f ∈ L²(N(0, σ²))` and
`g(f(X₀) + V) ∈ L²(jointMeasure σ)`. -/
lemma memLp_of_witsenhausenECost_ne_top {k σ : ℝ} (hk : k ≠ 0)
    {f g : ℝ → ℝ} (hfm : Measurable f) (hgm : Measurable g)
    (hfin : witsenhausenECost k σ f g ≠ ⊤) :
    MemLp f 2 (stateMeasure σ) ∧
      MemLp (fun p ↦ g (observation f p)) 2 (jointMeasure σ) := by
  rw [witsenhausenECost_eq_add k σ hfm g] at hfin
  obtain ⟨h1fin, h2fin⟩ := ENNReal.add_ne_top.mp hfin
  have hf_L2 : MemLp f 2 (stateMeasure σ) := memLp_of_stage1ECost_ne_top hk hfm h1fin
  have h2lt : ∫⁻ p, ENNReal.ofReal ((f p.1 - g (observation f p)) ^ 2) ∂(jointMeasure σ) < ⊤ :=
    lt_top_iff_ne_top.mpr h2fin
  have hsub2_int : Integrable (fun p : ℝ × ℝ ↦ (f p.1 - g (observation f p)) ^ 2)
      (jointMeasure σ) := by
    refine ⟨(by fun_prop : Measurable fun p : ℝ × ℝ ↦
      (f p.1 - g (observation f p)) ^ 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have heq : (fun p : ℝ × ℝ ↦ ‖(f p.1 - g (observation f p)) ^ 2‖ₑ) =
        fun p ↦ ENNReal.ofReal ((f p.1 - g (observation f p)) ^ 2) := by
      ext p; rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
    rwa [heq]
  have hg_L2 : MemLp (fun p : ℝ × ℝ ↦ g (observation f p)) 2 (jointMeasure σ) := by
    have hsub : MemLp (fun p : ℝ × ℝ ↦ f p.1 - g (observation f p)) 2 (jointMeasure σ) :=
      (memLp_two_iff_integrable_sq (by fun_prop)).mpr hsub2_int
    have hfP : MemLp (fun p : ℝ × ℝ ↦ f p.1) 2 (jointMeasure σ) := hf_L2.comp_fst noiseMeasure
    have heq : (fun p : ℝ × ℝ ↦ g (observation f p)) =
        (fun p ↦ f p.1) - (fun p ↦ f p.1 - g (observation f p)) := by
      ext p; simp
    rw [heq]
    exact hfP.sub hsub
  exact ⟨hf_L2, hg_L2⟩

lemma ofReal_witsenhausenCost {k σ : ℝ} {f g : ℝ → ℝ} (h : witsenhausenECost k σ f g ≠ ⊤) :
    ENNReal.ofReal (witsenhausenCost k σ f g) = witsenhausenECost k σ f g :=
  ENNReal.ofReal_toReal h

lemma witsenhausenCost_eq_add (k σ : ℝ) {f g : ℝ → ℝ} (hf : Measurable f)
    (h1 : stage1ECost k σ f ≠ ⊤) (h2 : stage2ECost σ f g ≠ ⊤) :
    witsenhausenCost k σ f g = stage1Cost k σ f + stage2Cost σ f g := by
  rw [witsenhausenCost, witsenhausenECost_eq_add k σ hf g, ENNReal.toReal_add h1 h2,
    stage1Cost, stage2Cost]

lemma witsenhausenCost_eq_add_of_memLp (k σ : ℝ) {f g : ℝ → ℝ}
    (hfm : Measurable f) (hf : MemLp f 2 (stateMeasure σ))
    (hg : MemLp (fun p ↦ g (observation f p)) 2 (jointMeasure σ)) :
    witsenhausenCost k σ f g = stage1Cost k σ f + stage2Cost σ f g :=
  witsenhausenCost_eq_add k σ hfm (stage1ECost_lt_top k σ hf).ne (stage2ECost_lt_top σ hf hg).ne

@[simp]
lemma stage1ECost_zero (k σ : ℝ) : stage1ECost k σ 0 = ENNReal.ofReal (k ^ 2 * σ ^ 2) := by
  have h1 : stage1ECost k σ 0 ≠ ⊤ :=
    (stage1ECost_lt_top k σ (MemLp.zero (p := 2) (μ := stateMeasure σ))).ne
  rw [← ENNReal.ofReal_toReal h1, ← stage1Cost, stage1Cost_eq_integral k σ measurable_zero]
  simp [integral_sq_stateMeasure]

@[simp]
lemma stage2ECost_zero (σ : ℝ) : stage2ECost σ 0 0 = 0 := by
  simp [stage2ECost]

@[simp]
lemma witsenhausenECost_zero (k σ : ℝ) :
    witsenhausenECost k σ 0 0 = ENNReal.ofReal (k ^ 2 * σ ^ 2) := by
  rw [witsenhausenECost_eq_add k σ measurable_zero 0, stage1ECost_zero, stage2ECost_zero, add_zero]

@[simp]
lemma witsenhausenCost_zero (k σ : ℝ) : witsenhausenCost k σ 0 0 = k ^ 2 * σ ^ 2 := by
  rw [witsenhausenCost, witsenhausenECost_zero, ENNReal.toReal_ofReal (by positivity)]

/-! ### Reduced Cost, Affine Policies, and Optimal Costs -/

lemma reducedECost_le (k σ : ℝ) (f : ℝ → ℝ) {g : ℝ → ℝ} (hg : Measurable g) :
    reducedECost k σ f ≤ witsenhausenECost k σ f g :=
  iInf₂_le g hg

lemma reducedECost_lt_top (k σ : ℝ) {f : ℝ → ℝ}
    (hfm : Measurable f) (hf : MemLp f 2 (stateMeasure σ)) :
    reducedECost k σ f < ⊤ := by
  refine lt_of_le_of_lt (reducedECost_le k σ f measurable_const (g := 0)) ?_
  exact witsenhausenECost_lt_top k σ hfm hf (MemLp.zero (p := 2) (μ := jointMeasure σ))

lemma reducedCost_le (k σ : ℝ) {f g : ℝ → ℝ}
    (hg : Measurable g) (hfin : witsenhausenECost k σ f g ≠ ⊤) :
    reducedCost k σ f ≤ witsenhausenCost k σ f g :=
  ENNReal.toReal_mono hfin (reducedECost_le k σ f hg)

lemma isAffinePolicy_affine (a b : ℝ) : IsAffinePolicy (fun x ↦ a * x + b) :=
  ⟨a, b, rfl⟩

lemma isAffinePolicy_zero : IsAffinePolicy 0 :=
  ⟨0, 0, by ext x; simp⟩

lemma IsAffinePolicy.measurable {f : ℝ → ℝ} (hf : IsAffinePolicy f) : Measurable f := by
  rcases hf with ⟨a, b, rfl⟩
  fun_prop

lemma IsAffinePolicy.memLp_stateMeasure (σ : ℝ) {f : ℝ → ℝ} (hf : IsAffinePolicy f) (p : ℝ≥0) :
    MemLp f p (stateMeasure σ) := by
  rcases hf with ⟨a, b, rfl⟩
  exact ((memLp_id_stateMeasure σ p).const_mul a).add (memLp_const b)

lemma witsenhausenECost_affine_lt_top (k σ a b c d : ℝ) :
    witsenhausenECost k σ (fun x ↦ a * x + b) (fun y ↦ c * y + d) < ⊤ := by
  have hf : MemLp (fun x : ℝ ↦ a * x + b) 2 (stateMeasure σ) :=
    (isAffinePolicy_affine a b).memLp_stateMeasure σ 2
  have hobs : MemLp (observation (fun x ↦ a * x + b)) 2 (jointMeasure σ) :=
    (hf.comp_fst noiseMeasure).add (memLp_snd_jointMeasure σ 2)
  have hg : MemLp (fun p ↦ c * observation (fun x ↦ a * x + b) p + d) 2 (jointMeasure σ) :=
    (hobs.const_mul c).add (memLp_const d)
  exact witsenhausenECost_lt_top k σ (by fun_prop) hf hg

lemma optimalAffineECost_eq_iInf (k σ : ℝ) :
    optimalAffineECost k σ =
      ⨅ (a : ℝ) (b : ℝ) (c : ℝ) (d : ℝ),
        witsenhausenECost k σ (fun x ↦ a * x + b) (fun y ↦ c * y + d) := by
  apply le_antisymm
  · refine le_iInf fun a ↦ le_iInf fun b ↦ le_iInf fun c ↦ le_iInf fun d ↦ ?_
    exact iInf₂_le_of_le (fun x ↦ a * x + b) (isAffinePolicy_affine a b)
      (iInf₂_le (fun y ↦ c * y + d) (isAffinePolicy_affine c d))
  · refine le_iInf₂ fun f hf ↦ le_iInf₂ fun g hg ↦ ?_
    rcases hf with ⟨a, b, rfl⟩
    rcases hg with ⟨c, d, rfl⟩
    exact iInf_le_of_le a (iInf_le_of_le b (iInf_le_of_le c (iInf_le _ d)))

lemma optimalAffineECost_le_of_isAffine (k σ : ℝ) {f g : ℝ → ℝ}
    (hf : IsAffinePolicy f) (hg : IsAffinePolicy g) :
    optimalAffineECost k σ ≤ witsenhausenECost k σ f g :=
  iInf₂_le_of_le f hf (iInf₂_le g hg)

lemma optimalAffineECost_le (k σ a b c d : ℝ) :
    optimalAffineECost k σ ≤ witsenhausenECost k σ (fun x ↦ a * x + b) (fun y ↦ c * y + d) :=
  optimalAffineECost_le_of_isAffine k σ (isAffinePolicy_affine a b) (isAffinePolicy_affine c d)

lemma optimalAffineECost_lt_top (k σ : ℝ) : optimalAffineECost k σ < ⊤ :=
  lt_of_le_of_lt (optimalAffineECost_le_of_isAffine k σ isAffinePolicy_zero isAffinePolicy_zero)
    (by simp)

lemma ofReal_optimalAffineCost (k σ : ℝ) :
    ENNReal.ofReal (optimalAffineCost k σ) = optimalAffineECost k σ :=
  ENNReal.ofReal_toReal (optimalAffineECost_lt_top k σ).ne

lemma optimalAffineCost_le (k σ a b c d : ℝ) :
    optimalAffineCost k σ ≤ witsenhausenCost k σ (fun x ↦ a * x + b) (fun y ↦ c * y + d) :=
  ENNReal.toReal_mono (witsenhausenECost_affine_lt_top k σ a b c d).ne
    (optimalAffineECost_le k σ a b c d)

lemma optimalAffineCost_eq_iInf (k σ : ℝ) :
    optimalAffineCost k σ =
      ⨅ (a : ℝ) (b : ℝ) (c : ℝ) (d : ℝ),
        witsenhausenCost k σ (fun x ↦ a * x + b) (fun y ↦ c * y + d) := by
  rw [← ENNReal.ofReal_eq_ofReal_iff (optimalAffineCost_nonneg k σ)
    (Real.iInf_nonneg fun a ↦ Real.iInf_nonneg fun b ↦
      Real.iInf_nonneg fun c ↦ Real.iInf_nonneg fun d ↦ witsenhausenCost_nonneg ..)]
  simp_rw [ofReal_optimalAffineCost, optimalAffineECost_eq_iInf, ENNReal.ofReal_iInf,
    ofReal_witsenhausenCost (witsenhausenECost_affine_lt_top k σ _ _ _ _).ne]

lemma optimalECost_le_reducedECost (k σ : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    optimalECost k σ ≤ reducedECost k σ f :=
  iInf₂_le f hf

lemma optimalECost_le (k σ : ℝ) {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    optimalECost k σ ≤ witsenhausenECost k σ f g :=
  (optimalECost_le_reducedECost k σ hf).trans (reducedECost_le k σ f hg)

lemma optimalECost_le_optimalAffineECost (k σ : ℝ) :
    optimalECost k σ ≤ optimalAffineECost k σ :=
  le_iInf₂ fun _ hf ↦ le_iInf₂ fun _ hg ↦ optimalECost_le k σ hf.measurable hg.measurable

lemma optimalECost_lt_top (k σ : ℝ) : optimalECost k σ < ⊤ :=
  lt_of_le_of_lt (optimalECost_le_optimalAffineECost k σ) (optimalAffineECost_lt_top k σ)

lemma ofReal_optimalCost (k σ : ℝ) :
    ENNReal.ofReal (optimalCost k σ) = optimalECost k σ :=
  ENNReal.ofReal_toReal (optimalECost_lt_top k σ).ne

lemma optimalCost_le_optimalAffineCost (k σ : ℝ) :
    optimalCost k σ ≤ optimalAffineCost k σ :=
  ENNReal.toReal_mono (optimalAffineECost_lt_top k σ).ne
    (optimalECost_le_optimalAffineECost k σ)

lemma optimalCost_le (k σ : ℝ) {f g : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hfin : witsenhausenECost k σ f g ≠ ⊤) :
    optimalCost k σ ≤ witsenhausenCost k σ f g :=
  ENNReal.toReal_mono hfin (optimalECost_le k σ hf hg)

lemma optimalCost_lt_optimalAffineCost_of_lt (k σ : ℝ) {f g : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hfin : witsenhausenECost k σ f g ≠ ⊤)
    (hlt : witsenhausenCost k σ f g < optimalAffineCost k σ) :
    optimalCost k σ < optimalAffineCost k σ :=
  lt_of_le_of_lt (optimalCost_le k σ hf hg hfin) hlt

@[simp]
lemma witsenhausenECost_neg_left (k σ : ℝ) (f g : ℝ → ℝ) :
    witsenhausenECost (-k) σ f g = witsenhausenECost k σ f g := by
  simp [witsenhausenECost]

@[simp]
lemma witsenhausenECost_neg_right (k σ : ℝ) (f g : ℝ → ℝ) :
    witsenhausenECost k (-σ) f g = witsenhausenECost k σ f g := by
  simp [witsenhausenECost]

@[simp]
lemma reducedECost_neg_left (k σ : ℝ) (f : ℝ → ℝ) :
    reducedECost (-k) σ f = reducedECost k σ f := by
  simp [reducedECost]

@[simp]
lemma reducedECost_neg_right (k σ : ℝ) (f : ℝ → ℝ) :
    reducedECost k (-σ) f = reducedECost k σ f := by
  simp [reducedECost]

@[simp]
lemma optimalAffineECost_neg_left (k σ : ℝ) :
    optimalAffineECost (-k) σ = optimalAffineECost k σ := by
  simp [optimalAffineECost]

@[simp]
lemma optimalAffineECost_neg_right (k σ : ℝ) :
    optimalAffineECost k (-σ) = optimalAffineECost k σ := by
  simp [optimalAffineECost]

@[simp]
lemma optimalAffineCost_neg_left (k σ : ℝ) :
    optimalAffineCost (-k) σ = optimalAffineCost k σ := by
  simp [optimalAffineCost]

@[simp]
lemma optimalAffineCost_neg_right (k σ : ℝ) :
    optimalAffineCost k (-σ) = optimalAffineCost k σ := by
  simp [optimalAffineCost]

@[simp]
lemma optimalECost_neg_left (k σ : ℝ) :
    optimalECost (-k) σ = optimalECost k σ := by
  simp [optimalECost]

@[simp]
lemma optimalECost_neg_right (k σ : ℝ) :
    optimalECost k (-σ) = optimalECost k σ := by
  simp [optimalECost]

@[simp]
lemma optimalCost_neg_left (k σ : ℝ) :
    optimalCost (-k) σ = optimalCost k σ := by
  simp [optimalCost]

@[simp]
lemma optimalCost_neg_right (k σ : ℝ) :
    optimalCost k (-σ) = optimalCost k σ := by
  simp [optimalCost]

@[simp]
lemma optimalAffineECost_zero_left (σ : ℝ) : optimalAffineECost 0 σ = 0 :=
  le_antisymm
    ((optimalAffineECost_le_of_isAffine 0 σ isAffinePolicy_zero isAffinePolicy_zero).trans_eq
      (by simp))
    zero_le

@[simp]
lemma optimalAffineCost_zero_left (σ : ℝ) : optimalAffineCost 0 σ = 0 := by
  simp [optimalAffineCost]

@[simp]
lemma optimalAffineECost_zero_right (k : ℝ) : optimalAffineECost k 0 = 0 :=
  le_antisymm
    ((optimalAffineECost_le_of_isAffine k 0 isAffinePolicy_zero isAffinePolicy_zero).trans_eq
      (by simp))
    zero_le

@[simp]
lemma optimalAffineCost_zero_right (k : ℝ) : optimalAffineCost k 0 = 0 := by
  simp [optimalAffineCost]

@[simp]
lemma optimalECost_zero_left (σ : ℝ) : optimalECost 0 σ = 0 :=
  le_antisymm
    ((optimalECost_le_optimalAffineECost 0 σ).trans_eq (optimalAffineECost_zero_left σ))
    zero_le

@[simp]
lemma optimalCost_zero_left (σ : ℝ) : optimalCost 0 σ = 0 := by
  simp [optimalCost]

@[simp]
lemma optimalECost_zero_right (k : ℝ) : optimalECost k 0 = 0 :=
  le_antisymm
    ((optimalECost_le_optimalAffineECost k 0).trans_eq (optimalAffineECost_zero_right k))
    zero_le

@[simp]
lemma optimalCost_zero_right (k : ℝ) : optimalCost k 0 = 0 := by
  simp [optimalCost]

/-! ### MMSE Reduction of the Reduced Cost -/

/-- Extended reduced cost decomposes into Stage 1 control cost plus the Gaussian MMSE of the law
of `X₁ = f(X₀)`. -/
theorem reducedECost_eq_add_gaussianEMMSE (k σ : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    reducedECost k σ f = stage1ECost k σ f + gaussianEMMSE ((stateMeasure σ).map f) := by
  unfold reducedECost
  simp_rw [witsenhausenECost_eq_add k σ hf]
  have hpush : ∀ g : ℝ → ℝ,
      (⨅ (_ : Measurable g), (stage1ECost k σ f + stage2ECost σ f g)) =
        stage1ECost k σ f + ⨅ (_ : Measurable g), stage2ECost σ f g := fun g ↦ by
    by_cases hg : Measurable g <;> simp [hg]
  simp_rw [hpush, ← ENNReal.add_iInf]
  congr 1
  exact (gaussianEMMSEWithVar_map (stateMeasure σ) hf 1).symm

/-- For `f ∈ L²(N(0, σ²))`, the real-valued reduced cost is
`J*(k, σ, f) = k² E[(f(X₀) - X₀)²] + mmse(f(X₀))`. -/
theorem reducedCost_eq_add_gaussianMMSE (k σ : ℝ) {f : ℝ → ℝ}
    (hfm : Measurable f) (hf : MemLp f 2 (stateMeasure σ)) :
    reducedCost k σ f = stage1Cost k σ f + gaussianMMSE ((stateMeasure σ).map f) := by
  have : IsProbabilityMeasure ((stateMeasure σ).map f) :=
    ⟨by simp [Measure.map_apply hfm MeasurableSet.univ]⟩
  have h1 : stage1ECost k σ f ≠ ⊤ := (stage1ECost_lt_top k σ hf).ne
  have h2 : gaussianEMMSE ((stateMeasure σ).map f) ≠ ⊤ :=
    (gaussianEMMSEWithVar_lt_top ((stateMeasure σ).map f) 1).ne
  rw [reducedCost, reducedECost_eq_add_gaussianEMMSE k σ hfm, ENNReal.toReal_add h1 h2]
  rfl

/-- For `f ∈ L²(N(0, σ²))`, the explicit Gaussian Bayes estimator of `f(X₀)` attains
`reducedECost k σ f`. -/
theorem reducedECost_eq_bayesEstimator (k σ : ℝ) {f : ℝ → ℝ}
    (hfm : Measurable f) (hf : MemLp f 2 (stateMeasure σ)) :
    reducedECost k σ f =
      witsenhausenECost k σ f (gaussianBayesEstimator ((stateMeasure σ).map f)) := by
  have : IsProbabilityMeasure ((stateMeasure σ).map f) :=
    ⟨by simp [Measure.map_apply hfm MeasurableSet.univ]⟩
  have hf_map : MemLp id 2 ((stateMeasure σ).map f) :=
    (memLp_map_measure_iff (by fun_prop) hfm.aemeasurable).mpr hf
  rw [reducedECost_eq_add_gaussianEMMSE k σ hfm, witsenhausenECost_eq_add k σ hfm,
    gaussianEMMSE_eq_bayesEstimator ((stateMeasure σ).map f) hf_map]
  congr 1
  have hprod : ((stateMeasure σ).map f).prod noiseMeasure =
      (jointMeasure σ).map (Prod.map f id) := by
    rw [jointMeasure, ← Measure.map_prod_map (stateMeasure σ) noiseMeasure hfm measurable_id,
      Measure.map_id]
  change ∫⁻ p, ENNReal.ofReal
      ((p.1 - gaussianBayesEstimator ((stateMeasure σ).map f) (p.1 + p.2)) ^ 2)
      ∂(((stateMeasure σ).map f).prod noiseMeasure) = _
  rw [hprod, lintegral_map (by fun_prop) (by fun_prop)]
  rfl

/-- For `f ∈ L²(N(0, σ²))`, the explicit Gaussian Bayes estimator of `f(X₀)` attains
`reducedCost k σ f`. -/
theorem reducedCost_eq_bayesEstimator (k σ : ℝ) {f : ℝ → ℝ}
    (hfm : Measurable f) (hf : MemLp f 2 (stateMeasure σ)) :
    reducedCost k σ f =
      witsenhausenCost k σ f (gaussianBayesEstimator ((stateMeasure σ).map f)) := by
  rw [reducedCost, witsenhausenCost, reducedECost_eq_bayesEstimator k σ hfm hf]

end Witsenhausen
