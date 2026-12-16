/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import control_lean.Witsenhausen.Model

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Witsenhausen's Counterexample: Optimal Affine Cost

This file computes the exact closed-form cost of arbitrary affine policy pairs
`f(x) = a * x + b`, `g(y) = c * y + d` in Witsenhausen's problem, shows that translation offsets
`b, d` can be set to `0` without increasing cost, derives the exact one-dimensional infimum
representation
`J*_aff(k, σ) = ⨅ a : ℝ, (k² σ² (a - 1)² + a² σ² / (a² σ² + 1))`,
and establishes clean algebraic lower and upper bounds on `J*_aff(k, σ)`.

## Main Results

- `Witsenhausen.stage1Cost_affine`, `Witsenhausen.stage2Cost_affine`,
  `Witsenhausen.witsenhausenCost_affine`: exact closed-form cost of affine policies.
- `Witsenhausen.witsenhausenCost_linear_le_affine`: setting `b = d = 0` never increases cost.
- `Witsenhausen.affineReducedObj`: the 1D objective `k² σ² (a - 1)² + a² σ² / (a² σ² + 1)`.
- `Witsenhausen.reducedCost_linear`: `reducedCost k σ (fun x ↦ a * x) = affineReducedObj k σ a`.
- `Witsenhausen.optimalAffineCost_eq_iInf_affineReducedObj`:
  `optimalAffineCost k σ = ⨅ a : ℝ, affineReducedObj k σ a`.
- `Witsenhausen.lowerBound_le_optimalAffineCost`:
  `k² σ² / (k² (σ² + 1) + 1) ≤ optimalAffineCost k σ`.
- `Witsenhausen.min_le_optimalAffineCost`:
  for any `t ∈ [0, 1]`, `min (k² σ² (1 - t)²) (t² σ² / (t² σ² + 1)) ≤ optimalAffineCost k σ`.
- `Witsenhausen.optimalAffineCost_le_min`:
  `optimalAffineCost k σ ≤ min (k² σ²) (σ² / (σ² + 1))`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Witsenhausen

/-! ### Exact Closed-Form Cost of Affine Policies -/

/-- Exact expectation of `(α * x + β)²` under `stateMeasure σ = N(0, σ²)`. -/
lemma integral_affine_sq_stateMeasure (σ α β : ℝ) :
    ∫ x, (α * x + β) ^ 2 ∂(stateMeasure σ) = α ^ 2 * σ ^ 2 + β ^ 2 := by
  have hX : MemLp id 2 (stateMeasure σ) := memLp_id_stateMeasure σ 2
  have h1 : Integrable (fun x : ℝ ↦ α ^ 2 * x ^ 2) (stateMeasure σ) :=
    hX.integrable_sq.const_mul (α ^ 2)
  have h2 : Integrable (fun x : ℝ ↦ (2 * α * β) * x) (stateMeasure σ) :=
    (hX.integrable one_le_two).const_mul (2 * α * β)
  have h3 : Integrable (fun _ : ℝ ↦ β ^ 2) (stateMeasure σ) := integrable_const (β ^ 2)
  have h12 : Integrable (fun x : ℝ ↦ α ^ 2 * x ^ 2 + (2 * α * β) * x) (stateMeasure σ) :=
    h1.add h2
  have hexpand : (fun x : ℝ ↦ (α * x + β) ^ 2) =
      fun x ↦ α ^ 2 * x ^ 2 + (2 * α * β) * x + β ^ 2 := by
    ext x; ring
  rw [hexpand, integral_add h12 h3, integral_add h1 h2, integral_const_mul, integral_const_mul,
    integral_sq_stateMeasure, integral_id_stateMeasure, integral_const]
  simp

/-- Exact expectation of `(α * X₀ + β * V + γ)²` under `jointMeasure σ = N(0, σ²) ⊗ N(0, 1)`. -/
lemma integral_affine_sq_jointMeasure (σ α β γ : ℝ) :
    ∫ p, (α * p.1 + β * p.2 + γ) ^ 2 ∂(jointMeasure σ) =
      α ^ 2 * σ ^ 2 + β ^ 2 + γ ^ 2 := by
  set P := jointMeasure σ
  have hX : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 P := memLp_fst_jointMeasure σ 2
  have hV : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 P := memLp_snd_jointMeasure σ 2
  have h1 : Integrable (fun p : ℝ × ℝ ↦ α ^ 2 * p.1 ^ 2) P := hX.integrable_sq.const_mul _
  have h2 : Integrable (fun p : ℝ × ℝ ↦ β ^ 2 * p.2 ^ 2) P := hV.integrable_sq.const_mul _
  have h3 : Integrable (fun _ : ℝ × ℝ ↦ γ ^ 2) P := integrable_const _
  have h4 : Integrable (fun p : ℝ × ℝ ↦ (2 * α * β) * (p.1 * p.2)) P :=
    (memLp_one_iff_integrable.mp (hX.mul hV)).const_mul _
  have h5 : Integrable (fun p : ℝ × ℝ ↦ (2 * α * γ) * p.1) P :=
    (hX.integrable one_le_two).const_mul _
  have h6 : Integrable (fun p : ℝ × ℝ ↦ (2 * β * γ) * p.2) P :=
    (hV.integrable one_le_two).const_mul _
  have h12 : Integrable (fun p : ℝ × ℝ ↦ α ^ 2 * p.1 ^ 2 + β ^ 2 * p.2 ^ 2) P := h1.add h2
  have h123 : Integrable (fun p : ℝ × ℝ ↦
      α ^ 2 * p.1 ^ 2 + β ^ 2 * p.2 ^ 2 + γ ^ 2) P := h12.add h3
  have h1234 : Integrable (fun p : ℝ × ℝ ↦
      α ^ 2 * p.1 ^ 2 + β ^ 2 * p.2 ^ 2 + γ ^ 2 + (2 * α * β) * (p.1 * p.2)) P := h123.add h4
  have h12345 : Integrable (fun p : ℝ × ℝ ↦
      α ^ 2 * p.1 ^ 2 + β ^ 2 * p.2 ^ 2 + γ ^ 2 +
        (2 * α * β) * (p.1 * p.2) + (2 * α * γ) * p.1) P := h1234.add h5
  have hexpand : (fun p : ℝ × ℝ ↦ (α * p.1 + β * p.2 + γ) ^ 2) = fun p ↦
      α ^ 2 * p.1 ^ 2 + β ^ 2 * p.2 ^ 2 + γ ^ 2 +
        (2 * α * β) * (p.1 * p.2) + (2 * α * γ) * p.1 + (2 * β * γ) * p.2 := by
    ext p; ring
  have hEX2 : ∫ p : ℝ × ℝ, p.1 ^ 2 ∂P = σ ^ 2 := by
    rw [show P = (stateMeasure σ).prod noiseMeasure from rfl, integral_prod _ hX.integrable_sq]
    simp [integral_sq_stateMeasure]
  have hEV2 : ∫ p : ℝ × ℝ, p.2 ^ 2 ∂P = 1 := by
    rw [show P = (stateMeasure σ).prod noiseMeasure from rfl, integral_prod _ hV.integrable_sq]
    simp [integral_sq_noiseMeasure]
  have hEX : ∫ p : ℝ × ℝ, p.1 ∂P = 0 := by
    rw [show P = (stateMeasure σ).prod noiseMeasure from rfl,
      integral_prod _ (hX.integrable one_le_two)]
    simp [integral_id_stateMeasure]
  have hEV : ∫ p : ℝ × ℝ, p.2 ∂P = 0 := by
    rw [show P = (stateMeasure σ).prod noiseMeasure from rfl,
      integral_prod _ (hV.integrable one_le_two)]
    simp [integral_id_noiseMeasure]
  have hEXV : ∫ p : ℝ × ℝ, p.1 * p.2 ∂P = 0 := by
    have h := integral_prod_mul (μ := stateMeasure σ) (ν := noiseMeasure)
      (f := fun x : ℝ ↦ x) (g := fun v : ℝ ↦ v)
    simpa [P, jointMeasure, integral_id_stateMeasure, integral_id_noiseMeasure] using h
  rw [hexpand, integral_add h12345 h6, integral_add h1234 h5, integral_add h123 h4,
    integral_add h12 h3, integral_add h1 h2, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul,
    hEX2, hEV2, hEXV, hEX, hEV, integral_const]
  simp

/-- Closed-form Stage 1 cost of an affine policy `f(x) = a * x + b`. -/
theorem stage1Cost_affine (k σ a b : ℝ) :
    stage1Cost k σ (fun x ↦ a * x + b) = k ^ 2 * ((a - 1) ^ 2 * σ ^ 2 + b ^ 2) := by
  rw [stage1Cost_eq_integral k σ (by fun_prop)]
  have heq : (fun x : ℝ ↦ (a * x + b - x) ^ 2) = fun x ↦ ((a - 1) * x + b) ^ 2 := by
    ext x; ring
  rw [heq, integral_affine_sq_stateMeasure]

/-- Closed-form Stage 2 cost of affine policies `f(x) = a * x + b`, `g(y) = c * y + d`. -/
theorem stage2Cost_affine (σ a b c d : ℝ) :
    stage2Cost σ (fun x ↦ a * x + b) (fun y ↦ c * y + d) =
      a ^ 2 * (1 - c) ^ 2 * σ ^ 2 + c ^ 2 + ((1 - c) * b - d) ^ 2 := by
  rw [stage2Cost_eq_integral σ (by fun_prop) (by fun_prop)]
  have heq : (fun p : ℝ × ℝ ↦ (a * p.1 + b - (c * (a * p.1 + b + p.2) + d)) ^ 2) =
      fun p ↦ ((a * (1 - c)) * p.1 + (-c) * p.2 + ((1 - c) * b - d)) ^ 2 := by
    ext p; ring
  rw [heq, integral_affine_sq_jointMeasure]
  ring

/-- Exact closed-form Witsenhausen cost of an affine policy pair `(a * x + b, c * y + d)`. -/
theorem witsenhausenCost_affine (k σ a b c d : ℝ) :
    witsenhausenCost k σ (fun x ↦ a * x + b) (fun y ↦ c * y + d) =
      k ^ 2 * ((a - 1) ^ 2 * σ ^ 2 + b ^ 2) +
        (a ^ 2 * (1 - c) ^ 2 * σ ^ 2 + c ^ 2 + ((1 - c) * b - d) ^ 2) := by
  have hf : MemLp (fun x : ℝ ↦ a * x + b) 2 (stateMeasure σ) :=
    (isAffinePolicy_affine a b).memLp_stateMeasure σ 2
  have hobs : MemLp (observation (fun x ↦ a * x + b)) 2 (jointMeasure σ) :=
    (hf.comp_fst noiseMeasure).add (memLp_snd_jointMeasure σ 2)
  have hg : MemLp (fun p ↦ c * observation (fun x ↦ a * x + b) p + d) 2 (jointMeasure σ) :=
    (hobs.const_mul c).add (memLp_const d)
  rw [witsenhausenCost_eq_add_of_memLp k σ (by fun_prop) hf hg,
    stage1Cost_affine, stage2Cost_affine]

/-- Closed-form Witsenhausen cost of a homogeneous linear policy pair `(a * x, c * y)`. -/
theorem witsenhausenCost_linear (k σ a c : ℝ) :
    witsenhausenCost k σ (fun x ↦ a * x) (fun y ↦ c * y) =
      k ^ 2 * σ ^ 2 * (a - 1) ^ 2 + (a ^ 2 * (1 - c) ^ 2 * σ ^ 2 + c ^ 2) := by
  have h := witsenhausenCost_affine k σ a 0 c 0
  simp only [add_zero] at h
  rw [h]
  ring

/-- Translation shifts `b, d` in affine policies can be set to `0` without increasing cost. -/
theorem witsenhausenCost_linear_le_affine (k σ a b c d : ℝ) :
    witsenhausenCost k σ (fun x ↦ a * x) (fun y ↦ c * y) ≤
      witsenhausenCost k σ (fun x ↦ a * x + b) (fun y ↦ c * y + d) := by
  rw [witsenhausenCost_linear, witsenhausenCost_affine]
  nlinarith [sq_nonneg (k * b), sq_nonneg ((1 - c) * b - d)]

/-! ### Exact 1D Infimum Representation of `J*_aff(k, σ)` -/

/-- One-dimensional affine reduced objective:
`affineReducedObj k σ a = k² σ² (a - 1)² + a² σ² / (a² σ² + 1)`. -/
noncomputable def affineReducedObj (k σ a : ℝ) : ℝ :=
  k ^ 2 * σ ^ 2 * (a - 1) ^ 2 + a ^ 2 * σ ^ 2 / (a ^ 2 * σ ^ 2 + 1)

lemma affineReducedObj_nonneg (k σ a : ℝ) : 0 ≤ affineReducedObj k σ a := by
  unfold affineReducedObj
  positivity

/-- Completing the square in the Stage 2 linear gain `c`. -/
lemma stage2_linear_sub_mmse (σ a c : ℝ) :
    a ^ 2 * (1 - c) ^ 2 * σ ^ 2 + c ^ 2 - a ^ 2 * σ ^ 2 / (a ^ 2 * σ ^ 2 + 1) =
      (a ^ 2 * σ ^ 2 + 1) * (c - a ^ 2 * σ ^ 2 / (a ^ 2 * σ ^ 2 + 1)) ^ 2 := by
  have hden : a ^ 2 * σ ^ 2 + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- Every affine policy pair `(a * x + b, c * y + d)` has cost at least `affineReducedObj k σ a`. -/
theorem affineReducedObj_le_witsenhausenCost_affine (k σ a b c d : ℝ) :
    affineReducedObj k σ a ≤
      witsenhausenCost k σ (fun x ↦ a * x + b) (fun y ↦ c * y + d) := by
  refine le_trans ?_ (witsenhausenCost_linear_le_affine k σ a b c d)
  rw [witsenhausenCost_linear, affineReducedObj]
  have hsq := stage2_linear_sub_mmse σ a c
  have hnonneg :
      0 ≤ (a ^ 2 * σ ^ 2 + 1) * (c - a ^ 2 * σ ^ 2 / (a ^ 2 * σ ^ 2 + 1)) ^ 2 := by
    positivity
  linarith

/-- The optimal Stage 2 linear gain `c* = a² σ² / (a² σ² + 1)` attains `affineReducedObj k σ a`. -/
theorem witsenhausenCost_linear_optGain (k σ a : ℝ) :
    witsenhausenCost k σ (fun x ↦ a * x)
        (fun y ↦ (a ^ 2 * σ ^ 2 / (a ^ 2 * σ ^ 2 + 1)) * y) =
      affineReducedObj k σ a := by
  rw [witsenhausenCost_linear, affineReducedObj]
  have hsq := stage2_linear_sub_mmse σ a (a ^ 2 * σ ^ 2 / (a ^ 2 * σ ^ 2 + 1))
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hsq
  linarith

/-- For a homogeneous linear Stage 1 policy `f(x) = a * x`, the nonlinear reduced cost equals
`affineReducedObj k σ a` (the Bayes estimator is itself linear). -/
theorem reducedCost_linear (k σ a : ℝ) :
    reducedCost k σ (fun x ↦ a * x) = affineReducedObj k σ a := by
  have hf : MemLp (fun x : ℝ ↦ a * x) 2 (stateMeasure σ) :=
    (memLp_id_stateMeasure σ 2).const_mul a
  rw [reducedCost_eq_add_gaussianMMSE k σ (by fun_prop) hf]
  have h1 : stage1Cost k σ (fun x ↦ a * x) = k ^ 2 * σ ^ 2 * (a - 1) ^ 2 := by
    have h := stage1Cost_affine k σ a 0
    simp only [add_zero] at h
    rw [h]
    ring
  have hmap : (stateMeasure σ).map (fun x ↦ a * x) =
      gaussianReal 0 (.mk (a ^ 2 * σ ^ 2) (by positivity)) := by
    rw [stateMeasure, gaussianReal_map_const_mul a, mul_zero]
    congr 1
  rw [h1, hmap, gaussianMMSE_gaussianReal_scaled, affineReducedObj]

/-- Extended optimal affine cost as a 1D infimum over the Stage 1 slope `a`. -/
theorem optimalAffineECost_eq_iInf_affineReducedObj (k σ : ℝ) :
    optimalAffineECost k σ = ⨅ a : ℝ, ENNReal.ofReal (affineReducedObj k σ a) := by
  rw [optimalAffineECost_eq_iInf]
  apply le_antisymm
  · refine le_iInf fun a ↦ ?_
    refine iInf_le_of_le a (iInf_le_of_le 0 (iInf_le_of_le (a ^ 2 * σ ^ 2 / (a ^ 2 * σ ^ 2 + 1))
      (iInf_le_of_le 0 ?_)))
    rw [← ofReal_witsenhausenCost (witsenhausenECost_affine_lt_top k σ a 0 _ 0).ne]
    simp only [add_zero, witsenhausenCost_linear_optGain]
    exact le_rfl
  · refine le_iInf fun a ↦ le_iInf fun b ↦ le_iInf fun c ↦ le_iInf fun d ↦ ?_
    refine iInf_le_of_le a ?_
    rw [← ofReal_witsenhausenCost (witsenhausenECost_affine_lt_top k σ a b c d).ne]
    exact ENNReal.ofReal_le_ofReal (affineReducedObj_le_witsenhausenCost_affine k σ a b c d)

/-- Exact 1D infimum representation of the optimal affine cost:
`J*_aff(k, σ) = ⨅ a : ℝ, (k² σ² (a - 1)² + a² σ² / (a² σ² + 1))`. -/
theorem optimalAffineCost_eq_iInf_affineReducedObj (k σ : ℝ) :
    optimalAffineCost k σ = ⨅ a : ℝ, affineReducedObj k σ a := by
  rw [← ENNReal.ofReal_eq_ofReal_iff (optimalAffineCost_nonneg k σ)
    (Real.iInf_nonneg fun a ↦ affineReducedObj_nonneg k σ a),
    ofReal_optimalAffineCost, optimalAffineECost_eq_iInf_affineReducedObj, ENNReal.ofReal_iInf]

lemma optimalAffineCost_le_affineReducedObj (k σ a : ℝ) :
    optimalAffineCost k σ ≤ affineReducedObj k σ a := by
  rw [optimalAffineCost_eq_iInf_affineReducedObj]
  exact ciInf_le ⟨0, fun _ ⟨a', ha'⟩ ↦ ha' ▸ affineReducedObj_nonneg k σ a'⟩ a

lemma le_optimalAffineCost_of_forall {k σ B : ℝ}
    (hB : ∀ a : ℝ, B ≤ affineReducedObj k σ a) :
    B ≤ optimalAffineCost k σ := by
  rw [optimalAffineCost_eq_iInf_affineReducedObj]
  exact le_ciInf hB

/-! ### Algebraic Lower and Upper Bounds on `J*_aff(k, σ)` -/

/-- Upper bound on the optimal affine cost obtained by testing `a = 0` and `a = 1`:
`J*_aff(k, σ) ≤ min (k² σ²) (σ² / (σ² + 1))`. -/
theorem optimalAffineCost_le_min (k σ : ℝ) :
    optimalAffineCost k σ ≤ min (k ^ 2 * σ ^ 2) (σ ^ 2 / (σ ^ 2 + 1)) := by
  refine le_min ?_ ?_
  · have h0 := optimalAffineCost_le_affineReducedObj k σ 0
    simpa [affineReducedObj] using h0
  · have h1 := optimalAffineCost_le_affineReducedObj k σ 1
    simpa [affineReducedObj] using h1

/-- Pointwise threshold lower bound on `affineReducedObj k σ a`: for any `t ∈ [0, 1]`,
either `|a| ≤ t` (giving Stage 1 cost `≥ k² σ² (1 - t)²`) or `|a| ≥ t` (giving Stage 2 MMSE
`≥ t² σ² / (t² σ² + 1)`). -/
lemma min_le_affineReducedObj (k σ a : ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    min (k ^ 2 * σ ^ 2 * (1 - t) ^ 2) (t ^ 2 * σ ^ 2 / (t ^ 2 * σ ^ 2 + 1)) ≤
      affineReducedObj k σ a := by
  unfold affineReducedObj
  by_cases h : |a| ≤ t
  · refine min_le_of_left_le ?_
    have ha : a ≤ t := (le_abs_self a).trans h
    have h1a : 1 - t ≤ 1 - a := by linarith
    have hsq : (1 - t) ^ 2 ≤ (a - 1) ^ 2 := by
      have : (a - 1) ^ 2 = (1 - a) ^ 2 := by ring
      rw [this]
      nlinarith
    have h2 : 0 ≤ a ^ 2 * σ ^ 2 / (a ^ 2 * σ ^ 2 + 1) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hsq (show 0 ≤ k ^ 2 * σ ^ 2 by positivity)]
  · refine min_le_of_right_le ?_
    have ht_lt : t < |a| := lt_of_not_ge h
    have ha2 : t ^ 2 ≤ a ^ 2 := by
      rw [← sq_abs a]
      nlinarith
    have hfrac : t ^ 2 * σ ^ 2 / (t ^ 2 * σ ^ 2 + 1) ≤ a ^ 2 * σ ^ 2 / (a ^ 2 * σ ^ 2 + 1) := by
      have hd1 : 0 < t ^ 2 * σ ^ 2 + 1 := by positivity
      have hd2 : 0 < a ^ 2 * σ ^ 2 + 1 := by positivity
      rw [div_le_div_iff₀ hd1 hd2]
      nlinarith [sq_nonneg σ]
    have h1 : 0 ≤ k ^ 2 * σ ^ 2 * (a - 1) ^ 2 := by positivity
    linarith

/-- Asymptotically tight threshold lower bound on the optimal affine cost:
for every `t ∈ [0, 1]`,
`min (k² σ² (1 - t)²) (t² σ² / (t² σ² + 1)) ≤ J*_aff(k, σ)`. -/
theorem min_le_optimalAffineCost (k σ : ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    min (k ^ 2 * σ ^ 2 * (1 - t) ^ 2) (t ^ 2 * σ ^ 2 / (t ^ 2 * σ ^ 2 + 1)) ≤
      optimalAffineCost k σ :=
  le_optimalAffineCost_of_forall fun a ↦ min_le_affineReducedObj k σ a ht0 ht1

/-- Clean parameter-free algebraic lower bound on the optimal affine cost:
`k² σ² / (k² (σ² + 1) + 1) ≤ J*_aff(k, σ)` for all `k, σ : ℝ`. -/
theorem lowerBound_le_optimalAffineCost (k σ : ℝ) :
    k ^ 2 * σ ^ 2 / (k ^ 2 * (σ ^ 2 + 1) + 1) ≤ optimalAffineCost k σ := by
  refine le_optimalAffineCost_of_forall fun a ↦ ?_
  unfold affineReducedObj
  have hden1 : 0 < k ^ 2 * (σ ^ 2 + 1) + 1 := by positivity
  have hden2 : 0 < σ ^ 2 + 1 := by positivity
  have hden3 : 0 < a ^ 2 * σ ^ 2 + 1 := by positivity
  by_cases ha : a ^ 2 ≤ 1
  · have hstep1 : a ^ 2 * σ ^ 2 / (σ ^ 2 + 1) ≤ a ^ 2 * σ ^ 2 / (a ^ 2 * σ ^ 2 + 1) := by
      have haσ : a ^ 2 * σ ^ 2 ≤ σ ^ 2 := mul_le_of_le_one_left (sq_nonneg σ) ha
      gcongr
    have hstep2 :
        k ^ 2 * σ ^ 2 / (k ^ 2 * (σ ^ 2 + 1) + 1) ≤
          k ^ 2 * σ ^ 2 * (a - 1) ^ 2 + a ^ 2 * σ ^ 2 / (σ ^ 2 + 1) := by
      rw [← sub_nonneg]
      have hident :
          k ^ 2 * σ ^ 2 * (a - 1) ^ 2 + a ^ 2 * σ ^ 2 / (σ ^ 2 + 1) -
            k ^ 2 * σ ^ 2 / (k ^ 2 * (σ ^ 2 + 1) + 1) =
          σ ^ 2 * ((k ^ 2 * (σ ^ 2 + 1) + 1) * a - k ^ 2 * (σ ^ 2 + 1)) ^ 2 /
            ((σ ^ 2 + 1) * (k ^ 2 * (σ ^ 2 + 1) + 1)) := by
        field_simp
        ring
      rw [hident]
      positivity
    linarith
  · have ha1 : 1 < a ^ 2 := lt_of_not_ge ha
    have hstep1 : σ ^ 2 / (σ ^ 2 + 1) ≤ a ^ 2 * σ ^ 2 / (a ^ 2 * σ ^ 2 + 1) := by
      rw [div_le_div_iff₀ hden2 hden3]
      nlinarith [sq_nonneg σ]
    have hstep2 : k ^ 2 * σ ^ 2 / (k ^ 2 * (σ ^ 2 + 1) + 1) ≤ σ ^ 2 / (σ ^ 2 + 1) := by
      rw [div_le_div_iff₀ hden1 hden2]
      nlinarith [sq_nonneg σ]
    have h1 : 0 ≤ k ^ 2 * σ ^ 2 * (a - 1) ^ 2 := by positivity
    linarith

end Witsenhausen
