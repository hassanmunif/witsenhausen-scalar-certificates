/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.ScalarReduction
import control_lean.Witsenhausen.UpperBounds

/-!
# Reweighting the finite lower certificate at source deviation five

Only the two multipliers vary here. Both price budgets are checked
again at every node. The only hypotheses about the long
computation are the two path bounds for each grid.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Witsenhausen Finset
open Frontier.Benchmark.Generic Frontier.Benchmark

namespace Paper5.Application

noncomputable section

open Grid ScoreTrial

private theorem mass_zero : Quadrature.total (QuarticTrial.grid.priorLo 0)
    QuarticTrial.grid.n = 53902467279 := by decide +kernel

private theorem mass_one : Quadrature.total (QuarticTrial.grid.priorLo 1)
    QuarticTrial.grid.n = 53542871623 := by decide +kernel

set_option maxHeartbeats 1800000 in
-- Round the two decoder coefficients up and the certified costs down.
private theorem data :
    fine.eta ≤ 0.997984 ∧ coarse.eta ≤ 0.994415 ∧
    0.16539312 ≤ QuarticTrial.grid.combine fine.value ∧
    0.12158635 ≤ QuarticTrial.grid.combine coarse.value := by
  have h₀ : Quadrature.total (AuxTrial.grid.priorLo 0) AuxTrial.grid.n = 53902467279 :=
    mass_zero
  have h₁ : Quadrature.total (AuxTrial.grid.priorLo 1) AuxTrial.grid.n = 53542871623 :=
    mass_one
  simp only [Grid.combine, Comparison.value, mass_zero, mass_one, h₀, h₁]
  norm_num [Comparison.eta, Dyadic.weight, Dyadic.eta, Dyadic.allowance, Dyadic.offset,
    fine, coarse, test, ScoreTrial.mix, den, Dyadic.credit, S, F, d, b, t, h, c,
    AuxTrial.grid, AuxData.T, QuarticTrial.grid]

private def family (u v : ℝ) : LowerData Bool :=
  { Example.lowerData 5 with multiplier := fun _ b ↦ if b then u else v }

private theorem accepted (hfine : QuarticTrial.grid.Floors) (hcoarse : AuxTrial.grid.Floors)
    {u v k : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hc : u + 7 / 10 * v = 25 * k ^ 2) (he : u * fine.eta + v * coarse.eta ≤ 1) :
    (family u v).Accepts k 5 := by
  have H := Example.accepts_lower_of_floors hfine hcoarse Example.covers_five
  refine ⟨H.source, H.mesh, H.size, H.pitch, H.paths, ?_, ?_, ?_⟩
  · intro j _ b
    cases b
    · exact hv
    · exact hu
  · intro j _ i _
    rw [Fintype.sum_bool]
    let w := QuarticTrial.grid.prior j i
    change u * (1 / 25 * w) + v * ((7 / 10) / 25 * w) ≤ k ^ 2 * w
    apply le_of_eq
    linarith only [congrArg (fun t ↦ t * w) hc]
  · intro j hj i hi
    rw [Fintype.sum_bool]
    let w := QuarticTrial.grid.prior j i
    change u * (fine.eta * w) + v * (coarse.eta * w) ≤ w
    rw [← mul_assoc, ← mul_assoc, ← add_mul]
    exact mul_le_of_le_one_left (QuarticTrial.spec.prior_pos hj hi).le he

private theorem linear (u v : ℝ) :
    (family u v).lower 5 =
      u * QuarticTrial.grid.combine fine.value + v * QuarticTrial.grid.combine coarse.value := by
  have h (j : ℕ) : (family u v).subtotal j = u * fine.value j + v * coarse.value j := by
    rw [LowerData.subtotal, Fintype.sum_bool]
    rfl
  simp only [LowerData.lower, h, Grid.combine]
  change QuarticTrial.grid.d / (2 * 5 * 2.506629) *
    ((1 - 7 * (QuarticTrial.grid.d / 2) ^ 2 / (30 * 5 ^ 2)) *
      (u * fine.value 0 + v * coarse.value 0) +
     (1 - (QuarticTrial.grid.d / 2) ^ 2 / (10 * 5 ^ 2)) *
      (u * fine.value 1 + v * coarse.value 1)) = _
  ring

variable {k : ℝ}

/-- Two sets of inequalities, evaluated once, work on an interval of control costs.
Only the 39 central cells are used here. -/
theorem interval_lower_of_floors (hfine : QuarticTrial.grid.Floors) (hcoarse : AuxTrial.grid.Floors)
    (hl : 0.168 ≤ k) (hr : k ≤ 0.2002) :
    3.64472 * k ^ 2 + 0.01964385 ≤ optimalCost k 5 := by
  let δ : ℝ := 0.994415 - 7 / 10 * 0.997984
  let u := (0.994415 * (25 * k ^ 2) - 7 / 10) / δ
  let v := (1 - 0.997984 * (25 * k ^ 2)) / δ
  have hk : 0 < k := by linarith only [hl]
  have hδ : 0 < δ := by norm_num [δ]
  have hu : 0 ≤ u := div_nonneg (by nlinarith only [hl, sq_nonneg (k - 0.168)]) hδ.le
  have hv : 0 ≤ v := div_nonneg (by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ 0.2002 + k by linarith)]) hδ.le
  have hc : u + 7 / 10 * v = 25 * k ^ 2 := by unfold u v δ; ring
  obtain ⟨h₁, h₂, h₃, h₄⟩ := data
  have he : u * fine.eta + v * coarse.eta ≤ 1 := by
    refine (add_le_add (mul_le_mul_of_nonneg_left h₁ hu)
      (mul_le_mul_of_nonneg_left h₂ hv)).trans_eq ?_
    unfold u v δ
    ring
  refine le_trans ?_ ((accepted hfine hcoarse hu hv hc he).lower_le hk (by norm_num))
  rw [linear]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left h₃ hu)
    (mul_le_mul_of_nonneg_left h₄ hv))
  unfold u v δ
  ring_nf
  linarith only [sq_nonneg k]

end

end Paper5.Application

namespace Paper5.Feasible

open Frontier.Benchmark.Affine Frontier.Benchmark.Affine.Small

/-- One fixed pair has this cost ceiling at every price. -/
theorem policy_upper (k : ℝ) :
    Measurable policy.encoder ∧ Measurable policy.decoder ∧
      witsenhausenECost k 5 policy.encoder policy.decoder ≠ ⊤ ∧
      witsenhausenCost k 5 policy.encoder policy.decoder ≤ 3.371098 * k ^ 2 + 0.03207907 := by
  have H := Example.accepts_upper
  obtain ⟨hf, hg, hfin, hu, _⟩ :=
    policy_upper_of_sums Example.upperData.policy k (by norm_num : (0 : ℝ) < 5)
      H.valid H.control H.noise
  refine ⟨hf, hg, hfin, hu.trans ?_⟩
  change Example.upperData.upper k 5 ≤ _
  norm_num [UpperData.upper, Example.upperData, ceiling, P, C, D]
  nlinarith only [sq_nonneg k]

end Paper5.Feasible

namespace Paper5

open Frontier.Benchmark.Affine.Small
open scoped ENNReal

/-- One fixed policy, and a bound against every Borel competitor on an entire
interval. The comparison with infinity is made in the extended reals. -/
theorem interval_of_floors (hfine : QuarticTrial.grid.Floors) (hcoarse : AuxTrial.grid.Floors)
    {k : ℝ} (hl : 0.168 ≤ k) (hr : k ≤ 0.2002) :
    let L := 3.64472 * k ^ 2 + 0.01964385
    let U := 3.371098 * k ^ 2 + 0.03207907
    let J := witsenhausenCost k 5 policy.encoder policy.decoder
    Measurable policy.encoder ∧ Measurable policy.decoder ∧
    witsenhausenECost k 5 policy.encoder policy.decoder ≠ ⊤ ∧
    (∀ f g : ℝ → ℝ, Measurable f → Measurable g →
      ENNReal.ofReal L ≤ witsenhausenECost k 5 f g) ∧
    L ≤ optimalCost k 5 ∧ optimalCost k 5 ≤ J ∧ J ≤ U ∧
    J < 1.04 * optimalCost k 5 ∧
    (0.1987 ≤ k → J < 1.01 * optimalCost k 5) := by
  obtain ⟨hf, hg, hfin, hu⟩ := Feasible.policy_upper k
  have lb := Application.interval_lower_of_floors hfine hcoarse hl hr
  refine ⟨hf, hg, hfin, ?_, lb, optimalCost_le k 5 hf hg hfin, hu, ?_, ?_⟩
  · intro f g h₁ h₂
    refine (ENNReal.ofReal_le_ofReal lb).trans ?_
    rw [ofReal_optimalCost]
    exact optimalECost_le _ _ h₁ h₂
  · exact lt_of_le_of_lt hu (by nlinarith only [lb, hl, sq_nonneg (k - 0.168)])
  · intro h
    exact lt_of_le_of_lt hu (by nlinarith only [lb, h, sq_nonneg (k - 0.1987)])

end Paper5

end
