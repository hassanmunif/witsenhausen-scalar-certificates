/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.ScalarCertificate
public import Frontier.Results.ScalarSourceExample
public import Frontier.Results.BenchmarkAffineSmall
public import Frontier.Results.BenchmarkTailAssembly
import control_lean.Witsenhausen.UpperBounds

/-!
# Scalar applications conditional only on four integer path inequalities

Each of the two grids has two priors. The arguments of type `Grid.Floors`
state the four lower bounds for legal paths. No proof on the generated
histories is imported here. The upper policy is checked independently
on the entire real line.
-/

@[expose] public section

open Frontier.Benchmark Frontier.Benchmark.Generic Witsenhausen Finset

namespace Paper5.Example

noncomputable section

/-- Two prices with a common source. Decimal multipliers are exact rationals. -/
def lowerData (m : ℕ) : LowerData Bool where
  source := source m
  grid := fun b ↦ if b then QuarticTrial.grid else AuxTrial.grid
  multiplier := fun _ b ↦ if b then 0.995227842220527 else 0.00681736825639

private theorem allocation :
    0.995227842220527 * riskWeight QuarticTrial.grid +
      0.00681736825639 * riskWeight AuxTrial.grid ≤ 1 := by
  norm_num [riskWeight, Dyadic.weight, Dyadic.eta, ScoreTrial.mix, ScoreTrial.den,
    Dyadic.credit, Grid.c, Grid.b, Grid.t, Grid.h, QuarticTrial.grid, AuxTrial.grid]

/-- The same path bounds work at every scale covered by the finite source test. -/
theorem accepts_lower_of_floors (hfine : QuarticTrial.grid.Floors) (hcoarse : AuxTrial.grid.Floors)
    {m : ℕ} {σ : ℝ} (h : (source m).Covers σ) :
    (lowerData m).Accepts (1 / 5) σ where
  source := h
  mesh := by
    intro b
    cases b
    · exact coarse_checks
    · exact fine_checks
  size := by intro b; cases b <;> rfl
  pitch := by
    intro b
    cases b
    · exact AuxTrial.pitch
    · rfl
  paths := by
    intro j hj b
    apply checkFloor_iff.mpr
    intro v r
    cases b
    · exact hcoarse j hj v r
    · exact hfine j hj v r
  nonneg := by
    intro j _ b
    cases b <;> norm_num [lowerData]
  displacement := by
    intro j _ i _
    rw [Fintype.sum_bool]
    let w := QuarticTrial.grid.prior j i
    change 0.995227842220527 * (1 / 25 * w) +
      0.00681736825639 * ((7 / 10) / 25 * w) ≤ (1 / 5 : ℝ) ^ 2 * w
    exact le_of_eq (by ring)
  estimation := by
    intro j hj i hi
    rw [Fintype.sum_bool]
    let w := QuarticTrial.grid.prior j i
    change 0.995227842220527 * (riskWeight QuarticTrial.grid * w) +
      0.00681736825639 * (riskWeight AuxTrial.grid * w) ≤ w
    rw [← mul_assoc, ← mul_assoc, ← add_mul]
    exact mul_le_of_le_one_left (QuarticTrial.spec.prior_pos hj hi).le allocation

private theorem mass_zero :
    Quadrature.total (QuarticTrial.grid.priorLo 0) QuarticTrial.grid.n = 53902467279 := by
  decide +kernel

private theorem mass_one :
    Quadrature.total (QuarticTrial.grid.priorLo 1) QuarticTrial.grid.n = 53542871623 := by
  decide +kernel

-- Reduce the packed integer sums once, before normalizing the two rational bounds.
set_option maxHeartbeats 1400000 in
-- Normalize two rational comparisons involving both compensated grids.
private theorem floors :
    0.165432743979039 ≤ (lowerData 5).lower 5 ∧
    0.137931545174886 ≤ (lowerData 6).lower 6 := by
  have h₀ : Quadrature.total (AuxTrial.grid.priorLo 0) AuxTrial.grid.n = 53902467279 :=
    mass_zero
  have h₁ : Quadrature.total (AuxTrial.grid.priorLo 1) AuxTrial.grid.n = 53542871623 :=
    mass_one
  simp only [LowerData.lower, LowerData.subtotal, Fintype.sum_bool, lowerData,
    source, Bool.false_eq_true, ite_true, ite_false, meshFloor, mass_zero, mass_one, h₀, h₁]
  norm_num [Dyadic.allowance, Dyadic.offset, ScoreTrial.mix, ScoreTrial.den, Dyadic.credit,
    Grid.S, Grid.d, Grid.b, Grid.t, Grid.h, Grid.c, AuxTrial.grid, AuxData.T, QuarticTrial.grid]

open Frontier.Benchmark.Affine Frontier.Benchmark.Affine.Small

/-- The signed totals are independent of both problem parameters. -/
def upperData : UpperData where
  policy := policy
  square := 14060335110207970743248812
  cross := -4974957255158870076994000
  risk := 160395340788695606717158228785293180656040973924627

-- Evaluate the 240 contributions to each signed coefficient, once.
set_option maxHeartbeats 48000000 in
-- Finite induction traverses the packed integer table and the directed CDF sums.
set_option maxRecDepth 8192 in
private theorem totals :
    Feasible.controlTotal policy = (14060335110207970743248812, -4974957255158870076994000) := by
  decide +kernel

private theorem split_sum (d : Policy) :
    Policy.total (d.score table) d.n =
      P * C * C * Policy.total (d.first table) d.n +
        25 * Policy.total (d.risk table) d.n := by
  simp only [Policy.total_eq, Policy.score, sum_add_distrib, mul_sum]

/-- The original score identity gives the decoder total without a second
evaluation of the 23,040 signed cell combinations. -/
theorem accepts_upper : upperData.Accepts := by
  refine ⟨valid, totals, ?_⟩
  have e := split_sum policy
  rw [total_score, Feasible.controlTotal_five, totals] at e
  norm_num [P, C] at e
  change Policy.total (policy.risk table) policy.n =
    160395340788695606717158228785293180656040973924627
  linarith only [e]

/-- The finite theorem recovers the central-cell benchmark bound and the
original policy cost on the entire real line. -/
theorem at_five_of_floors (hfine : QuarticTrial.grid.Floors) (hcoarse : AuxTrial.grid.Floors) :
    0.165432743979039 ≤ optimalCost (1 / 5) 5 ∧
    optimalCost (1 / 5) 5 ≤ 0.166922974910828751 := by
  have h := bracket (by norm_num) (by norm_num)
    (accepts_lower_of_floors hfine hcoarse covers_five) accepts_upper
  refine ⟨floors.1.trans h.1, h.2.trans ?_⟩
  norm_num [UpperData.upper, upperData, Feasible.ceiling, P, C, D]

/-- A second application, with the same meshes and standardized policy
cuts at source variance 36. -/
theorem at_six_of_floors (hfine : QuarticTrial.grid.Floors) (hcoarse : AuxTrial.grid.Floors) :
    0.137931545174886 ≤ optimalCost (1 / 5) 6 ∧
    optimalCost (1 / 5) 6 ≤ 0.208926394498120 := by
  have h := bracket (by norm_num) (by norm_num)
    (accepts_lower_of_floors hfine hcoarse covers_six) accepts_upper
  refine ⟨floors.2.trans h.1, h.2.trans ?_⟩
  norm_num [UpperData.upper, upperData, Feasible.ceiling, P, C, D]

/-- Direct bound for the specified policy at source deviation 5. No path hypotheses. -/
theorem upper_at_five :
    let f := Feasible.scaledEncoder policy 5
    Measurable f ∧ Measurable policy.decoder ∧
    witsenhausenECost (1 / 5) 5 f policy.decoder ≠ ⊤ ∧
    witsenhausenCost (1 / 5) 5 f policy.decoder ≤ 0.166922974910828751 := by
  obtain ⟨hf, hg, hfin, hu, _⟩ :=
    Feasible.policy_upper_of_sums upperData.policy (1 / 5) (by norm_num : (0 : ℝ) < 5)
      accepts_upper.valid accepts_upper.control accepts_upper.noise
  refine ⟨hf, hg, hfin, hu.trans ?_⟩
  change upperData.upper (1 / 5) 5 ≤ _
  norm_num [UpperData.upper, upperData, Feasible.ceiling, P, C, D]

/-- Direct bound for the specified policy at source deviation 6. No path hypotheses. -/
theorem upper_at_six :
    let f := Feasible.scaledEncoder policy 6
    Measurable f ∧ Measurable policy.decoder ∧
    witsenhausenECost (1 / 5) 6 f policy.decoder ≠ ⊤ ∧
    witsenhausenCost (1 / 5) 6 f policy.decoder ≤ 0.208926394498120 := by
  obtain ⟨hf, hg, hfin, hu, _⟩ :=
    Feasible.policy_upper_of_sums upperData.policy (1 / 5) (by norm_num : (0 : ℝ) < 6)
      accepts_upper.valid accepts_upper.control accepts_upper.noise
  refine ⟨hf, hg, hfin, hu.trans ?_⟩
  change upperData.upper (1 / 5) 6 ≤ _
  norm_num [UpperData.upper, upperData, Feasible.ceiling, P, C, D]

end

end Paper5.Example

namespace Paper5

open Frontier.Benchmark.Affine.Small
open scoped ENNReal

/-- The benchmark, with all ten outer cells, from the two pairs of path bounds. -/
theorem benchmark_of_floors (hfine : QuarticTrial.grid.Floors) (hcoarse : AuxTrial.grid.Floors) :
    let J := witsenhausenCost (1 / 5) 5 policy.encoder policy.decoder
    Measurable policy.encoder ∧ Measurable policy.decoder ∧
    witsenhausenECost (1 / 5) 5 policy.encoder policy.decoder ≠ ⊤ ∧
    (∀ f g : ℝ → ℝ, Measurable f → Measurable g →
      ENNReal.ofReal 0.165435159591612 ≤ witsenhausenECost (1 / 5) 5 f g) ∧
    0.165435159591612 ≤ optimalCost (1 / 5) 5 ∧
    optimalCost (1 / 5) 5 ≤ J ∧ J ≤ 0.166922974910828751 ∧
    J ≤ 1.008993344117 * optimalCost (1 / 5) 5 ∧
    J < 1.009 * optimalCost (1 / 5) 5 := by
  have hl : 0.165435159591612 ≤ optimalCost (1 / 5) 5 := by
    exact le_trans (by norm_num) (Tail.of_integer hfine hcoarse)
  obtain ⟨hf, hg, hfin, hu⟩ := Example.upper_at_five
  refine ⟨hf, hg, hfin, ?_, hl, optimalCost_le _ _ hf hg hfin, hu, ?_, ?_⟩
  · intro f g h₁ h₂
    exact (ENNReal.ofReal_le_ofReal hl).trans (by
      rw [ofReal_optimalCost]
      exact optimalECost_le _ _ h₁ h₂)
  · exact hu.trans (by linarith only [hl])
  · exact lt_of_le_of_lt hu (by linarith only [hl])

/-- The second source scale, including the cost of the rescaled encoder. -/
theorem six_policy_of_floors (hfine : QuarticTrial.grid.Floors) (hcoarse : AuxTrial.grid.Floors) :
    let f := Feasible.scaledEncoder policy 6
    let J := witsenhausenCost (1 / 5) 6 f policy.decoder
    Measurable f ∧ Measurable policy.decoder ∧
    witsenhausenECost (1 / 5) 6 f policy.decoder ≠ ⊤ ∧
    0.137931545174886 ≤ optimalCost (1 / 5) 6 ∧
    optimalCost (1 / 5) 6 ≤ J ∧ J ≤ 0.208926394498120 := by
  obtain ⟨hf, hg, hfin, hu⟩ := Example.upper_at_six
  exact ⟨hf, hg, hfin, (Example.at_six_of_floors hfine hcoarse).1,
    optimalCost_le _ _ hf hg hfin, hu⟩

end Paper5
