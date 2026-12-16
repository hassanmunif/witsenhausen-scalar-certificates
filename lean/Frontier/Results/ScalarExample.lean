/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.ScalarInterval
import Frontier.Results.BenchmarkCheckRadixComplete
import Frontier.Results.BenchmarkCheckAuxRadixComplete

/-!
# Discharging the four path inequalities

The two proofs below are the only use of the large generated certificates
in the applications. All remaining arguments are in the mathematical part.
-/

public section

open Frontier.Benchmark Frontier.Benchmark.Generic Witsenhausen

namespace Paper5

/-- Both source laws on the fine mesh. -/
theorem fine_floors : QuarticTrial.grid.Floors :=
  fun j hj _ r ↦ BenchmarkCheckRadix_lower j hj r

/-- Both source laws on the coarse mesh. -/
theorem coarse_floors : AuxTrial.grid.Floors :=
  fun j hj _ r ↦ BenchmarkCheckAuxRadix_lower j hj r

namespace Example

/-- The arithmetic acceptance proof only needs the source tests at the desired scale. -/
theorem accepts_lower {m : ℕ} {σ : ℝ} (h : (source m).Covers σ) :
    (lowerData m).Accepts (1 / 5) σ :=
  accepts_lower_of_floors fine_floors coarse_floors h

/-- Two-sided bounds at the benchmark using only the 39 central cells. -/
theorem at_five :
    0.165432743979039 ≤ optimalCost (1 / 5) 5 ∧
    optimalCost (1 / 5) 5 ≤ 0.166922974910828751 :=
  at_five_of_floors fine_floors coarse_floors

/-- Two-sided bounds after changing the source standard deviation to six. -/
theorem at_six :
    0.137931545174886 ≤ optimalCost (1 / 5) 6 ∧
    optimalCost (1 / 5) 6 ≤ 0.208926394498120 :=
  at_six_of_floors fine_floors coarse_floors

end Example

open Frontier.Benchmark.Affine.Small
open scoped ENNReal

/-- Theorem 2, including the upper policy and the lower bound against all Borel pairs. -/
theorem benchmark :
    let J := witsenhausenCost (1 / 5) 5 policy.encoder policy.decoder
    Measurable policy.encoder ∧ Measurable policy.decoder ∧
    witsenhausenECost (1 / 5) 5 policy.encoder policy.decoder ≠ ⊤ ∧
    (∀ f g : ℝ → ℝ, Measurable f → Measurable g →
      ENNReal.ofReal 0.165435159591612 ≤ witsenhausenECost (1 / 5) 5 f g) ∧
    0.165435159591612 ≤ optimalCost (1 / 5) 5 ∧
    optimalCost (1 / 5) 5 ≤ J ∧ J ≤ 0.166922974910828751 ∧
    J ≤ 1.008993344117 * optimalCost (1 / 5) 5 ∧
    J < 1.009 * optimalCost (1 / 5) 5 :=
  benchmark_of_floors fine_floors coarse_floors

/-- Corollary 1, the rescaled policy and the optimum at source deviation six. -/
theorem six_policy :
    let f := Feasible.scaledEncoder policy 6
    let J := witsenhausenCost (1 / 5) 6 f policy.decoder
    Measurable f ∧ Measurable policy.decoder ∧
    witsenhausenECost (1 / 5) 6 f policy.decoder ≠ ⊤ ∧
    0.137931545174886 ≤ optimalCost (1 / 5) 6 ∧
    optimalCost (1 / 5) 6 ≤ J ∧ J ≤ 0.208926394498120 :=
  six_policy_of_floors fine_floors coarse_floors

/-- The lower polynomial on the control interval. -/
theorem Application.interval_lower {k : ℝ} (hl : 0.168 ≤ k) (hr : k ≤ 0.2002) :
    3.64472 * k ^ 2 + 0.01964385 ≤ optimalCost k 5 :=
  Application.interval_lower_of_floors fine_floors coarse_floors hl hr

/-- Corollary 1, both cost polynomials and the two approximation factors. -/
theorem interval_certificate {k : ℝ} (hl : 0.168 ≤ k) (hr : k ≤ 0.2002) :
    let L := 3.64472 * k ^ 2 + 0.01964385
    let U := 3.371098 * k ^ 2 + 0.03207907
    let J := witsenhausenCost k 5 policy.encoder policy.decoder
    Measurable policy.encoder ∧ Measurable policy.decoder ∧
    witsenhausenECost k 5 policy.encoder policy.decoder ≠ ⊤ ∧
    (∀ f g : ℝ → ℝ, Measurable f → Measurable g →
      ENNReal.ofReal L ≤ witsenhausenECost k 5 f g) ∧
    L ≤ optimalCost k 5 ∧ optimalCost k 5 ≤ J ∧ J ≤ U ∧
    J < 1.04 * optimalCost k 5 ∧
    (0.1987 ≤ k → J < 1.01 * optimalCost k 5) :=
  interval_of_floors fine_floors coarse_floors hl hr

end Paper5
