/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.ScalarInterval
public import Frontier.Results.BenchmarkCheckCharge
public import Frontier.Results.BenchmarkCheckTree
public import Frontier.Results.BenchmarkGaussianSharp
public import Frontier.Results.BenchmarkGaussianExact
public import Frontier.Results.BenchmarkTruncationJump

/-!
# Mathematical verification of the scalar certificates

This target has no imports from the four generated path proofs.
It includes the analytical results, the soundness of the checker,
the explicit upper policy and the conditional numerical conclusions.
-/

public section

set_option linter.hashCommand false

/-- info: 'Paper5.RowBound.translate'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Paper5.RowBound.translate

/-- info: 'Paper5.combine'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Paper5.combine

/-- info: 'Paper5.continuous_lower'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Paper5.continuous_lower

/-- info: 'Paper5.lower_of_rows'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Paper5.lower_of_rows

/-- info: 'Paper5.Source.Covers.envelope'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Paper5.Source.Covers.envelope

/-- info: 'Paper5.MeshChecks.spec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Paper5.MeshChecks.spec

/-- info: 'Paper5.checkFloor_iff'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Paper5.checkFloor_iff

/-- info: 'Paper5.row_of_grid_decoder'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Paper5.row_of_grid_decoder

/-- info: 'Paper5.row_of_grid'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Paper5.row_of_grid

/-- info: 'Paper5.row_of_sharp_grid'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Paper5.row_of_sharp_grid

/-- info: 'Paper5.cubic_lower'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Paper5.cubic_lower

/-- info: 'Paper5.Feasible.policy_formula'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Paper5.Feasible.policy_formula

/-- info: 'Paper5.Feasible.scaledEncoder_five'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Paper5.Feasible.scaledEncoder_five

/-- info: 'Paper5.Feasible.policy_upper_of_sums'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Paper5.Feasible.policy_upper_of_sums

/-- info: 'Paper5.Feasible.policy_extended_of_sums'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Paper5.Feasible.policy_extended_of_sums

/-- info: 'Paper5.Feasible.controlTotal_five'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Paper5.Feasible.controlTotal_five

/-- info: 'Paper5.Feasible.policy_upper_five'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Paper5.Feasible.policy_upper_five

/-- info: 'Paper5.MeshChecks.row'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Paper5.MeshChecks.row

/-- info: 'Paper5.LowerData.Accepts.row'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Paper5.LowerData.Accepts.row

/-- info: 'Paper5.LowerData.Accepts.lower_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Paper5.LowerData.Accepts.lower_le

/-- info: 'Paper5.finite_certificate'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Paper5.finite_certificate

/-- info: 'Paper5.bracket'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Paper5.bracket

/-- info: 'Paper5.fine_checks'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Paper5.fine_checks

/-- info: 'Paper5.coarse_checks'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Paper5.coarse_checks

/-- info: 'Paper5.Example.covers_five'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Paper5.Example.covers_five

/-- info: 'Paper5.Example.covers_six'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Paper5.Example.covers_six

/-- info: 'Paper5.Example.accepts_upper'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Paper5.Example.accepts_upper

/-- info: 'Paper5.Example.accepts_lower_of_floors'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Paper5.Example.accepts_lower_of_floors

/-- info: 'Paper5.Example.at_five_of_floors'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Paper5.Example.at_five_of_floors

/-- info: 'Paper5.Example.at_six_of_floors'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Paper5.Example.at_six_of_floors

/-- info: 'Paper5.Example.upper_at_five'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Paper5.Example.upper_at_five

/-- info: 'Paper5.Example.upper_at_six'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Paper5.Example.upper_at_six

/-- info: 'Paper5.benchmark_of_floors'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Paper5.benchmark_of_floors

/-- info: 'Paper5.six_policy_of_floors'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Paper5.six_policy_of_floors

/-- info: 'Paper5.Feasible.policy_upper'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Paper5.Feasible.policy_upper

/-- info: 'Paper5.Application.interval_lower_of_floors'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Paper5.Application.interval_lower_of_floors

/-- info: 'Paper5.interval_of_floors'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Paper5.interval_of_floors

/-- info: 'Frontier.Benchmark.Generic.Check.Charge.prices_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Frontier.Benchmark.Generic.Check.Charge.prices_sound

/-- info: 'Frontier.Benchmark.Generic.Check.Tree.rows_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Frontier.Benchmark.Generic.Check.Tree.rows_sound

/-- info: 'Frontier.Benchmark.Generic.Check.Tree.base_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Frontier.Benchmark.Generic.Check.Tree.base_sound

/-- info: 'Frontier.Benchmark.Tail.of_integer'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Frontier.Benchmark.Tail.of_integer

/-- info: 'Frontier.Benchmark.Truncation.Exact.loss'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Frontier.Benchmark.Truncation.Exact.loss

/-- info: 'Frontier.Benchmark.Truncation.Exact.loss_at_diameter'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Frontier.Benchmark.Truncation.Exact.loss_at_diameter

/-- info: 'Frontier.Benchmark.Truncation.Exact.loss_bounded'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Frontier.Benchmark.Truncation.Exact.loss_bounded

/-- info: 'Frontier.Benchmark.Truncation.Exact.value_lower'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Frontier.Benchmark.Truncation.Exact.value_lower

/-- info: 'Frontier.Benchmark.Truncation.Exact.value_sharp'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Frontier.Benchmark.Truncation.Exact.value_sharp

/-- info: 'Frontier.Benchmark.Truncation.last_jump_lower'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Frontier.Benchmark.Truncation.last_jump_lower
