/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.BenchmarkQuarticGrid
public import Frontier.Results.BenchmarkQuarticData
public import Frontier.Results.BenchmarkCubicAssembly
public import Frontier.Results.BenchmarkQuarticBridge

/-!
# From the two quartic integer rows to the scalar benchmark

The source and observation tables and the passage to real shifts are
fixed here. The two remaining hypotheses range over every complete
integer run. A minimizing path alone would not meet these hypotheses.
-/

@[expose] public section

open Witsenhausen

namespace Frontier.Benchmark.Generic.QuarticTrial

/-- This particular grid uses the fourth-order observation kernel. -/
theorem decoder : grid.DecoderBounds := by
  apply Grid.quartic_decoder
  norm_num [Grid.h, grid]

/-- Every checked pair of integer floors yields the indicated global lower bound. -/
theorem of_integer (H : ∀ a < 2, ∀ v, (QuarticData.row a).prices.chain.Run 0 [] v →
    QuarticData.T a ≤ v) :
    (165392663486083 / 10 ^ 15 : ℝ) ≤ optimalCost (1 / 5) 5 := by
  refine le_trans ?_ (spec.of_runs cubic decoder rfl H)
  exact le_trans (by norm_num) target

end Frontier.Benchmark.Generic.QuarticTrial
