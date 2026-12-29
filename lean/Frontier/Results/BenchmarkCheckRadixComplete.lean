/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.BenchmarkCheckPatternFineJ0Linked
public import Frontier.Results.BenchmarkCheckPatternFineJ1Linked

/-!
# Verified lower bounds on the ordered integer paths

The path checker verifies the stages in reverse order.
The kernel checks every numerical comparison in the proof.
-/

@[expose] public section

namespace Frontier.Benchmark.Generic

/-- Each residue meets its own target for every admissible ordered integer path. -/
theorem BenchmarkCheckRadix_lower (j : ℕ) (hj : j < 2) {v : ℕ}
    (r : (QuarticData.row j).prices.chain.Run 0 [] v) : QuarticData.T j ≤ v := by
  have h : j = 0 ∨ j = 1 := by omega
  rcases h with rfl | rfl
  · exact BenchmarkCheckPatternFineJ0.rooted0 [] v r
  · exact BenchmarkCheckPatternFineJ1.rooted0 [] v r

end Frontier.Benchmark.Generic
