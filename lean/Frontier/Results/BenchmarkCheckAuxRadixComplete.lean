/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.BenchmarkCheckAuxRadixJ0Linked
public import Frontier.Results.BenchmarkCheckAuxRadixJ1Linked

/-!
# Verified lower bounds on the ordered integer paths

The packed path checker verifies the stages in reverse order.
The kernel checks every numerical comparison in the proof.
-/

@[expose] public section

set_option Elab.async false
set_option maxRecDepth 8192
-- Packed hexadecimal literals are single tokens.
set_option linter.style.longLine false

namespace Frontier.Benchmark.Generic
open Frontier.Benchmark.Generic.Check

/-- Each residue meets its own target for every admissible ordered integer path. -/
theorem BenchmarkCheckAuxRadix_lower (j : ℕ) (hj : j < 2) {v : ℕ}
    (r : (AuxData.row j).prices.chain.Run 0 [] v) : AuxData.T j ≤ v := by
  have h : j = 0 ∨ j = 1 := by omega
  rcases h with rfl | rfl
  · exact Tally.root_lower BenchmarkCheckAuxRadixJ0.step0 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) r
  · exact Tally.root_lower BenchmarkCheckAuxRadixJ1.step0 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) r

end Frontier.Benchmark.Generic
