/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.BenchmarkGridProjection
public import Frontier.Results.BenchmarkQuarticSampling

/-!
# Fourth-order decoder bounds for a finite input grid
-/

@[expose] public section

namespace Frontier.Benchmark.Generic.Grid

open Quartic

/-- The fourth-order corrected density pays for the same integer decoder
charges with no global attenuation. -/
theorem quartic_decoder (G : Grid) (h : G.rule = some (rho (G.h / G.M))) :
    G.DecoderBounds where
  pos x := by
    rw [noise, h]
    exact rho_pos _ _
  neg x := by
    simp only [noise, h]
    exact rho_neg _ _
  windows := by
    intro n w s g A B hw hg hA hb he r Z C hC
    simp only [noise, h] at hC
    simp only [F, h, one_mul]
    exact Quartic.sampling_bound hw hg hA hb he r Z C hC

end Frontier.Benchmark.Generic.Grid
