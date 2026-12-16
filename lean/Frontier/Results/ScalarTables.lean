/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.ScalarInputs
public import Frontier.Results.BenchmarkScoreTrial

/-!
# Two instances of the finite scalar mesh conditions

Reuse the exact grid arithmetic and positive masses of the two trials.
Check the directed five-point stencil independently at every retained
distance, including both endpoints of each observation window.
-/

@[expose] public section

open Frontier.Benchmark Frontier.Benchmark.Generic

namespace Paper5

private theorem checks_of_spec {G : Grid} (H : G.Spec) (hh : G.h ≤ 1) (hc : G.c ≤ 1)
    (hd : 0 < G.hDen) (hf : G.F = 1)
    (ha : ∀ z : Fin (G.W + 1), Quartic.Accept G.P G.hNum (G.hDen * G.M) z
      (G.noiseLo z) (G.noiseHi z)) : MeshChecks G where
  h_pos := H.h_pos
  h_le := hh
  b_pos := H.b_pos
  b_sq := H.b_sq
  d_pos := H.d_pos
  d_sq := H.d_sq
  M_pos := H.M_pos
  P_pos := H.P_pos
  hDen_pos := hd
  mesh_le := H.mesh_le
  ctrl_pos := H.ctrl_pos
  factor_nonneg := H.factor_nonneg
  c_le := hc
  ctrl_eq := by simpa only [hf, mul_one] using H.ctrl_eq
  prior_pos := by
    intro j hj i hi
    apply Nat.pos_of_ne_zero
    intro hz
    have hp := H.prior_pos hj hi
    simp [Grid.prior, hz] at hp
  mass_pos := fun _ hj _ hi _ hz ↦ H.mass_lower hj hi hz
  stencil := fun z hz ↦ ha ⟨z, Nat.lt_succ_of_le hz⟩

-- Each entry involves directed exponentials at all five stencil points.
set_option maxHeartbeats 4000000 in
-- The evaluator for the exponential is nested inside finite induction.
set_option maxRecDepth 8192 in
private theorem fine_stencil :
    let G := QuarticTrial.grid
    ∀ z : Fin 51, Quartic.Accept G.P G.hNum (G.hDen * G.M) z
      (G.noiseLo z) (G.noiseHi z) := by
  decide +kernel

private theorem coarse_stencil :
    let G := AuxTrial.grid
    ∀ z : Fin 32, Quartic.Accept G.P G.hNum (G.hDen * G.M) z
      (G.noiseLo z) (G.noiseHi z) := by
  decide +kernel

/-- The 13-level comparison passes all scalar mesh checks. -/
theorem fine_checks : MeshChecks QuarticTrial.grid :=
  checks_of_spec QuarticTrial.spec ScoreTrial.fine.h_le
    (sub_nonneg.mp (ScoreTrial.fine.q_nonneg.trans ScoreTrial.fine.q_le))
    (by decide) rfl fine_stencil

/-- The 10-level comparison passes all scalar mesh checks. -/
theorem coarse_checks : MeshChecks AuxTrial.grid :=
  checks_of_spec AuxTrial.spec ScoreTrial.coarse.h_le
    (sub_nonneg.mp (ScoreTrial.coarse.q_nonneg.trans ScoreTrial.coarse.q_le))
    (by decide) rfl coarse_stencil

end Paper5
