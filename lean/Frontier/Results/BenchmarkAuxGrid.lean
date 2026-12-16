/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.BenchmarkAuxData
public import Frontier.Results.BenchmarkQuarticGrid
public import Frontier.Results.BenchmarkQuarticBridge

/-!
# A second control weight on the same Gaussian prior

A larger signal step is chosen to keep the auxiliary certificate short.
The physical spacing between source points and all rational source weights
are unchanged. Both tests can therefore be applied to the very same path.
-/

@[expose] public section

open ProbabilityTheory Real

namespace Frontier.Benchmark.Generic.AuxTrial

noncomputable section

/-- Grid for the comparison with 70 percent of the original control weight. -/
def grid : Grid where
  hNum := 8373
  hDen := 50000
  K := 6
  M := 1
  W := 31
  R := 25
  half := 19
  p := 10
  P := 4294967296
  priorLo := AuxData.priorLo
  noiseLo := AuxData.noiseLo
  noiseHi := AuxData.noiseHi
  ctrlNum := 3148676979
  ctrlDen := 2351148343625
  T := AuxData.T
  rule := some (Quartic.rho (8373 / 50000))
  dilation := some (3766267477881 / 3761837349800)
  factor := 7 / 10

/-- The different integer grids represent exactly the same physical source cells. -/
theorem pitch : grid.d = QuarticTrial.grid.d := by
  norm_num [Grid.d, Grid.b, Grid.h, Grid.t, grid, QuarticTrial.grid]

/-- The two pairs of rational prior vectors are equal, including the last digit. -/
theorem same_prior : grid.prior = QuarticTrial.grid.prior := rfl

private theorem noiseAgreement : ∀ z : Fin 32,
    Quartic.Accept grid.P grid.hNum (grid.hDen * grid.M) z (grid.noiseLo z) (grid.noiseHi z) ∧
      2367 ≤ grid.noiseLo z := by
  decide +kernel

private theorem priorAgreement : ∀ a : Fin 2, ∀ i : Fin 39,
    2032967 ≤ grid.priorLo a i := by
  decide +kernel

private theorem mass_positive {a i z : ℕ} (ha : a < 2) (hi : i < grid.n) (hz : z ≤ grid.W) :
    0 < grid.massLo a i z := by
  unfold Grid.massLo
  refine lt_of_lt_of_le ?_ (Nat.div_le_div_right (Nat.mul_le_mul
    (priorAgreement ⟨a, ha⟩ ⟨i, hi⟩) (noiseAgreement ⟨z, Nat.lt_succ_of_le hz⟩).2))
  decide +kernel

private theorem noise_bounds {z : ℕ} (hz : z ≤ grid.W) :
    (grid.noiseLo z : ℝ) / grid.P ≤ grid.noise (z * (grid.h / grid.M)) ∧
    grid.noise (z * (grid.h / grid.M)) ≤ (grid.noiseHi z : ℝ) / grid.P := by
  have he : grid.h / grid.M = (grid.hNum : ℝ) / ↑(grid.hDen * grid.M : ℕ) := by
    norm_num [Grid.h, grid]
  have ha := Quartic.accept_spec (by decide : 0 < grid.P) (by decide : 0 < grid.hDen * grid.M)
    (noiseAgreement ⟨z, Nat.lt_succ_of_le hz⟩).1
  rw [← he] at ha
  have hn : grid.noise = Quartic.rho (grid.h / grid.M) := by
    funext y
    norm_num [Grid.noise, Grid.h, grid]
  rw [hn]
  exact ha

/-- The directed observation test applies at all 32 retained distances. -/
theorem spec : grid.Spec where
  h_pos := by norm_num [Grid.h, grid]
  b_pos := by norm_num [Grid.b, grid]
  b_sq := by norm_num [Grid.b, Grid.h, grid]
  d_pos := by rw [pitch]; exact QuarticTrial.spec.d_pos
  d_sq := by rw [pitch]; exact QuarticTrial.spec.d_sq
  F_pos := by norm_num [Grid.F, grid]
  M_pos := by decide
  P_pos := by decide
  mesh_le := by norm_num [Grid.h, grid]
  ctrl_pos := by decide
  factor_nonneg := by norm_num [grid]
  ctrl_eq := by norm_num [Grid.S, Grid.F, Grid.b, Grid.h, grid]
  prior_pos := QuarticTrial.spec.prior_pos
  mass_lower := mass_positive
  noise_spec := noise_bounds

theorem decoder : grid.DecoderBounds := by
  apply Grid.quartic_decoder
  norm_num [Grid.h, grid]

end

end Frontier.Benchmark.Generic.AuxTrial
