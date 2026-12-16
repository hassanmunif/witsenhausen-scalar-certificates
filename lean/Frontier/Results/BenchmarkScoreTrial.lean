/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.BenchmarkScoreAssembly
public import Frontier.Results.BenchmarkQuarticCore
public import Frontier.Results.BenchmarkAuxGrid

/-!
# Four integer comparisons for a single source distribution

Both meshes use the same coefficient for every interpolation of the respective
prior. A rational upper bound on the Gaussian damping factor suffices. The two
comparisons have different signal spacings and different risk coefficients.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Witsenhausen Finset Real

namespace Frontier.Benchmark.Generic.ScoreTrial

noncomputable section

/-- Rational denominator in the estimate of the averaged Gaussian density. -/
def den (G : Grid) : ℝ := 1 + (1 - G.t) * G.t / 2

/-- Mixing proportion of the identity decoder. -/
def mix (G : Grid) : ℝ := Dyadic.credit G.h (1 - G.c) * G.t * den G

theorem damping_le (G : Grid) (hp : 0 < G.b) (hd : 0 < den G) :
    G.b * Dyadic.damping G.h G.t ≤ G.b / den G := by
  have he : den G ≤ exp ((1 - G.t) * G.t / 2) := by
    rw [den, add_comm]
    exact add_one_le_exp _
  have hid : Dyadic.damping G.h G.t = (exp ((1 - G.t) * G.t / 2))⁻¹ := by
    unfold Dyadic.damping
    rw [neg_mul, neg_div, exp_neg]
    rfl
  rw [hid, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left hp.le hd he

/-- The two meshes use the same choice of the free parameter in Young's inequality. -/
def test (G : Grid) (hs : G.Spec) (hh : G.h ≤ 1) (hb : 1 ≤ G.b)
    (hc : G.c ≤ 1) (hd : 0 < den G) (ha : 0 ≤ mix G) (hu : mix G ≤ 1) :
    G.Comparison where
  q := 1 - G.c
  a := mix G
  m := G.b / den G
  L := 28
  h_le := hh
  b_ge := hb
  q_nonneg := sub_nonneg.mpr hc
  q_le := le_rfl
  a_nonneg := ha
  a_le := hu
  m_nonneg := div_nonneg hs.b_pos.le hd.le
  damping := damping_le G hs.b_pos hd
  cancel := by
    unfold mix
    field_simp
  L_pos := by norm_num

open Grid

/-- Comparison with the original control coefficient and 13-level intervals. -/
def fine : QuarticTrial.grid.Comparison := by
  apply test _ QuarticTrial.spec
  all_goals norm_num [mix, den, Dyadic.credit, c, b, t, h, QuarticTrial.grid]

/-- Comparison at 70 percent of that control coefficient with 10-level intervals. -/
def coarse : AuxTrial.grid.Comparison := by
  apply test _ AuxTrial.spec
  all_goals norm_num [mix, den, Dyadic.credit, c, b, t, h, AuxTrial.grid]

private theorem at_most_one : fine.eta ≤ 1 := by
  norm_num [Comparison.eta, Dyadic.weight, Dyadic.eta, fine, test, mix, den, Dyadic.credit,
    c, b, t, h, QuarticTrial.grid]

private theorem above_factor : AuxTrial.grid.factor < coarse.eta := by
  norm_num [Comparison.eta, Dyadic.weight, Dyadic.eta, coarse, test, mix, den, Dyadic.credit,
    c, b, t, h, AuxTrial.grid]

/-- The row comparison precedes the integration over all source shifts. -/
theorem rows (h₁ : QuarticTrial.grid.Floors) (h₂ : AuxTrial.grid.Floors) :
    QuarticTrial.grid.RealBounds (fine.combine coarse) := by
  have he : AuxTrial.grid.x = QuarticTrial.grid.x := by
    funext i
    rw [x, x, AuxTrial.pitch]
    rfl
  exact fine.combine_le coarse QuarticTrial.spec QuarticTrial.decoder h₁
    AuxTrial.spec AuxTrial.decoder h₂ rfl he AuxTrial.same_prior rfl at_most_one above_factor

private theorem mass_zero : Quadrature.total (QuarticTrial.grid.priorLo 0)
    QuarticTrial.grid.n = 53902467279 := by decide +kernel

private theorem mass_one : Quadrature.total (QuarticTrial.grid.priorLo 1)
    QuarticTrial.grid.n = 53542871623 := by decide +kernel

set_option maxHeartbeats 1200000 in
-- The two meshes have the same weight sums. Keep their packed digits opaque
-- by replacing the sums before evaluating the real rational expression.
/-- The central source cells alone yield this rational floor. -/
theorem target : 0.165432743979039 ≤ QuarticTrial.grid.combine (fine.combine coarse) := by
  have h₀ : Quadrature.total (AuxTrial.grid.priorLo 0) AuxTrial.grid.n = 53902467279 :=
    mass_zero
  have h₁ : Quadrature.total (AuxTrial.grid.priorLo 1) AuxTrial.grid.n = 53542871623 :=
    mass_one
  simp only [combine, Comparison.combine, Comparison.value, mass_zero, mass_one, h₀, h₁]
  norm_num [Comparison.eta, Dyadic.weight, Dyadic.eta, Dyadic.allowance, Dyadic.offset,
    fine, coarse, test, mix, den, Dyadic.credit, S, F, d, b, t, h, c, AuxTrial.grid, AuxData.T,
    QuarticTrial.grid]

/-- Lower bound conditional only on the two pairs of universal integer inequalities. -/
theorem of_integer (h₁ : QuarticTrial.grid.Floors) (h₂ : AuxTrial.grid.Floors) :
    (165432743979039 / 10 ^ 15 : ℝ) ≤ optimalCost (1 / 5) 5 :=
  le_trans (by norm_num) (target.trans (QuarticTrial.spec.of_rows QuarticTrial.cubic (rows h₁ h₂)))

end

end Frontier.Benchmark.Generic.ScoreTrial
