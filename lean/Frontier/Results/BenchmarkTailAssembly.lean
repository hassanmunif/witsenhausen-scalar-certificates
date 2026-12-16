/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.BenchmarkTailStar
public import Frontier.Results.BenchmarkScoreTrial

/-!
# Retaining ten additional source cells in the scalar converse

The two integer certificates price the inner 39 cells. Each of the two
adjacent groups of five cells has its own two-point comparison. The
remaining source tails are omitted, using nonnegativity.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Witsenhausen Finset Real

namespace Frontier.Benchmark.Tail

open Generic

noncomputable section

/-- The extra source cells have the same spacing as the weighted lattice rows. -/
theorem pitch_eq : QuarticTrial.grid.d = pitch := by
  norm_num [Grid.d, Grid.b, Grid.t, Grid.h, QuarticTrial.grid, pitch, num, den]

private lemma site_gap (z : ℝ) (i : ℕ) :
    |site z i - site z 0| = (i : ℝ) * pitch := by
  have hp : 0 ≤ pitch := by linarith only [le_pitch]
  rw [show site z i - site z 0 = (i : ℝ) * pitch by simp [site]; ring,
    abs_of_nonneg (by positivity)]

private def term (s : ℕ → ℝ) (g : ℝ → ℝ) (z : ℝ) (i : ℕ) : ℝ :=
  let x := ((i : ℝ) - 24) * pitch + z
  gaussianPDFReal 0 25 x * stage1PointwiseCost (1 / 5) g x (s i)

private lemma outer {z : ℝ} (hz : z ∈ Set.Icc (-(pitch / 2)) (pitch / 2))
    (s : ℕ → ℝ) {g : ℝ → ℝ} (hg : Measurable g)
    {A B : ℝ} (hA : 0 ≤ A) (hl : ∀ y, |g y| ≤ A * |y| + B) :
    0.000002407 ≤ (∑ i ∈ range 5, term s g z i) +
      ∑ i ∈ range 5, term s g z (44 + i) := by
  have hx (i : ℕ) : |-site (-z) i - -site (-z) 0| = (i : ℝ) * pitch := by
    rw [neg_sub_neg, abs_sub_comm, site_gap]
  have h₁ := one_side (neg_le_neg hz.2) (fun i ↦ -site (-z) i)
    (fun i ↦ s (5 - 1 - i)) hx hg hA hl
  have h₂ := one_side hz.1 (site z) (fun i ↦ s (44 + i)) (site_gap z) hg hA hl
  refine (bonus_paired hz).trans ?_
  rw [add_comm (bonus _)]
  refine add_le_add (h₁.trans (le_of_eq ?_)) (h₂.trans (le_of_eq ?_))
  · conv_rhs => rw [← sum_range_reflect]
    refine sum_congr rfl fun i hi ↦ ?_
    have hi' : i ≤ 5 - 1 := by have := mem_range.mp hi; omega
    have hx' : (((5 - 1 - i : ℕ) : ℝ) - 24) * pitch + z = -site (-z) i := by
      rw [Nat.cast_sub hi']
      norm_num [site]
      ring
    simp only [term, hx', mass, gaussianPDFReal, sub_zero, neg_sq]
  · refine sum_congr rfl fun i _ ↦ ?_
    have hx' : (((44 + i : ℕ) : ℝ) - 24) * pitch + z = site z i := by
      unfold site
      push_cast
      ring
    simp only [term, hx', mass]

private abbrev values := ScoreTrial.fine.combine ScoreTrial.coarse

private lemma inner (h₁ : QuarticTrial.grid.Floors) (h₂ : AuxTrial.grid.Floors)
    {z : ℝ} (hz : z ∈ Set.Icc (-(pitch / 2)) (pitch / 2)) {s : ℕ → ℝ}
    (hs : MonotoneOn s (Set.Iio 49)) {g : ℝ → ℝ} (hg : Monotone g)
    {A B : ℝ} (hA : 0 ≤ A) (hl : ∀ y, |g y| ≤ A * |y| + B) :
    QuarticTrial.grid.profile values z ≤ ∑ i ∈ range 39, term s g z (5 + i) := by
  have hs' : MonotoneOn (fun i ↦ s (5 + i)) (Set.Iio QuarticTrial.grid.n) := by
    change MonotoneOn _ (Set.Iio 39)
    intro i hi j hj hij
    change i < 39 at hi
    change j < 39 at hj
    exact hs (show 5 + i < 49 by omega) (show 5 + j < 49 by omega) (by omega)
  rw [← pitch_eq] at hz
  refine (QuarticTrial.spec.profile_le QuarticTrial.cubic (ScoreTrial.rows h₁ h₂)
    hz hs' hg hA hl).trans (le_of_eq ?_)
  refine sum_congr rfl fun i _ ↦ ?_
  have hx : (((5 + i : ℕ) : ℝ) - 24) * pitch + z = QuarticTrial.grid.x i + z := by
    rw [Grid.x, pitch_eq]
    change _ = ((i : ℝ) - (19 : ℕ)) * pitch + z
    push_cast
    ring
  simp only [term, hx]

private lemma integral (h₁ : QuarticTrial.grid.Floors) (h₂ : AuxTrial.grid.Floors) :
    0.000002407 * pitch + QuarticTrial.grid.combine values ≤ optimalCost (1 / 5) 5 := by
  have hc := Grid.profile_continuous QuarticTrial.grid values
  have hp : 0 < pitch := by linarith only [le_pitch]
  have h := continuous_lower (half := 24) hp
    ((continuous_const (y := (0.000002407 : ℝ))).add hc) (by
      intro z hz s hs g A B hg hA hl
      have ho := outer hz s hg.measurable hA hl
      have hi := inner h₁ h₂ hz hs hg hA hl
      change 0.000002407 + QuarticTrial.grid.profile values z ≤
        ∑ i ∈ range (44 + 5), term s g z i
      rw [sum_range_add _ 44 5, show 44 = 5 + 39 by decide, sum_range_add _ 5 39]
      exact (add_le_add ho hi).trans_eq (add_right_comm _ _ _))
  change (∫ z in -(pitch / 2)..(pitch / 2),
    0.000002407 + QuarticTrial.grid.profile values z) ≤ _ at h
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul,
    ← pitch_eq, QuarticTrial.spec.profile_integral] at h
  rw [pitch_eq] at h
  linarith only [h]

/-- Four universal integer inequalities give a lower bound for all Borel policies. -/
theorem of_integer (h₁ : QuarticTrial.grid.Floors) (h₂ : AuxTrial.grid.Floors) :
    (165435159591612 / 10 ^ 15 : ℝ) ≤ optimalCost (1 / 5) 5 := by
  refine le_trans ?_ (integral h₁ h₂)
  have he : 165435159591612 / (10 : ℝ) ^ 15 ≤ 0.000002407 * pitch + 0.165432743979039 := by
    norm_num [pitch, num, den]
  exact he.trans (add_le_add le_rfl ScoreTrial.target)

end

end Frontier.Benchmark.Tail
