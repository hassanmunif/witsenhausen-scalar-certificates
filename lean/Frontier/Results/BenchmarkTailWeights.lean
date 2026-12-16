/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.BenchmarkInputs
public import Frontier.Results.BenchmarkGaussianMesh

/-!
# Allocating the inner mass of a Gaussian tail among four neighbors

The split is uniform over the entire interval of source translations.
Each tail contains five adjacent source cells. We compare the costs
at its innermost point and each of the four more distant points.
-/

@[expose] public section

open ProbabilityTheory Real

namespace Frontier.Benchmark.Tail

noncomputable section

def num : ℕ := 18809186749
def den : ℕ := 18742124875

/-- Spacing of the integer certificates in source coordinates. -/
def pitch : ℝ := (num : ℝ) / den

theorem pitch_le : pitch ≤ 1.004 := by norm_num [pitch, num, den]

theorem le_pitch : 1.003 ≤ pitch := by norm_num [pitch, num, den]

/-- At translation z, the point closest to the origin has index zero. -/
def site (z : ℝ) (i : ℕ) : ℝ := (20 + i : ℝ) * pitch + z

/-- Source density, without the width of the integration interval. -/
def mass (z : ℝ) (i : ℕ) : ℝ := gaussianPDFReal 0 25 (site z i)

theorem mass_nonneg (z : ℝ) (i : ℕ) : 0 ≤ mass z i := gaussianPDFReal_nonneg _ _ _

private def top (i : ℕ) := i * (39 + i) * num ^ 2
private def bot := 50 * den ^ 2

private theorem peak (i r : ℕ)
    (hi : 10000 * Dyadic.expHi Dyadic.precision (top i) bot 40 ≤ r * Dyadic.precision) :
    exp (-(i * (39 + (i : ℝ)) * pitch ^ 2) / 50) ≤ (r : ℝ) / 10000 := by
  have hp : 0 < Dyadic.precision := by decide
  have he := (Dyadic.exp_spec hp (by decide : 0 < bot) (top i) 40).2
  have ht : -(i * (39 + (i : ℝ)) * pitch ^ 2) / 50 = -(top i : ℝ) / bot := by
    unfold pitch top bot
    have hd : 0 < den := by decide
    push_cast
    field_simp
  rw [ht]
  refine he.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by norm_num), mul_comm _ (10000 : ℝ)]
  exact_mod_cast hi

private theorem decay {z : ℝ} (hz : -(pitch / 2) ≤ z) (i r : ℕ)
    (hi : 10000 * Dyadic.expHi Dyadic.precision (top i) bot 40 ≤ r * Dyadic.precision) :
    mass z i ≤ r / (10000 : ℝ) * mass z 0 := by
  have hp : 0 < pitch := by linarith only [le_pitch]
  have h := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hp.le)
    (show 0 ≤ z + pitch / 2 by linarith)
  have he : exp (-(site z i ^ 2 - site z 0 ^ 2) / 50) ≤ r / (10000 : ℝ) := by
    refine le_trans (exp_le_exp.mpr ?_) (peak i r hi)
    simp only [site, Nat.cast_zero]
    linarith only [h]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he (mass_nonneg z 0))
  simp only [mass, gaussianPDFReal, sub_zero, NNReal.coe_ofNat]
  rw [mul_left_comm, ← exp_add]
  exact le_of_eq (by congr 2; ring)

/-- The four comparisons together use at most the available innermost mass. -/
theorem budget {z : ℝ} (hz : -(pitch / 2) ≤ z) :
    3 / 5 * mass z 1 + 2 * mass z 2 + 7 / 2 * mass z 3 + 2 * mass z 4 ≤ mass z 0 := by
  have h₁ := decay hz 1 4468 (by decide +kernel)
  have h₂ := decay hz 2 1918 (by decide +kernel)
  have h₃ := decay hz 3 791 (by decide +kernel)
  have h₄ := decay hz 4 313 (by decide +kernel)
  push_cast at h₁ h₂ h₃ h₄
  linarith only [h₁, h₂, h₃, h₄, mass_nonneg z 0]

private theorem at_zero (i v : ℕ)
    (hi : v * 12533145 ≤ Dyadic.sourceLo (10 ^ 12) ((20 + i) * num) den * 1000) :
    (v : ℝ) / 10 ^ 9 ≤ mass 0 i := by
  have he := (Dyadic.source_spec (n := (20 + i) * num) (by decide : 0 < 10 ^ 12)
    (by decide : 0 < den)).1
  have hs : site 0 i = (((20 + i) * num : ℕ) : ℝ) / den := by
    unfold site pitch
    push_cast
    ring
  refine le_trans ?_ (Inputs.source_ineq (site 0 i))
  rw [hs]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 1 / (5 * 2.506629)))
  have hh : (v : ℝ) * 12533145 ≤
      (Dyadic.sourceLo (10 ^ 12) ((20 + i) * num) den : ℝ) * 1000 := by exact_mod_cast hi
  rw [show (((10 ^ 12 : ℕ)) : ℝ) = 10 ^ 12 by norm_num]
  field_simp
  linear_combination (1 / 1000) * hh

private theorem paired {z : ℝ} (hz : z ∈ Set.Icc (-(pitch / 2)) (pitch / 2))
    (i : ℕ) : 2 * 0.994 * mass 0 i ≤ mass z i + mass (-z) i := by
  have hu : z ^ 2 ≤ 0.3 := by
    have h₁ : -0.502 ≤ z := by linarith only [hz.1, pitch_le]
    have h₂ : z ≤ 0.502 := by linarith only [hz.2, pitch_le]
    nlinarith
  have he := density_symmetric_lower (site 0 i) z
  rw [show z + site 0 i = site z i by unfold site; ring,
    show -z + site 0 i = site (-z) i by unfold site; ring] at he
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (mass_nonneg 0 i)) he
  linarith only [hu]

/-- Total two-point contribution on one side at a given source shift. -/
def bonus (z : ℝ) : ℝ :=
  0.014 * mass z 1 + 0.100 * mass z 2 + 0.260 * mass z 3 + 0.140 * mass z 4

/-- The two symmetric tails contribute uniformly, including at the boundary. -/
theorem bonus_paired {z : ℝ} (hz : z ∈ Set.Icc (-(pitch / 2)) (pitch / 2)) :
    0.000002407 ≤ bonus z + bonus (-z) := by
  have h₁ := at_zero 1 11066 (by decide +kernel)
  have h₂ := at_zero 2 4654 (by decide +kernel)
  have h₃ := at_zero 3 1880 (by decide +kernel)
  have h₄ := at_zero 4 729 (by decide +kernel)
  push_cast at h₁ h₂ h₃ h₄
  unfold bonus
  linarith only [h₁, h₂, h₃, h₄, paired hz 1, paired hz 2, paired hz 3, paired hz 4]

end

end Frontier.Benchmark.Tail
