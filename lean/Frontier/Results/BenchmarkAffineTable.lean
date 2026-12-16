/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.BenchmarkAffineBound
public import Frontier.Results.BenchmarkCdfCache

/-!
# Signed lookups for the explicit affine decoder

The CDF upper endpoint at large positive arguments is capped at one.
Reflection exchanges upper and lower CDF endpoints and leaves both
density endpoints unchanged.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace Frontier.Benchmark.Affine

/-- Clip at the probability scale on the positive half-line. -/
def positive (n : ℕ) : Bounds :=
  ⟨Cached.cdfLo n, min (Cached.cdfHi n : ℤ) P, Cached.phiLo n, Cached.phiHi n⟩

/-- Exact reflection of a signed enclosure. -/
def flip (b : Bounds) : Bounds := ⟨P - b.high, P - b.low, b.pLow, b.pHigh⟩

/-- Full signed table, including arguments outside the stored range. -/
def table (n : ℤ) : Bounds :=
  if n < 0 then flip (positive n.natAbs) else positive n.natAbs

theorem positive_spec (n : ℕ) : (positive n).Encloses
    (Upper.cdf ((n : ℝ) / D)) (gaussianPDFReal 0 1 ((n : ℝ) / D)) := by
  let z := (n : ℝ) / D
  have hc : (Cached.cdfLo n : ℝ) / P ≤ Upper.cdf z ∧
      Upper.cdf z ≤ (Cached.cdfHi n : ℝ) / P := by
    simpa only [Cdf.scale, P, z, D, Nat.cast_ofNat, Int.cast_ofNat, Upper.cdf] using
      Cached.cdf_spec n
  have hp : (Cached.phiLo n : ℝ) / P ≤ gaussianPDFReal 0 1 z ∧
      gaussianPDFReal 0 1 z ≤ (Cached.phiHi n : ℝ) / P := by
    simpa only [Cdf.scale, P, z, D, Nat.cast_ofNat, Int.cast_ofNat] using Cached.phi_spec n
  have h : 0 < (P : ℝ) := by norm_num [P]
  have h₁ : (P : ℝ) * Upper.cdf z ≤ P := mul_le_of_le_one_right h.le (Cdf.value_le_one z)
  simp only [Bounds.Encloses, positive, Int.cast_natCast, Int.cast_min]
  exact ⟨(div_le_iff₀' h).mp hc.1, le_min ((le_div_iff₀' h).mp hc.2) h₁,
    (div_le_iff₀' h).mp hp.1, (le_div_iff₀' h).mp hp.2⟩

theorem flip_spec {b : Bounds} {z : ℝ} (hb : b.Encloses (Upper.cdf z) (gaussianPDFReal 0 1 z)) :
    (flip b).Encloses (Upper.cdf (-z)) (gaussianPDFReal 0 1 (-z)) := by
  have hc : Upper.cdf (-z) = 1 - Upper.cdf z := Cdf.value_neg _
  rw [hc, Cdf.density_neg, Bounds.Encloses, mul_sub, mul_one]
  simp only [flip, Int.cast_sub]
  exact ⟨sub_le_sub_left hb.2.1 _, sub_le_sub_left hb.1 _, hb.2.2⟩

/-- The arithmetic bound on every signed integer argument. -/
theorem accurate : Accurate table := by
  intro n
  have h := positive_spec n.natAbs
  rw [Nat.cast_natAbs, Int.cast_abs] at h
  rw [table]
  split_ifs with hn
  · rw [abs_of_nonpos (by exact_mod_cast hn.le : (n : ℝ) ≤ 0), neg_div] at h
    simpa only [neg_neg] using flip_spec h
  · rw [abs_of_nonneg (by exact_mod_cast le_of_not_gt hn : (0 : ℝ) ≤ n)] at h
    exact h

/-- It suffices to check adjacent cuts in a finite policy. -/
theorem sorted {n : ℕ} (f : ℕ → ℤ)
    (h : ∀ i : Fin (n - 1), f i ≤ f ((i : ℕ) + 1)) : MonotoneOn f (Set.Iio n) := by
  intro i hi j hj hij
  change j < n at hj
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    exact le_trans (ih (by omega)) (h ⟨j, by omega⟩)

/-- An equality of two consecutive running totals certified separately. -/
theorem block_add (f : ℕ → ℤ) (i n : ℕ) :
    Policy.total f (i + n) = Policy.total f i + Policy.total (fun j ↦ f (i + j)) n := by
  rw [Policy.total_eq, Policy.total_eq, Policy.total_eq, sum_range_add]

/-- Add one checked block to a previously established signed sum. -/
theorem advance {f : ℕ → ℤ} {i n : ℕ} {u v w : ℤ}
    (h₁ : Policy.total f i = u) (h₂ : Policy.total (fun j ↦ f (i + j)) n = v)
    (h₃ : u + v = w) : Policy.total f (i + n) = w := by
  rw [block_add, h₁, h₂, h₃]

end Frontier.Benchmark.Affine
