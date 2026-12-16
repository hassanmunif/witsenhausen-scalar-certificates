/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.BenchmarkGaussianPairs
public import Frontier.Results.BenchmarkGaussianRow

/-!
# Products of endpoint masses on long Gaussian intervals

The mass near the midpoint of a long interval supplies the denominator.
Completing squares leaves a product of two translated Gaussian envelopes.
Separate summation of those envelopes preserves the sharp exponential rate.
-/

@[expose] public section

open Finset Real

namespace Frontier.Benchmark.Truncation.Exact

noncomputable section

/-- Uniformly spaced source locations with no centering hypothesis. -/
def site (r d : ℝ) (i : ℕ) := r + i * d

/-- Exact, unnormalized benchmark source weights. -/
def prior (r d : ℝ) (i : ℕ) := exp (-(site r d i) ^ 2 / 50)

theorem prior_pos (r d : ℝ) (i : ℕ) : 0 < prior r d i := exp_pos _

variable {i j p n : ℕ} {r d T : ℝ}

/-- The entries here only need to be on the side of the midpoint toward zero.
Using a whole mesh step of slack avoids separate formulas for odd and even lengths. -/
private lemma central (r : ℝ) (hd : 0 < d) (hd' : d ≤ 2) (h : i ≤ j)
    (hl : 2 ≤ ((j : ℝ) - i) * d) :
    ∃ a b : ℕ, Ico a b ⊆ Ico i (j + 1) ∧
      1 ≤ (#(Ico a b) : ℝ) * d ∧
      ∀ k ∈ Ico a b, site r d k ^ 2 ≤ ((site r d i + site r d j) / 2) ^ 2 + 4 := by
  let m := (site r d i + site r d j) / 2
  let N := ⌊1 / d⌋₊
  have hn : (N : ℝ) * d ≤ 1 :=
    (le_div_iff₀ hd).mp (Nat.floor_le (by positivity))
  have hm : 1 ≤ ((N : ℝ) + 1) * d :=
    ((div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (1 / d))).le
  have hN : i + 2 * N ≤ j := by
    have hh : (i : ℝ) + 2 * N ≤ j := by
      apply le_of_mul_le_mul_right _ hd
      linarith only [hn, hl]
    exact_mod_cast hh
  let a := if 0 ≤ m then i + (j - i) / 2 - N else j - (j - i) / 2
  refine ⟨a, a + N + 1, ?_, ?_, ?_⟩
  · intro k hk
    simp only [mem_Ico] at hk ⊢
    unfold a at hk
    split_ifs at hk <;> omega
  · rw [Nat.card_Ico, show a + N + 1 - a = N + 1 by omega]
    push_cast
    exact hm
  · intro k hk
    obtain ⟨h₁, h₂⟩ := mem_Ico.mp hk
    have hg : |site r d k| ^ 2 ≤ m ^ 2 + 4 := by
      rw [sq_abs]
      unfold a at h₁ h₂
      split_ifs at h₁ h₂ with h₀
      · have hk₁ : 2 * (k : ℝ) ≤ (i : ℝ) + j := by
          exact_mod_cast (show 2 * k ≤ i + j by omega)
        have hk₂ : (i : ℝ) + j ≤ 2 * k + 2 * N + 1 := by
          exact_mod_cast (show i + j ≤ 2 * k + 2 * N + 1 by omega)
        have ha : site r d k ≤ m := by
          unfold m site
          linarith only [mul_le_mul_of_nonneg_right hk₁ hd.le]
        have hb : m - 2 ≤ site r d k := by
          unfold m site
          linarith only [mul_le_mul_of_nonneg_right hk₂ hd.le, hn, hd']
        have hs : (m - site r d k) ^ 2 ≤ 2 ^ 2 :=
          pow_le_pow_left₀ (sub_nonneg.mpr ha) (by linarith only [hb]) _
        linarith only [hs, mul_nonneg h₀ (sub_nonneg.mpr ha)]
      · have hk₁ : (i : ℝ) + j ≤ 2 * k := by
          exact_mod_cast (show i + j ≤ 2 * k by omega)
        have hk₂ : 2 * (k : ℝ) ≤ (i : ℝ) + j + 2 * N + 1 := by
          exact_mod_cast (show 2 * k ≤ i + j + 2 * N + 1 by omega)
        have ha : m ≤ site r d k := by
          unfold m site
          linarith only [mul_le_mul_of_nonneg_right hk₁ hd.le]
        have hb : site r d k ≤ m + 2 := by
          unfold m site
          linarith only [mul_le_mul_of_nonneg_right hk₂ hd.le, hn, hd']
        have hs : (site r d k - m) ^ 2 ≤ 2 ^ 2 :=
          pow_le_pow_left₀ (sub_nonneg.mpr ha) (by linarith only [hb]) _
        linarith only [hs, mul_nonneg (neg_nonneg.mpr (le_of_not_ge h₀))
          (sub_nonneg.mpr ha)]
    rwa [sq_abs] at hg

/-- For a long interval the prior has mass at least half the midpoint weight
divided by the mesh step. -/
theorem midpoint (r : ℝ) (hd : 0 < d) (hd' : d ≤ 2) (h : i ≤ j)
    (hl : 2 ≤ ((j : ℝ) - i) * d) :
    exp (-((site r d i + site r d j) / 2) ^ 2 / 50) ≤
      2 * d * spanMass (prior r d) i j := by
  obtain ⟨a, b, sub, hcount, hs⟩ := central r hd hd' h hl
  let u := -((site r d i + site r d j) / 2) ^ 2 / 50
  have hu (k : ℕ) (hk : k ∈ Ico a b) : exp u ≤ 2 * prior r d k := by
    have he : exp u * exp (-(4 / 50)) ≤ prior r d k := by
      rw [← exp_add]
      apply exp_le_exp.mpr
      unfold u
      linarith only [hs k hk]
    have ha : (1 / 2 : ℝ) ≤ exp (-(4 / 50)) := by
      linarith only [add_one_le_exp (-(4 / 50))]
    linarith only [he, mul_le_mul_of_nonneg_left ha (exp_pos u).le]
  have hsum : ∑ k ∈ Ico a b, prior r d k ≤ spanMass (prior r d) i j :=
    sum_le_sum_of_subset_of_nonneg sub fun k _ _ ↦ (prior_pos _ _ k).le
  have hv := sum_le_sum hu
  rw [sum_const, nsmul_eq_mul, ← mul_sum] at hv
  change exp u ≤ _
  linarith only [mul_le_mul_of_nonneg_right hcount (exp_pos u).le,
    mul_le_mul_of_nonneg_left hv hd.le, mul_le_mul_of_nonneg_left hsum hd.le]

/-- A translated Gaussian with variance fifty. -/
def envelope (r d : ℝ) (i : ℕ) := exp (-(site r d i) ^ 2 / 100)

theorem envelope_pos (r d : ℝ) (i : ℕ) : 0 < envelope r d i := exp_pos _

/-- Endpoints separated by six or more units have enough *interior* mass.
Removing a mesh step at both ends leaves the same midpoint. -/
theorem inside (r : ℝ) (hd : 0 < d) (hd' : d ≤ 2) (h : i + 1 < j)
    (hl : 6 ≤ ((j : ℝ) - i) * d) :
    exp (-((site r d i + site r d j) / 2) ^ 2 / 50) ≤
      2 * d * ∑ k ∈ Ico (i + 1) j, prior r d k := by
  have hh : ((j - 1 : ℕ) : ℝ) = j - (1 : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hs : 2 ≤ (((j - 1 : ℕ) : ℝ) - (i + 1 : ℕ)) * d := by
    rw [hh, Nat.cast_add, Nat.cast_one]
    linarith only [hl, hd']
  have hm := midpoint r hd hd' (by omega : i + 1 ≤ j - 1) hs
  have he : site r d (i + 1) + site r d (j - 1) = site r d i + site r d j := by
    unfold site
    rw [hh, Nat.cast_add, Nat.cast_one]
    ring
  rwa [he, spanMass, show j - 1 + 1 = j by omega] at hm

/-- Separate the two endpoint indices with no loss in the exponent T²/100. -/
theorem ratio (r : ℝ) (hd : 0 < d) (hd' : d ≤ 2) (h : i + 1 < j)
    (ht : 6 ≤ T) (hl : T ≤ ((j : ℝ) - i) * d) :
    prior r d i * prior r d j / (∑ k ∈ Ico (i + 1) j, prior r d k) ≤
      2 * d * exp (-T ^ 2 / 100) *
        envelope (r + T / 2) d i * envelope (r - T / 2) d j := by
  let L := site r d j - site r d i
  have hg : T ≤ L := by unfold L site; linarith only [hl]
  let a := exp (-T ^ 2 / 100) * envelope (r + T / 2) d i * envelope (r - T / 2) d j
  have ha : 0 ≤ a := by unfold a envelope; positivity
  have hm : prior r d i * prior r d j ≤
      exp (-((site r d i + site r d j) / 2) ^ 2 / 50) * a := by
    unfold prior a envelope
    simp only [← exp_add]
    apply exp_le_exp.mpr
    have hv := mul_nonneg (sub_nonneg.mpr hg) (show 0 ≤ L + 3 * T by linarith)
    unfold L site at hv
    unfold site
    linarith only [hv]
  have hp : 0 < ∑ k ∈ Ico (i + 1) j, prior r d k :=
    sum_pos (fun k _ ↦ prior_pos _ _ k) ⟨i + 1, mem_Ico.mpr ⟨le_rfl, h⟩⟩
  rw [div_le_iff₀ hp]
  exact hm.trans ((mul_le_mul_of_nonneg_right (inside r hd hd' h (ht.trans hl)) ha).trans_eq
    (by unfold a; ring))

/-- The extra factor d is the source integration scale. -/
theorem prior_le (r : ℝ) (hd : 0 < d) (hd' : d ≤ 2) (n : ℕ) :
    d * ∑ i ∈ range n, prior r d i ≤ 32 := by
  have hx (i : ℕ) : site r d (i + 1) = site r d i + d := by
    unfold site
    push_cast
    ring
  have hw (i : ℕ) (_ : i < n) :
      prior r d i ≤ exp ((-(site r d i) ^ 2 + |site r d i| * d) / 50) := by
    apply exp_le_exp.mpr
    linarith only [mul_nonneg (abs_nonneg (site r d i)) hd.le]
  have h := gaussian_tail hd hd' (le_refl (0 : ℝ)) hx hw
  simpa using h

theorem envelope_le (r : ℝ) (hd : 0 < d) (hd' : d ≤ 2) (n : ℕ) :
    d * ∑ i ∈ range n, envelope r d i ≤ 64 := by
  have hv (i : ℕ) (_ : i ∈ range n) :
      envelope r d i ≤ prior (r / 2) (d / 2) i := by
    apply exp_le_exp.mpr
    rw [show site (r / 2) (d / 2) i = site r d i / 2 by unfold site; ring]
    linarith only [sq_nonneg (site r d i)]
  linarith only [mul_le_mul_of_nonneg_left (sum_le_sum hv) hd.le,
    prior_le (r / 2) (half_pos hd) (by linarith only [hd']) n]

end

end Frontier.Benchmark.Truncation.Exact
