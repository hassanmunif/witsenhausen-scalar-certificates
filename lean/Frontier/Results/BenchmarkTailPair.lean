/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.BenchmarkExp
public import control_lean.Probability.GaussianMMSE

/-!
# Four simultaneous two-point comparisons for the discarded tails

Each comparison allocates part of the central mass of a five-point row to
one of its four neighbors. The lower bound on binary estimation risk need
only be checked between finitely many endpoints, by unimodality.
-/

@[expose] public section

open ProbabilityTheory Real

namespace Frontier.Benchmark.Tail

noncomputable section

/-- Requirements on the sum of the two risks at four possible source distances. -/
def Adequate (d y r : ℝ) : Prop :=
  0.014 ≤ 3 / 200 * (d - y) ^ 2 + 3 / 5 * r ∧
  0.100 ≤ 2 / 75 * (2 * d - y) ^ 2 + r ∧
  0.260 ≤ 7 / 225 * (3 * d - y) ^ 2 + r ∧
  0.140 ≤ 2 / 75 * (4 * d - y) ^ 2 + r

private lemma small {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1) :
    7 / 18 * y ^ 2 ≤ 2 * twoPointMMSELower (y / 2) := by
  have hs : y ^ 2 ≤ 1 := by nlinarith
  have hb : √(1 + (y / 2) ^ 2) ≤ 9 / 8 :=
    sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have hi : 2 / 9 * y ^ 2 ≤ (y / 2) ^ 2 / √(1 + (y / 2) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg y)]
  have he : 7 / 8 ≤ exp (-(y / 2) ^ 2 / 2) := by
    linarith only [hs, add_one_le_exp (-(y / 2) ^ 2 / 2)]
  unfold twoPointMMSELower
  linarith only [mul_le_mul hi he (by norm_num) (by positivity)]

private lemma at_small {d y r : ℝ} (hd : 1.003 ≤ d) (hy : y ≤ 1)
    (hr : 7 / 18 * y ^ 2 ≤ r) : Adequate d y r := by
  have hm (j : ℝ) (hj : 1 ≤ j) :
      (j * 1.003 - y) ^ 2 ≤ (j * d - y) ^ 2 := by
    have hl := mul_le_mul_of_nonneg_left hd (show 0 ≤ j by linarith)
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hs := sq_nonneg (((3 / 200) + 3 / 5 * (7 / 18)) * y - (3 / 200) * (1 * 1.003))
    linarith only [hm 1 (by norm_num), hs, hr]
  · have hs := sq_nonneg (((2 / 75) + 1 * (7 / 18)) * y - (2 / 75) * (2 * 1.003))
    linarith only [hm 2 (by norm_num), hs, hr]
  · have hs := sq_nonneg (((7 / 225) + 1 * (7 / 18)) * y - (7 / 225) * (3 * 1.003))
    linarith only [hm 3 (by norm_num), hs, hr]
  · have hs := sq_nonneg (((2 / 75) + 1 * (7 / 18)) * y - (2 / 75) * (4 * 1.003))
    linarith only [hm 4 (by norm_num), hs, hr]

private lemma at_middle {d y r : ℝ} (hr : 0.260 ≤ r) : Adequate d y r := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [hr, sq_nonneg (d - y)]
  · linarith only [hr, sq_nonneg (2 * d - y)]
  · linarith only [hr, sq_nonneg (3 * d - y)]
  · linarith only [hr, sq_nonneg (4 * d - y)]

private lemma at_large {d y r z v : ℝ} (hd : d ≤ 1.004) (hz : 4.75 ≤ z)
    (hy : z ≤ y) (hr : v ≤ r) (hv : 0 ≤ v)
    (h₃ : 0.260 ≤ 7 / 225 * (3 * 1.004 - z) ^ 2 + v)
    (h₄ : 0.140 ≤ 2 / 75 * (4 * 1.004 - z) ^ 2 + v) : Adequate d y r := by
  have hm (j : ℝ) (hj : 0 ≤ j) (hj' : j ≤ 4) :
      (j * 1.004 - z) ^ 2 ≤ (j * d - y) ^ 2 := by
    rw [← neg_sq, ← neg_sq (j * d - y)]
    exact pow_le_pow_left₀ (by linarith) (by
      linarith only [mul_le_mul_of_nonneg_left hd hj, hy]) _
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hu : (4.75 - 1.004) ^ 2 ≤ (y - d) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) _
    linarith only [hu, hr, hv]
  · have hu : (4.75 - 2 * 1.004) ^ 2 ≤ (y - 2 * d) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) _
    linarith only [hu, hr, hv]
  · linarith only [hm 3 (by norm_num) (by norm_num), h₃, hr]
  · linarith only [hm 4 (by norm_num) (by norm_num), h₄, hr]

/-- At gap k/4, R bounds the radical at scale 10000. -/
private lemma point (k R v : ℕ) (hR : 0 < R)
    (hs : (64 + k ^ 2) * 10000 ^ 2 ≤ 64 * R ^ 2)
    (hu : v * 32 * Dyadic.precision * R ≤
      k ^ 2 * Dyadic.expLo Dyadic.precision (k ^ 2) 128 40 * 10000000) :
    (v : ℝ) / 1000 ≤ 2 * twoPointMMSELower ((k : ℝ) / 8) := by
  have hp : 0 < Dyadic.precision := by decide
  have he := (Dyadic.exp_spec hp (by decide : 0 < 128) (k ^ 2) 40).1
  let e := Dyadic.expLo Dyadic.precision (k ^ 2) 128 40
  have hs' : (64 + (k : ℝ) ^ 2) * 10000 ^ 2 ≤ 64 * (R : ℝ) ^ 2 := by exact_mod_cast hs
  have hu' : (v : ℝ) * 32 * Dyadic.precision * R ≤
      (k : ℝ) ^ 2 * e * 10000000 := by exact_mod_cast hu
  have hsqrt : √(1 + ((k : ℝ) / 8) ^ 2) ≤ (R : ℝ) / 10000 :=
    sqrt_le_iff.mpr ⟨by positivity, by linarith only [hs']⟩
  have hex : (e : ℝ) / Dyadic.precision ≤ exp (-((k : ℝ) / 8) ^ 2 / 2) := by
    rw [show -((k : ℝ) / 8) ^ 2 / 2 = -(↑(k ^ 2 : ℕ) : ℝ) / (128 : ℕ) by push_cast; ring]
    exact he
  unfold twoPointMMSELower
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul
    (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hsqrt)
    hex (by positivity) (by positivity)) (by norm_num : (0 : ℝ) ≤ 2))
  field_simp
  linarith only [hu']

private lemma on_band {a b y p q v : ℝ} (ha : 0 ≤ a) (hy : a ≤ y) (hy' : y ≤ b)
    (hp : p ≤ 2 * twoPointMMSELower (a / 2)) (hq : q ≤ 2 * twoPointMMSELower (b / 2))
    (h₁ : v ≤ p) (h₂ : v ≤ q) : v ≤ 2 * twoPointMMSELower (y / 2) := by
  have h := min_le_twoPointMMSELower_of_mem_Icc (by positivity : 0 ≤ a / 2)
    (show y / 2 ∈ Set.Icc (a / 2) (b / 2) from ⟨by linarith, by linarith⟩)
  have hl : v / 2 ≤ min (twoPointMMSELower (a / 2)) (twoPointMMSELower (b / 2)) :=
    le_min (by linarith only [hp, h₁]) (by linarith only [hq, h₂])
  linarith only [hl.trans h]

private lemma e0 : 390 / 1000 ≤ 2 * twoPointMMSELower (1 / 2) := by
  convert point 4 11181 390 (by decide) (by decide +kernel) (by decide +kernel) using 1
  norm_num

private lemma e1 : 260 / 1000 ≤ 2 * twoPointMMSELower (4.75 / 2) := by
  convert point 19 25770 260 (by decide) (by decide +kernel) (by decide +kernel) using 1
  norm_num

private lemma e2 : 203 / 1000 ≤ 2 * twoPointMMSELower (5 / 2) := by
  convert point 20 26926 203 (by decide) (by decide +kernel) (by decide +kernel) using 1
  norm_num

private lemma e3 : 156 / 1000 ≤ 2 * twoPointMMSELower (5.25 / 2) := by
  convert point 21 28091 156 (by decide) (by decide +kernel) (by decide +kernel) using 1
  norm_num

private lemma e4 : 117 / 1000 ≤ 2 * twoPointMMSELower (5.5 / 2) := by
  convert point 22 29262 117 (by decide) (by decide +kernel) (by decide +kernel) using 1
  norm_num

private lemma e5 : 87 / 1000 ≤ 2 * twoPointMMSELower (5.75 / 2) := by
  convert point 23 30440 87 (by decide) (by decide +kernel) (by decide +kernel) using 1
  norm_num

private lemma e6 : 63 / 1000 ≤ 2 * twoPointMMSELower (6 / 2) := by
  convert point 24 31623 63 (by decide) (by decide +kernel) (by decide +kernel) using 1
  norm_num

private lemma e7 : 45 / 1000 ≤ 2 * twoPointMMSELower (6.25 / 2) := by
  convert point 25 32812 45 (by decide) (by decide +kernel) (by decide +kernel) using 1
  norm_num

private lemma e8 : 31 / 1000 ≤ 2 * twoPointMMSELower (6.5 / 2) := by
  convert point 26 34004 31 (by decide) (by decide +kernel) (by decide +kernel) using 1
  norm_num

/-- A single bound on the risk suffices for all four pairs, even for coincident levels. -/
theorem adequate_of_gap {d y r : ℝ} (hd : 1.003 ≤ d) (hd' : d ≤ 1.004) (hy : 0 ≤ y)
    (hr : 2 * twoPointMMSELower (y / 2) ≤ r) : Adequate d y r := by
  rcases le_total y 1 with h | h0
  · exact at_small hd h ((small hy h).trans hr)
  rcases le_total y 4.75 with h | h1
  · have hh := on_band (by norm_num) h0 h e0 e1
      (by norm_num : 260 / (1000 : ℝ) ≤ 390 / 1000) le_rfl
    exact at_middle (by linarith only [hh, hr])
  rcases le_total y 5 with h | h2
  · have hh := on_band (by norm_num) h1 h e1 e2
      (by norm_num : 203 / (1000 : ℝ) ≤ 260 / 1000) le_rfl
    exact at_large hd' (by norm_num) h1 (hh.trans hr) (by norm_num) (by norm_num) (by norm_num)
  rcases le_total y 5.25 with h | h3
  · have hh := on_band (by norm_num) h2 h e2 e3
      (by norm_num : 156 / (1000 : ℝ) ≤ 203 / 1000) le_rfl
    exact at_large hd' (by norm_num) h2 (hh.trans hr) (by norm_num) (by norm_num) (by norm_num)
  rcases le_total y 5.5 with h | h4
  · have hh := on_band (by norm_num) h3 h e3 e4
      (by norm_num : 117 / (1000 : ℝ) ≤ 156 / 1000) le_rfl
    exact at_large hd' (by norm_num) h3 (hh.trans hr) (by norm_num) (by norm_num) (by norm_num)
  rcases le_total y 5.75 with h | h5
  · have hh := on_band (by norm_num) h4 h e4 e5
      (by norm_num : 87 / (1000 : ℝ) ≤ 117 / 1000) le_rfl
    exact at_large hd' (by norm_num) h4 (hh.trans hr) (by norm_num) (by norm_num) (by norm_num)
  rcases le_total y 6 with h | h6
  · have hh := on_band (by norm_num) h5 h e5 e6
      (by norm_num : 63 / (1000 : ℝ) ≤ 87 / 1000) le_rfl
    exact at_large hd' (by norm_num) h5 (hh.trans hr) (by norm_num) (by norm_num) (by norm_num)
  rcases le_total y 6.25 with h | h7
  · have hh := on_band (by norm_num) h6 h e6 e7
      (by norm_num : 45 / (1000 : ℝ) ≤ 63 / 1000) le_rfl
    exact at_large hd' (by norm_num) h6 (hh.trans hr) (by norm_num) (by norm_num) (by norm_num)
  rcases le_total y 6.5 with h | h8
  · have hh := on_band (by norm_num) h7 h e7 e8
      (by norm_num : 31 / (1000 : ℝ) ≤ 45 / 1000) le_rfl
    exact at_large hd' (by norm_num) h7 (hh.trans hr) (by norm_num) (by norm_num) (by norm_num)
  have hp : (0 : ℝ) ≤ r :=
    (mul_nonneg (by norm_num) (twoPointMMSELower_nonneg _)).trans hr
  exact at_large hd' (by norm_num) h8 hp le_rfl (by norm_num) (by norm_num)

/-- A monotone encoder in either orientation has a nonnegative gap. The
decoder need only be measurable and of at most linear growth. -/
theorem adequate_of_signals {d : ℝ} (hd : 1.003 ≤ d) (hd' : d ≤ 1.004)
    {g : ℝ → ℝ} (hg : Measurable g) {A B : ℝ} (hA : 0 ≤ A)
    (hl : ∀ y, |g y| ≤ A * |y| + B) {u v : ℝ} (hu : u ≤ v) :
    Adequate d (v - u) (gaussianCondRisk g u + gaussianCondRisk g v) := by
  have hf (w : ℝ) : gaussianECondRisk g w ≠ ⊤ := by
    rw [gaussianECondRisk_eq_ofReal_of_linear_bound hg hA hl]
    exact ENNReal.ofReal_ne_top
  have hr := (twoPointMMSELower_le_gaussianMMSE_symTwoPointMeasure _).trans
    (gaussianMMSE_symTwoPointMeasure_le_avg_gaussianCondRisk hg (hf u) (hf v))
  exact adequate_of_gap hd hd' (sub_nonneg.mpr hu) (by linarith only [hr])

end

end Frontier.Benchmark.Tail
