/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.BenchmarkScoreStep
public import Frontier.Results.BenchmarkScoreScale

/-!
# Weighted comparison for real signals

Pass to successively finer meshes before comparing the two coefficients
of the decoder cost. This keeps both the attenuation of the density and
the cross term in the observation loss.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Witsenhausen Finset Real Filter Topology

namespace Frontier.Benchmark.Dyadic

noncomputable section

/-- A rational upper bound on the residual dilation for the canonical scale. -/
theorem damping_precise (h : ℝ) (hh : h ^ 2 / 12 ≤ 1 / 100) :
    (2 - h ^ 2 / 12) / (2 - 2 * (h ^ 2 / 12)) * damping h (h ^ 2 / 12) ≤
      1 + (h ^ 2 / 12) ^ 2 := by
  let t := h ^ 2 / 12
  let x := (1 - t) * t / 4
  have ht : 0 ≤ t := by unfold t; positivity
  change t ≤ 1 / 100 at hh
  have hx : 0 ≤ x := div_nonneg (mul_nonneg (by linarith) ht) (by norm_num)
  have he : (1 + x) ^ 2 ≤ exp (x + x) := by
    rw [exp_add, ← sq]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [add_one_le_exp x]) _
  have hp : 0 ≤ 1 - 3 * t - 12 * t ^ 2 := by nlinarith
  have hp' : 0 ≤ 1 - 3 * t - 12 * t ^ 2 + 4 * t ^ 3 + t ^ 4 * (3 - t) :=
    add_nonneg (add_nonneg hp (by positivity)) (mul_nonneg (by positivity) (by linarith))
  have hd : damping h (h ^ 2 / 12) = (exp (x + x))⁻¹ := by
    rw [damping, ← exp_neg]
    unfold x t
    ring_nf
  rw [hd, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity))
  change (2 - t) / (2 - 2 * t) ≤ (1 + t ^ 2) * (1 + x) ^ 2
  rw [div_le_iff₀ (by linarith : 0 < 2 - 2 * t)]
  unfold x
  linarith only [mul_nonneg (sq_nonneg t) hp']

private lemma tendsto_spread (h : ℝ) : Tendsto (spread h) atTop (𝓝 (h ^ 2 / 12)) := by
  have hp : Tendsto (step h) atTop (𝓝 0) := by
    change Tendsto (fun j : ℕ ↦ h * (1 / 2 : ℝ) ^ j) atTop (𝓝 0)
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul h
  unfold spread
  simpa only [zero_pow (by decide : 2 ≠ 0), sub_zero] using
    ((hp.pow 2).const_sub (h ^ 2)).div_const (12 : ℝ)

private def major (g : ℝ → ℝ) (h b c q x u t : ℝ) : ℝ :=
  c * (u - b * x) ^ 2 + b ^ 3 * damping h t * gaussianCondRisk g (u / b) +
    (1 + c) ^ 2 * t - 2 * credit h q * t * score (scale g b) u

private lemma major_continuous {g : ℝ → ℝ} (hg : Admissible g) {b : ℝ} (hb : 0 < b)
    (h c q x : ℝ) : Continuous (fun p : ℝ × ℝ ↦ major g h b c q x p.1 p.2) := by
  have hr := continuous_risk hg
  have hs := continuous_score (scale_ok hg hb)
  unfold major damping
  fun_prop

private lemma major_comparison {n : ℕ} {x w s : ℕ → ℝ} {h r b c B q : ℝ}
    (hw : ∀ i < n, 0 ≤ w i) (hh : 0 < h) (hh' : h ≤ 1)
    (hb : 0 < b) (hb' : 1 ≤ b ^ 2 * (1 - h ^ 2 / 12))
    (hc : 0 ≤ c) (hq : 0 ≤ q) (hl : q ≤ 1 - c) (H : Starting n x w h r b c B)
    (hs : MonotoneOn s (Set.Iio n)) {g : ℝ → ℝ} (hg : Admissible g) :
    B ≤ ∑ i ∈ range n, w i * major g h b c q (x i) (b * s i) (h ^ 2 / 12) := by
  let v (j i : ℕ) := idx h r (b * s i) j
  let u (j i : ℕ) := knot h r j (v j i)
  have hv (j : ℕ) : MonotoneOn (v j) (Set.Iio n) := by
    intro i hi k hk hik
    apply Int.floor_mono
    exact div_le_div_of_nonneg_right
      (sub_le_sub (mul_le_mul_of_nonneg_left (hs hi hk hik) hb.le) le_rfl)
      (by unfold step; positivity)
  have ht : Tendsto (fun j ↦ ∑ i ∈ range n, w i * major g h b c q (x i) (u j i) (spread h j))
      atTop (𝓝 (∑ i ∈ range n, w i * major g h b c q (x i) (b * s i) (h ^ 2 / 12))) := by
    refine tendsto_finsetSum _ fun i _ ↦ Tendsto.const_mul (w i) ?_
    have hp : Tendsto (fun j ↦ (u j i, spread h j)) atTop (𝓝 (b * s i, h ^ 2 / 12)) :=
      (tendsto_knot hh r (b * s i)).prodMk_nhds (tendsto_spread h)
    have hL := ((major_continuous hg hb h c q (x i)).tendsto (b * s i, h ^ 2 / 12)).comp hp
    exact hL
  apply ge_of_tendsto ht
  filter_upwards with j
  refine (propagate_credit hw hh hh' hc hq hl H j (v j) (hv j) _ (scale_ok hg hb)).trans ?_
  refine sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (hw i (mem_range.mp hi))
  exact sub_le_sub (add_le_add (add_le_add le_rfl (risk_scaled_precise hg hb hb' j _))
    le_rfl) le_rfl

/-- The combined cost allowance for each unit of prior weight. -/
def allowance (h b c a m L : ℝ) : ℝ :=
  (1 + c) ^ 2 * (h ^ 2 / 12) + b ^ 2 * m * offset a (b ^ 2 - 1) L

/-- Weight on the decoder risk when the original control term is normalized
by the cube of the signal dilation. -/
def weight (b a m L : ℝ) : ℝ := m / b * eta a (b ^ 2 - 1) L

private lemma major_estimate {g : ℝ → ℝ} (hg : Admissible g) {h b c q a m L : ℝ}
    (hb : 1 ≤ b) (ha : 0 ≤ a) (ha' : a ≤ 1) (hm : 0 ≤ m)
    (hd : b * damping h (h ^ 2 / 12) ≤ m)
    (hal : a * m = credit h q * (h ^ 2 / 12) * b) (hL : 0 < L) (x s : ℝ) :
    major (mix g a) h b c q x (b * s) (h ^ 2 / 12) ≤
      b ^ 3 * (c / b * (s - x) ^ 2 + weight b a m L * gaussianCondRisk g s) +
        allowance h b c a m L := by
  have hb' : 0 < b := by linarith
  have hD := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (sq_nonneg b))
    (gaussianCondRisk_nonneg (mix g a) s)
  have he := mul_le_mul_of_nonneg_left (cancelled hg ha ha' hb hL s) hm
  have ha'' := congrArg (fun z ↦ 2 * z * score (scale (mix g a) b) (b * s)) hal
  rw [major, mul_div_cancel_left₀ _ hb'.ne', weight, allowance]
  field_simp
  apply le_of_mul_le_mul_left _ hb'
  linarith only [he, ha'', mul_le_mul_of_nonneg_left hD hb'.le]

/-- A comparison on arbitrary real paths with distinct weights on the two
costs. Taking the mixing fraction and score credit zero recovers the
uncompensated risk estimate, for any control coefficient in the unit interval. -/
theorem weighted_rounding {n : ℕ} {x w s : ℕ → ℝ} {h r b c B q a m L : ℝ}
    (hw : ∀ i < n, 0 ≤ w i) (hh : 0 < h) (hh' : h ≤ 1)
    (hb : 1 ≤ b) (hb' : 1 ≤ b ^ 2 * (1 - h ^ 2 / 12))
    (hc : 0 ≤ c) (hq : 0 ≤ q) (hl : q ≤ 1 - c)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hm : 0 ≤ m)
    (hd : b * damping h (h ^ 2 / 12) ≤ m)
    (hal : a * m = credit h q * (h ^ 2 / 12) * b) (hL : 0 < L)
    (H : Starting n x w h r b c B) (hs : MonotoneOn s (Set.Iio n))
    {g : ℝ → ℝ} (hg : Admissible g) :
    (B - (∑ i ∈ range n, w i) * allowance h b c a m L) / b ^ 3 ≤
      ∑ i ∈ range n, w i * (c / b * (s i - x i) ^ 2 + weight b a m L *
        gaussianCondRisk g (s i)) := by
  have hp : 0 < b := by linarith
  rw [div_le_iff₀' (by positivity : 0 < b ^ 3), sub_le_iff_le_add, mul_sum, sum_mul,
    ← sum_add_distrib]
  refine (major_comparison hw hh hh' hp hb' hc hq hl H hs (mix_ok hg ha ha')).trans ?_
  refine sum_le_sum fun i hi ↦ ?_
  convert mul_le_mul_of_nonneg_left (major_estimate (c := c) hg hb ha ha' hm hd hal hL
    (x i) (s i)) (hw i (mem_range.mp hi)) using 1
  ring

end

end Frontier.Benchmark.Dyadic
