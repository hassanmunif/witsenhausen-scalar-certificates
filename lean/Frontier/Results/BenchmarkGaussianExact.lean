/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.BenchmarkGaussianMiddle
public import Frontier.Results.BenchmarkGaussianSlope
public import Frontier.Results.BenchmarkTruncation

/-!
# Sharp Gaussian rate for errors caused by omitting long intervals

At diameter T = pd, the uniform error is bounded by a constant times
T exp(−T²/100) for prior variance 25. On fixed bounded signal alphabets
the factor T drops out. The estimates hold for each ordered signal vector
and require no control cost hypothesis.
-/

@[expose] public section

open Finset Real MeasureTheory ProbabilityTheory

namespace Frontier.Benchmark.Truncation

noncomputable section

variable {w s : ℕ → ℝ} {n i j p : ℕ} {D U T d L : ℝ}

/-- The majorizing family includes zero outside the set of discarded
long intervals. Each retained coefficient is an upper bound on the mass
ratio times the length of the signal interval. -/
private theorem majorants (hw : ∀ i < n, 0 < w i) (hs : MonotoneOn s (Set.Iio n))
    (hp : 2 ≤ p) (hL : 0 ≤ L)
    (hsize : ∀ i j, i + p ≤ j → j < n → s j - s i ≤ 2 * U → s j - s i ≤ L)
    {b : ℕ → ℕ → ℝ} (hb : ∀ i j, 0 ≤ b i j)
    (hc : ∀ i j, i + p ≤ j → j < n →
      w i * w j / (∑ k ∈ Ico (i + 1) j, w k) ≤ b i j) (i j : ℕ) :
    ∃ f : ℝ → ℝ, Integrable f volume ∧ (∫ y, f y) ≤ b i j * (16 * L) ∧
      (∀ y, 0 ≤ f y) ∧ ∀ y, i + p ≤ j → j < n → s j - s i ≤ 2 * U →
        increment (observation w s y) s i j ≤ f y := by
  by_cases h : i + p ≤ j ∧ j < n ∧ s j - s i ≤ 2 * U
  · obtain ⟨hl, hj, hu⟩ := h
    obtain ⟨f, hint, hsum, hf, he⟩ := increment_majorant hw hs
      (show i + 1 < j by omega) hj
    have hc' : 0 ≤ b i j * (8 * L) := mul_nonneg (hb i j) (by positivity)
    refine ⟨fun y ↦ b i j * (8 * L) * f y, hint.const_mul _, ?_,
      fun y ↦ mul_nonneg hc' (hf y), fun y _ _ _ ↦ (he y).trans ?_⟩
    · rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left hsum hc').trans_eq (by ring)
    · have h₀ : 0 ≤ s j - s i :=
        sub_nonneg.mpr (hs (show i < n by omega) hj (by omega))
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hc i j hl hj)
        (mul_le_mul_of_nonneg_left (hsize i j hl hj hu) (by norm_num)) (by positivity)
        (hb i j)) (hf y)
  · refine ⟨fun _ ↦ 0, integrable_zero _ _ _, ?_, fun _ ↦ le_rfl,
      fun _ h₁ h₂ h₃ ↦ (h ⟨h₁, h₂, h₃⟩).elim⟩
    rw [integral_zero]
    exact mul_nonneg (hb i j) (by positivity)

private theorem major_bound (hw : ∀ i < n, 0 < w i) (hs : MonotoneOn s (Set.Iio n))
    (hD : U ≤ D) {f : ℕ → ℕ → ℝ → ℝ} (hf : ∀ i j y, 0 ≤ f i j y)
    (he : ∀ i j y, i + p ≤ j → j < n → s j - s i ≤ 2 * U →
      increment (observation w s y) s i j ≤ f i j y) (y : ℝ) :
    retained n n U y (observation w s y) s - retained n p D y (observation w s y) s ≤
      ∑ j ∈ range n, ∑ i ∈ range n, f i j y := by
  have ho : ∀ k < n, 0 < observation w s y k := fun k hk ↦
    mul_pos (hw k hk) (gaussianPDFReal_pos _ _ _ one_ne_zero)
  unfold retained
  rw [← sum_sub_distrib]
  refine sum_le_sum fun j hj ↦ ?_
  have hj' := mem_range.mp hj
  rw [← sum_sub_distrib]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono hj'.le)
    (fun i _ _ ↦ hf i j y))
  refine sum_le_sum fun i hi ↦ ?_
  have hij := mem_range.mp hi
  have hn := increment_nonneg ho hs hij hj'
  split_ifs with h h' h'
  · simpa only [sub_self] using hf i j y
  · have hl : i + p ≤ j := le_of_not_gt fun hlt ↦
      h' ⟨hlt, h.2.1.trans hD, h.2.2.trans hD⟩
    rw [sub_zero]
    exact he i j y hl hj' (by linarith only [(abs_le.mp h.2.1).2, (abs_le.mp h.2.2).1])
  · rw [zero_sub]
    exact (neg_nonpos.mpr hn).trans (hf i j y)
  · simpa only [sub_self] using hf i j y

/-- An upper estimate of the prior ratios on long intervals controls the total
loss, including the observation tails. -/
theorem long_intervals (hw : ∀ i < n, 0 < w i) (hs : MonotoneOn s (Set.Iio n))
    (hp : 2 ≤ p) (hU : 0 ≤ U) (hD : U ≤ D) (hL : 0 ≤ L)
    (hsize : ∀ i j, i + p ≤ j → j < n → s j - s i ≤ 2 * U → s j - s i ≤ L)
    {b : ℕ → ℕ → ℝ} (hb : ∀ i j, 0 ≤ b i j)
    (hc : ∀ i j, i + p ≤ j → j < n →
      w i * w j / (∑ k ∈ Ico (i + 1) j, w k) ≤ b i j) :
    fullRisk n w s - retainedRisk n p D w s ≤
      32 * exp (-(3 * U ^ 2 / 8)) * (∑ i ∈ range n, w i) +
        (∑ j ∈ range n, ∑ i ∈ range n, b i j) * (16 * L) := by
  choose f hint hsum hf he using majorants hw hs hp hL hsize hb hc
  have hi (j : ℕ) (_ : j ∈ range n) :
      Integrable (fun y ↦ ∑ i ∈ range n, f i j y) volume :=
    integrable_finsetSum _ fun i _ ↦ hint i j
  have h := integral_mono
    ((integrable_retained hw hs n U).sub (integrable_retained hw hs p D))
    (integrable_finsetSum (range n) hi) (major_bound hw hs hD hf he)
  simp only [Pi.sub_apply] at h
  rw [integral_sub (integrable_retained hw hs n U) (integrable_retained hw hs p D),
    integral_finsetSum _ hi] at h
  have hu : retainedRisk n n U w s - retainedRisk n p D w s ≤
      (∑ j ∈ range n, ∑ i ∈ range n, b i j) * (16 * L) := by
    refine h.trans ?_
    rw [sum_mul]
    refine sum_le_sum fun j _ ↦ ?_
    rw [integral_finsetSum _ (fun i _ ↦ hint i j), sum_mul]
    exact sum_le_sum fun i _ ↦ hsum i j
  linarith only [range_bound hw hs hU, hu]

namespace Exact

/-- The window radius and the physical length scale can be selected independently. -/
theorem loss (r : ℝ) (hd : 0 < d) (hd' : d ≤ 2) (ht : 6 ≤ T) (hp : T ≤ p * d)
    (hs : MonotoneOn s (Set.Iio n)) (hU : 0 ≤ U) (hD : U ≤ D) (hL : 0 ≤ L)
    (hsize : ∀ i j, i + p ≤ j → j < n → s j - s i ≤ 2 * U → s j - s i ≤ L) :
    d * (fullRisk n (prior r d) s - retainedRisk n p D (prior r d) s) ≤
      1024 * exp (-(3 * U ^ 2 / 8)) + 131072 * L * exp (-T ^ 2 / 100) := by
  have hp' : 2 ≤ p := by
    have hh : (6 : ℝ) ≤ p * 2 := (ht.trans hp).trans
      (mul_le_mul_of_nonneg_left hd' (Nat.cast_nonneg _))
    have : 6 ≤ p * 2 := by exact_mod_cast hh
    omega
  let a := envelope (r + T / 2) d
  let c := envelope (r - T / 2) d
  let k := 2 * d * exp (-T ^ 2 / 100)
  let b := fun i j ↦ k * a i * c j
  have hk : 0 ≤ k := by unfold k; positivity
  have hb (i j : ℕ) : 0 ≤ b i j :=
    mul_nonneg (mul_nonneg hk (envelope_pos _ _ _).le) (envelope_pos _ _ _).le
  have hc (i j : ℕ) (h : i + p ≤ j) (_ : j < n) :
      prior r d i * prior r d j / (∑ l ∈ Ico (i + 1) j, prior r d l) ≤ b i j := by
    have he : (i : ℝ) + p ≤ j := by exact_mod_cast h
    exact ratio r hd hd' (by omega) ht (hp.trans (mul_le_mul_of_nonneg_right
      (by linarith only [he]) hd.le))
  have hh := long_intervals (fun i _ ↦ prior_pos r d i) hs hp' hU hD hL hsize hb hc
  refine (mul_le_mul_of_nonneg_left hh hd.le).trans ?_
  have he : (∑ j ∈ range n, ∑ i ∈ range n, b i j) =
      k * (∑ i ∈ range n, a i) * (∑ j ∈ range n, c j) := by
    simp only [b, ← sum_mul, ← mul_sum]
  rw [he, mul_add]
  refine add_le_add ?_ ?_
  · linarith only [mul_le_mul_of_nonneg_left (prior_le r hd hd' n)
      (exp_pos (-(3 * U ^ 2 / 8))).le]
  · have hw : (d * ∑ i ∈ range n, a i) * (d * ∑ j ∈ range n, c j) ≤ 64 * 64 :=
      mul_le_mul (envelope_le _ hd hd' n) (envelope_le _ hd hd' n)
        (mul_nonneg hd.le (sum_nonneg (fun _ _ ↦ (envelope_pos _ _ _).le))) (by norm_num)
    have hv := mul_le_mul_of_nonneg_right hw (mul_nonneg hL (exp_pos (-T ^ 2 / 100)).le)
    unfold k
    linarith only [hv]

/-- At observation radius at least the physical cutoff the Gaussian exponent
is independent of the horizon, the lattice origin and the control budget. -/
theorem loss_at_diameter (r : ℝ) (hd : 0 < d) (hd' : d ≤ 2)
    (ht : 6 ≤ (p : ℝ) * d) (hs : MonotoneOn s (Set.Iio n)) (hD : p * d ≤ D) :
    d * (fullRisk n (prior r d) s - retainedRisk n p D (prior r d) s) ≤
      (1024 + 262144 * (p * d)) * exp (-(p * d) ^ 2 / 100) := by
  have hu : 0 ≤ ↑p * d := by positivity
  refine (loss r hd hd' ht le_rfl hs hu hD (mul_nonneg zero_le_two hu)
    (fun _ _ _ _ h ↦ h)).trans ?_
  have he : exp (-(3 * (p * d) ^ 2 / 8)) ≤ exp (-(p * d) ^ 2 / 100) :=
    exp_le_exp.mpr (by linarith only [sq_nonneg ((p : ℝ) * d)])
  linarith only [he]

/-- For bounded alphabets the multiplier no longer depends on the cutoff. -/
theorem loss_bounded (r : ℝ) (hd : 0 < d) (hd' : d ≤ 2)
    (ht : 6 ≤ (p : ℝ) * d) (hs : MonotoneOn s (Set.Iio n)) (hD : p * d ≤ D)
    (hL : 0 ≤ L) (hl : ∀ i j, i < j → j < n → s j - s i ≤ L) :
    d * (fullRisk n (prior r d) s - retainedRisk n p D (prior r d) s) ≤
      (1024 + 131072 * L) * exp (-(p * d) ^ 2 / 100) := by
  have hp : 0 < p := by
    by_contra! h
    simp only [show p = 0 by omega, Nat.cast_zero, zero_mul] at ht
    norm_num at ht
  refine (loss r hd hd' ht le_rfl hs (by positivity) hD hL
    (fun i j hh hj _ ↦ hl i j (by omega) hj)).trans ?_
  have he : exp (-(3 * (p * d) ^ 2 / 8)) ≤ exp (-(p * d) ^ 2 / 100) :=
    exp_le_exp.mpr (by linarith only [sq_nonneg ((p : ℝ) * d)])
  linarith only [he]

end Exact

end

end Frontier.Benchmark.Truncation
