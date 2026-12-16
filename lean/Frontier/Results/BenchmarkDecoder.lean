/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.BenchmarkVariance
public import control_lean.Probability.GaussianMMSE

/-!
# Exact finite Gaussian decoder and interval lower estimates

The prior is a finite list of positive weights and need not be normalized.
At each observation, the squared-error optimum is its posterior mean. This
file integrates the interval comparison over the whole observation line.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace Frontier.Benchmark

noncomputable section

/-- Unnormalized mass of index i at observation y. -/
def observation (w s : ℕ → ℝ) (y : ℝ) (i : ℕ) : ℝ :=
  w i * gaussianPDFReal 0 1 (y - s i)

/-- Decoder at a finite list of signals with positive prior weights. -/
def posterior (n : ℕ) (w s : ℕ → ℝ) (y : ℝ) : ℝ :=
  (∑ i ∈ range n, observation w s y i * s i) / ∑ i ∈ range n, observation w s y i

/-- Total unnormalized conditional square loss as a density in the observation. -/
def lossDensity (n : ℕ) (w s : ℕ → ℝ) (g : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∑ i ∈ range n, observation w s y i * (s i - g y) ^ 2

variable {n : ℕ} {w s : ℕ → ℝ} {g : ℝ → ℝ} {A B : ℝ}

private theorem obs_pos (hw : ∀ i < n, 0 < w i) (s : ℕ → ℝ) (y : ℝ) :
    ∀ i < n, 0 < observation w s y i :=
  fun i hi ↦ mul_pos (hw i hi) (gaussianPDFReal_pos _ _ _ one_ne_zero)

private theorem loss_term_integrable (hg : Measurable g) (hA : 0 ≤ A)
    (hb : ∀ y, |g y| ≤ A * |y| + B) (w s : ℕ → ℝ) (i : ℕ) :
    Integrable (fun y ↦ observation w s y i * (s i - g y) ^ 2) volume := by
  have h := integrable_sq_sub_comp_add_of_linear_bound hg hA hb (s i)
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, integrable_withDensity_iff
    (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at h
  convert (h.comp_sub_right (s i)).const_mul (w i) using 1
  ext y
  simp only [observation, toReal_gaussianPDF, add_sub_cancel]
  ring

/-- The weighted sum of real conditional risks has a genuinely integrable density.
The linear growth hypothesis suffices for arbitrary locations of the signals. -/
theorem lossDensity_integral (hg : Measurable g) (hA : 0 ≤ A)
    (hb : ∀ y, |g y| ≤ A * |y| + B) (n : ℕ) (w s : ℕ → ℝ) :
    Integrable (lossDensity n w s g) volume ∧
    (∫ y, lossDensity n w s g y) = ∑ i ∈ range n, w i * gaussianCondRisk g (s i) := by
  have hi (i : ℕ) (_ : i ∈ range n) := loss_term_integrable hg hA hb w s i
  constructor
  · exact integrable_finsetSum _ hi
  · unfold lossDensity
    rw [integral_finsetSum _ hi]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [gaussianCondRisk_eq_integral_shift, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    unfold observation
    ring

/-- Any integrable family of pointwise lower estimates for the selected intervals
gives a lower estimate for the weighted Gaussian decoder risk. The same decoder
appears in all conditional risks. -/
theorem integral_charges_le (hw : ∀ i < n, 0 < w i) (hs : MonotoneOn s (Set.Iio n))
    (hg : Measurable g) (hA : 0 ≤ A) (hb : ∀ y, |g y| ≤ A * |y| + B)
    (c : ℕ → ℕ → ℝ → ℝ) (hi : ∀ j < n, ∀ i < j, Integrable (c i j) volume)
    (hc : ∀ y, ∀ j < n, ∀ i < j, c i j y = 0 ∨ c i j y ≤ increment (observation w s y) s i j) :
    ∑ j ∈ range n, ∑ i ∈ range j, ∫ y, c i j y ≤
      ∑ i ∈ range n, w i * gaussianCondRisk g (s i) := by
  obtain ⟨hl, he⟩ := lossDensity_integral hg hA hb n w s
  have ht (j : ℕ) (hj : j ∈ range n) (i : ℕ) (hij : i ∈ range j) :=
    hi j (mem_range.mp hj) i (mem_range.mp hij)
  have hu (j : ℕ) (hj : j ∈ range n) := integrable_finsetSum _ (ht j hj)
  rw [← he]
  calc
    _ = ∑ j ∈ range n, ∫ y, ∑ i ∈ range j, c i j y :=
      sum_congr rfl fun j hj ↦ (integral_finsetSum _ (ht j hj)).symm
    _ = ∫ y, ∑ j ∈ range n, ∑ i ∈ range j, c i j y := (integral_finsetSum _ hu).symm
    _ ≤ _ := by
      refine integral_mono (integrable_finsetSum _ hu) hl fun y ↦ ?_
      exact sum_le_loss (obs_pos hw s y) hs (g y) (fun i j ↦ c i j y) (hc y)

private theorem obs_total_pos (hw : ∀ i < n, 0 < w i) (hn : 0 < n) (s : ℕ → ℝ) (y : ℝ) :
    0 < ∑ i ∈ range n, observation w s y i :=
  sum_pos (fun i hi ↦ obs_pos hw s y i (mem_range.mp hi)) ⟨0, mem_range.mpr hn⟩

/-- The posterior mean is measurable and bounded by a constant depending only on
the given list of signal levels. -/
theorem posterior_spec (hw : ∀ i < n, 0 < w i) (hn : 0 < n) (s : ℕ → ℝ) :
    Measurable (posterior n w s) ∧
    ∀ y, |posterior n w s y| ≤ ∑ j ∈ range n, |s j| := by
  constructor
  · unfold posterior observation
    fun_prop
  · intro y
    have hm := obs_total_pos hw hn s y
    rw [posterior, abs_div, abs_of_pos hm, div_le_iff₀ hm, mul_comm, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi ↦ ?_)
    have hp := obs_pos hw s y i (mem_range.mp hi)
    rw [abs_mul, abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun j ↦ |s j|)
      (fun j _ ↦ abs_nonneg _) hi) hp.le

/-- At the posterior mean, all interval charges together recover the exact
finite Gaussian risk. Equality does not require the signals to be ordered. -/
theorem posterior_loss_eq_sum (hw : ∀ i < n, 0 < w i) (hn : 0 < n) (s : ℕ → ℝ) (y : ℝ) :
    lossDensity n w s (posterior n w s) y =
      ∑ j ∈ range n, ∑ i ∈ range j, increment (observation w s y) s i j := by
  rw [sum_increment (obs_pos hw s y), scatter, Nat.Ico_zero_eq_range]
  let a := observation w s y
  let z := posterior n w s y
  have hm : 0 < ∑ i ∈ range n, a i := obs_total_pos hw hn s y
  have hid : lossDensity n w s (posterior n w s) y =
      (∑ i ∈ range n, a i * s i ^ 2) - 2 * (∑ i ∈ range n, a i * s i) * z +
        (∑ i ∈ range n, a i) * z ^ 2 := by
    simp only [lossDensity, sum_mul, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    dsimp [a, z]
    ring
  rw [hid]
  change _ = (∑ i ∈ range n, a i * s i ^ 2) -
    (∑ i ∈ range n, a i * s i) ^ 2 / ∑ i ∈ range n, a i
  have hz : z = (∑ i ∈ range n, a i * s i) / ∑ i ∈ range n, a i := rfl
  rw [hz]
  field_simp
  ring

/-- Full Gaussian decoder risk equals an integral of interval increments.
In particular that integral is well-defined, even for coincident levels. -/
theorem posterior_integral (hw : ∀ i < n, 0 < w i) (hn : 0 < n) (s : ℕ → ℝ) :
    let L := fun y ↦ ∑ j ∈ range n, ∑ i ∈ range j, increment (observation w s y) s i j
    Integrable L volume ∧
      (∫ y, L y) = ∑ i ∈ range n, w i * gaussianCondRisk (posterior n w s) (s i) := by
  obtain ⟨hg, hb⟩ := posterior_spec hw hn s
  have hlin (y : ℝ) : |posterior n w s y| ≤ 0 * |y| + ∑ j ∈ range n, |s j| := by
    simpa using hb y
  have he := lossDensity_integral hg le_rfl hlin n w s
  rwa [show lossDensity n w s (posterior n w s) = _ from funext (posterior_loss_eq_sum hw hn s)]
    at he

/-- Replacing one decoder by the finite posterior mean on an ordered chain
can only decrease its cost. The prior weights need not sum to one. -/
theorem posterior_minimal (hw : ∀ i < n, 0 < w i) (hn : 0 < n)
    (hs : MonotoneOn s (Set.Iio n))
    (hg : Measurable g) (hA : 0 ≤ A) (hb : ∀ y, |g y| ≤ A * |y| + B) :
    ∑ i ∈ range n, w i * gaussianCondRisk (posterior n w s) (s i) ≤
      ∑ i ∈ range n, w i * gaussianCondRisk g (s i) := by
  obtain ⟨hl, he⟩ := lossDensity_integral hg hA hb n w s
  obtain ⟨hi, hf⟩ := posterior_integral hw hn s
  rw [← he, ← hf]
  refine integral_mono hi hl fun y ↦ ?_
  exact sum_le_loss (obs_pos hw s y) hs (g y) (increment (observation w s y) s)
    fun _ _ _ _ ↦ Or.inr le_rfl

end

end Frontier.Benchmark
