/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import control_lean.Witsenhausen.Variational

/-!
# Finite source rules for the scalar problem

A nonnegative finite interpolation rule may leave source mass unused. Its centered
first moment must vanish at every source point, and the second moment controls
the error. The comparison uses a pointwise minimizing optimal pair supplied by
the base library, so the resulting lower bound concerns the original infimum.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Witsenhausen Finset
open scoped ENNReal NNReal

namespace Frontier.Benchmark

variable {ι : Type*}

/-- Quadratic interpolation at one source point. The competing action at every
sample point is the same action, namely the one chosen at the source point. -/
theorem weighted_pointwise_le {k : ℝ} {f g : ℝ → ℝ}
    (hmin : ∀ a u, stage1PointwiseCost k g a (f a) ≤ stage1PointwiseCost k g a u)
    (s : Finset ι) (z p : ι → ℝ) (x : ℝ) (hp : ∀ i ∈ s, 0 ≤ p i)
    (h₀ : ∑ i ∈ s, p i ≤ 1) (h₁ : ∑ i ∈ s, p i * (z i - x) = 0) :
    ∑ i ∈ s, p i * stage1PointwiseCost k g (z i) (f (z i)) ≤
      stage1PointwiseCost k g x (f x) + k ^ 2 * ∑ i ∈ s, p i * (z i - x) ^ 2 := by
  calc
    _ ≤ ∑ i ∈ s, p i * stage1PointwiseCost k g (z i) (f x) :=
      sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hmin _ _) (hp i hi)
    _ = (∑ i ∈ s, p i) * stage1PointwiseCost k g x (f x) -
          2 * k ^ 2 * (f x - x) * (∑ i ∈ s, p i * (z i - x)) +
          k ^ 2 * ∑ i ∈ s, p i * (z i - x) ^ 2 := by
      rw [sum_mul, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      unfold stage1PointwiseCost
      ring
    _ ≤ _ := by
      rw [h₁, mul_zero, sub_zero]
      exact add_le_add_left (mul_le_of_le_one_left
        (stage1PointwiseCost_nonneg k g x (f x)) h₀) _

/-- A finite collection of interpolation weights with no first-order bias.
The weights may vanish outside a bounded interval. A bound on their integrated
second moment suffices. -/
structure SourceRule (σ : ℝ) (s : Finset ι) (z w : ι → ℝ) (err : ℝ) where
  /-- Interpolation weights at each source point. -/
  hat : ι → ℝ → ℝ
  /-- Interpolation weights are nonnegative on the retained indices. -/
  nonneg : ∀ i ∈ s, ∀ x, 0 ≤ hat i x
  /-- Total allocated mass at a source point is at most one. -/
  budget : ∀ x, ∑ i ∈ s, hat i x ≤ 1
  /-- The allocated first moment is centered at the actual source point. -/
  center : ∀ x, ∑ i ∈ s, hat i x * (z i - x) = 0
  /-- Each hat is integrable under the original Gaussian source. -/
  integrable : ∀ i ∈ s, Integrable (hat i) (stateMeasure σ)
  /-- Each reported source weight is a lower enclosure. -/
  mass : ∀ i ∈ s, w i ≤ ∫ x, hat i x ∂stateMeasure σ
  /-- The moment used to measure the interpolation error is integrable. -/
  moment : Integrable (fun x ↦ ∑ i ∈ s, hat i x * (z i - x) ^ 2) (stateMeasure σ)
  /-- Upper enclosure for the second moment. -/
  error : (∫ x, ∑ i ∈ s, hat i x * (z i - x) ^ 2 ∂stateMeasure σ) ≤ err

variable {k σ : ℝ} {s : Finset ι} {z w : ι → ℝ} {err : ℝ}

private theorem rule_integral (rule : SourceRule σ s z w err) {f g : ℝ → ℝ}
    (hmin : ∀ a u, stage1PointwiseCost k g a (f a) ≤ stage1PointwiseCost k g a u)
    (hi : Integrable (fun x ↦ stage1PointwiseCost k g x (f x)) (stateMeasure σ)) :
    ∑ i ∈ s, w i * stage1PointwiseCost k g (z i) (f (z i)) ≤
      (∫ x, stage1PointwiseCost k g x (f x) ∂stateMeasure σ) + k ^ 2 * err := by
  let L := fun x ↦ stage1PointwiseCost k g x (f x)
  let W := fun x ↦ ∑ i ∈ s, rule.hat i x * (z i - x) ^ 2
  have hint (i : ι) (h : i ∈ s) :
      Integrable (fun x ↦ rule.hat i x * L (z i)) (stateMeasure σ) :=
    (rule.integrable i h).mul_const _
  calc
    _ ≤ ∑ i ∈ s, (∫ x, rule.hat i x ∂stateMeasure σ) * L (z i) :=
      sum_le_sum fun i h ↦ mul_le_mul_of_nonneg_right (rule.mass i h)
        (stage1PointwiseCost_nonneg _ _ _ _)
    _ = ∫ x, ∑ i ∈ s, rule.hat i x * L (z i) ∂stateMeasure σ := by
      rw [integral_finsetSum s hint]
      simp_rw [integral_mul_const]
    _ ≤ ∫ x, L x + k ^ 2 * W x ∂stateMeasure σ := by
      refine integral_mono (integrable_finsetSum _ hint) (hi.add (rule.moment.const_mul _)) ?_
      intro x
      exact weighted_pointwise_le hmin s z (fun i ↦ rule.hat i x) x
        (fun i h ↦ rule.nonneg i h x) (rule.budget x) (rule.center x)
    _ ≤ _ := by
      rw [integral_add hi (rule.moment.const_mul _), integral_const_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_left rule.error (sq_nonneg _)) _

/-- Finite ordered signal bounds imply a lower bound for the original infimum over
both Borel policies. Only the finite comparison uses an ordered family. The decoder
can be any Gaussian Bayes estimator with a probability prior, so all its conditional
risks are finite. The same decoder is used at every node. -/
theorem SourceRule.le_optimalCost (rule : SourceRule σ s z w err) (hk : k ≠ 0) (hσ : σ ≠ 0)
    {B : ℝ} (hbound : ∀ (Q : Measure ℝ) [IsProbabilityMeasure Q] (u : ι → ℝ),
      (∀ i ∈ s, ∀ j ∈ s, z i ≤ z j → u i ≤ u j) →
        B ≤ ∑ i ∈ s, w i * stage1PointwiseCost k (gaussianBayesEstimator Q) (z i) (u i)) :
    B - k ^ 2 * err ≤ optimalCost k σ := by
  obtain ⟨f, hf, _, _, _, hp⟩ := exists_strictMono_optimal_policy_full hk hσ
  let Q := (stateMeasure σ).map f
  let g := gaussianBayesEstimator Q
  obtain ⟨hQ, _, hg, _, _, hmin, _, _, _, _, _, hval⟩ := hp
  let : IsProbabilityMeasure Q := hQ
  obtain ⟨a, b, ha, _, hlin⟩ := exists_linear_bound_gaussianBayesEstimator Q
  have hf' := hf.monotone.measurable
  have hg' := hg.monotone.measurable
  have hψ : Continuous (gaussianCondRisk g) :=
    ((analyticOnNhd_gaussianCondRisk_of_linear_bound hg' ha hlin).contDiff (n := ⊤)).continuous
  have hm : Measurable (fun x ↦ stage1PointwiseCost k g x (f x)) :=
    (measurable_const.mul ((hf'.sub measurable_id).pow_const 2)).add (hψ.measurable.comp hf')
  have hi : Integrable (fun x ↦ stage1PointwiseCost k g x (f x)) (stateMeasure σ) := by
    have hi₂ : Integrable (fun x : ℝ ↦ x ^ 2) (stateMeasure σ) :=
      (memLp_id_stateMeasure σ 2).integrable_sq
    refine ((hi₂.const_mul (k ^ 2)).add (integrable_const (gaussianCondRisk g 0))).mono'
      hm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (stage1PointwiseCost_nonneg _ _ _ _)]
    simpa [stage1PointwiseCost] using hmin x 0
  apply sub_le_iff_le_add.mpr
  rw [← hval, witsenhausenCost_eq_integral_stage1PointwiseCost k σ hf' hg' ha
    (ae_of_all _ hlin)]
  exact (hbound Q (fun i ↦ f (z i)) (fun _ _ _ _ h ↦ hf.monotone h)).trans
    (rule_integral rule hmin hi)

end Frontier.Benchmark
