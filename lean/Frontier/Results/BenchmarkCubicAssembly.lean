/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.BenchmarkCubic
public import Frontier.Results.BenchmarkGridProjection
import Frontier.Results.BenchmarkRound

/-!
# Two weighted rows give a lower bound for all source shifts

For a fixed shift the four Bernstein coefficients are nonnegative. They
are common across source indices, so we can take separate lower bounds
before integrating over the shift. Both reflected bounds apply to every
ordered list and every monotone decoder of at most linear growth.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Witsenhausen Finset Real

namespace Frontier.Benchmark.Generic.Grid

noncomputable section

/-- Two inequalities on integer lattice rows with arbitrary common origin.
The comparison covers every ordered integer path. -/
def LatticeBounds (G : Grid) : Prop :=
  ∀ a < 2, ∀ z : ℝ, ∀ k : ℕ → ℤ, MonotoneOn k (Set.Iio G.n) →
    ∀ g : ℝ → ℝ, ∀ A B : ℝ, Monotone g → 0 ≤ A → (∀ y, |g y| ≤ A * |y| + B) →
      G.S * G.F / G.P * G.T a ≤ ∑ i ∈ range G.n, G.prior a i *
        (G.b / 25 * ((G.b * (G.x 0 + z) + (k i : ℝ) * G.h) - G.b * (G.x i + z)) ^ 2 +
          gaussianCondRisk g (G.b * (G.x 0 + z) + (k i : ℝ) * G.h))

variable {G : Grid} {a : ℕ} {s : ℕ → ℝ} {g : ℝ → ℝ} {A B : ℝ}

private theorem prior_total (G : Grid) (a : ℕ) :
    (Quadrature.total (G.priorLo a) G.n : ℝ) / G.P = ∑ i ∈ range G.n, G.prior a i := by
  rw [Quadrature.total_eq, Nat.cast_sum, sum_div]
  rfl

/-- Apply the dyadic rounding theorem to the exact rational prior.
The allowance multiplies the actual row mass, including all rounding down. -/
theorem Spec.real_row (H : G.Spec) (HL : G.LatticeBounds) (ha : a < 2) (z : ℝ)
    (hs : MonotoneOn s (Set.Iio G.n)) (hg : Monotone g)
    (hA : 0 ≤ A) (hl : ∀ y, |g y| ≤ A * |y| + B) :
    G.rowLower a ≤ ∑ i ∈ range G.n, G.prior a i *
      stage1PointwiseCost (1 / 5) g (G.x i + z) (s i) := by
  rw [rowLower, prior_total, div_le_iff₀' (pow_pos H.b_pos 3), sub_le_iff_le_add, t,
    ← mul_assoc (∑ i ∈ range G.n, G.prior a i)]
  refine dyadic_rounding (r := G.b * (G.x 0 + z)) (x := fun i ↦ G.x i + z)
    (w := G.prior a) (fun _ hi ↦ (H.prior_pos ha hi).le) H.h_pos H.b_pos H.b_sq
    ?_ s hs g hg ⟨A, B, hA, hl⟩
  intro u hu hk f hf hfl
  obtain ⟨C, D, hC, hD⟩ := hfl
  choose! k hki using hk
  have hm : MonotoneOn k (Set.Iio G.n) := by
    intro i hi j hj hij
    have he := hu hi hj hij
    rw [hki i hi, hki j hj] at he
    exact_mod_cast le_of_mul_le_mul_right (le_of_add_le_add_left he) H.h_pos
  refine (HL a ha z k hm f C D hf hC hD).trans_eq ?_
  exact sum_congr rfl fun i hi ↦ by rw [hki i (mem_range.mp hi)]

private def reflect (g : ℝ → ℝ) (y : ℝ) := -g (-y)

private theorem reflect_risk (g : ℝ → ℝ) (u : ℝ) :
    gaussianCondRisk (reflect g) (-u) = gaussianCondRisk g u := by
  rw [gaussianCondRisk, gaussianCondRisk, integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_neg_eq_self]
  apply integral_congr_ae
  filter_upwards with z
  simp only [smul_eq_mul, gaussianPDFReal_zero_one_eq, neg_sq, reflect, neg_add, neg_neg]
  ring

private theorem reflect_cost (g : ℝ → ℝ) (u y : ℝ) :
    stage1PointwiseCost (1 / 5) (reflect g) y (-u) =
      stage1PointwiseCost (1 / 5) g (-y) u := by
  unfold stage1PointwiseCost
  rw [reflect_risk]
  ring

/-- Lower bounds on the two real rows, uniform over the ordered signals,
the decoder and the source shift. -/
def RealBounds (G : Grid) (V : ℕ → ℝ) : Prop :=
  ∀ a < 2, ∀ z : ℝ, ∀ s : ℕ → ℝ, MonotoneOn s (Set.Iio G.n) →
    ∀ g : ℝ → ℝ, ∀ A B : ℝ, Monotone g → 0 ≤ A → (∀ y, |g y| ≤ A * |y| + B) →
      V a ≤ ∑ i ∈ range G.n, G.prior a i *
        stage1PointwiseCost (1 / 5) g (G.x i + z) (s i)

theorem Spec.real_bounds (H : G.Spec) (HL : G.LatticeBounds) : G.RealBounds G.rowLower :=
  fun _ ha z _ hs _ _ _ hg hA hl ↦ H.real_row HL ha z hs hg hA hl

variable {V : ℕ → ℝ}

/-- Reversing the row and negating both policies gives the complementary
coefficient. No symmetry of any optimizer is required. -/
theorem RealBounds.reverse (HL : G.RealBounds V) (ha : a < 2) (z : ℝ)
    (hs : MonotoneOn s (Set.Iio G.n)) (hg : Monotone g)
    (hA : 0 ≤ A) (hl : ∀ y, |g y| ≤ A * |y| + B) :
    V a ≤ ∑ i ∈ range G.n, G.prior a (G.n - 1 - i) *
      stage1PointwiseCost (1 / 5) g (G.x i + z) (s i) := by
  have hm : Monotone (reflect g) := fun _ _ he ↦ neg_le_neg (hg (neg_le_neg he))
  have hr (y : ℝ) : |reflect g y| ≤ A * |y| + B := by simpa [reflect] using hl (-y)
  have ht : MonotoneOn (fun i ↦ -s (G.n - 1 - i)) (Set.Iio G.n) := by
    intro i hi j hj hij
    change j < G.n at hj
    exact neg_le_neg (hs (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega))
      (Nat.sub_le_sub_left hij _))
  refine (HL a ha (-z) _ ht _ A B hm hA hr).trans_eq ?_
  rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [mem_range] at hi
  rw [reflect_cost, x_reflect hi, show G.n - 1 - (G.n - 1 - i) = i by omega, neg_add, neg_neg,
    neg_neg]

private theorem weighted_mix (G : Grid) (z : ℝ) (f : ℕ → ℝ) :
    blend (G.unitShift z) (∑ i ∈ range G.n, G.prior 0 i * f i)
      (∑ i ∈ range G.n, G.prior 1 i * f i)
      (∑ i ∈ range G.n, G.prior 1 (G.n - 1 - i) * f i)
      (∑ i ∈ range G.n, G.prior 0 (G.n - 1 - i) * f i) =
      ∑ i ∈ range G.n, G.mix z i * f i := by
  simp only [blend, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  unfold mix blend
  ring

/-- Simultaneous bound with the actual prior, at every source shift. -/
theorem Spec.profile_le (H : G.Spec) (C : G.Cubic) (HL : G.RealBounds V)
    {z : ℝ} (hz : z ∈ Set.Icc (-(G.d / 2)) (G.d / 2))
    (hs : MonotoneOn s (Set.Iio G.n)) (hg : Monotone g)
    (hA : 0 ≤ A) (hl : ∀ y, |g y| ≤ A * |y| + B) :
    G.profile V z ≤ ∑ i ∈ range G.n, gaussianPDFReal 0 25 (G.x i + z) *
      stage1PointwiseCost (1 / 5) g (G.x i + z) (s i) := by
  have hb := blend_mono (H.unitShift_mem hz)
    (HL 0 (by decide) z _ hs _ A B hg hA hl)
    (HL 1 (by decide) z _ hs _ A B hg hA hl)
    (HL.reverse (by decide : 1 < 2) z hs hg hA hl)
    (HL.reverse (by decide : 0 < 2) z hs hg hA hl)
  let f (i : ℕ) := stage1PointwiseCost (1 / 5) g (G.x i + z) (s i)
  rw [weighted_mix G z f] at hb
  refine (mul_le_mul_of_nonneg_left hb (H.attenuation_nonneg hz)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun i hi ↦ ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (H.density_le C hz (mem_range.mp hi))
    (stage1PointwiseCost_nonneg _ _ _ _)

/-- The two row comparisons imply a global lower bound, including the
continuous range of source shifts and both tails of the observation. -/
theorem Spec.of_rows (H : G.Spec) (C : G.Cubic) (HL : G.RealBounds V) :
    G.combine V ≤ optimalCost (1 / 5) 5 := by
  rw [← H.profile_integral]
  refine continuous_lower (half := G.half) H.d_pos (profile_continuous G V) ?_
  intro z hz s hs g A B hg hA hl
  exact H.profile_le C HL hz hs hg hA hl

theorem Spec.reverse_row (H : G.Spec) (HL : G.LatticeBounds) (ha : a < 2) (z : ℝ)
    (hs : MonotoneOn s (Set.Iio G.n)) (hg : Monotone g)
    (hA : 0 ≤ A) (hl : ∀ y, |g y| ≤ A * |y| + B) :
    G.rowLower a ≤ ∑ i ∈ range G.n, G.prior a (G.n - 1 - i) *
      stage1PointwiseCost (1 / 5) g (G.x i + z) (s i) :=
  (H.real_bounds HL).reverse ha z hs hg hA hl

theorem Spec.row_envelope (H : G.Spec) (C : G.Cubic) (HL : G.LatticeBounds)
    {z : ℝ} (hz : z ∈ Set.Icc (-(G.d / 2)) (G.d / 2))
    (hs : MonotoneOn s (Set.Iio G.n)) (hg : Monotone g)
    (hA : 0 ≤ A) (hl : ∀ y, |g y| ≤ A * |y| + B) :
    G.envelope z ≤ ∑ i ∈ range G.n, gaussianPDFReal 0 25 (G.x i + z) *
      stage1PointwiseCost (1 / 5) g (G.x i + z) (s i) :=
  H.profile_le C (H.real_bounds HL) hz hs hg hA hl

/-- Specialization to the elementary lattice comparison. -/
theorem Spec.assemble (H : G.Spec) (C : G.Cubic) (HL : G.LatticeBounds) :
    G.bound ≤ optimalCost (1 / 5) 5 :=
  H.of_rows C (H.real_bounds HL)

/-- Every checked pair of integer floors yields a global lower bound
on the original scalar infimum. -/
theorem Spec.of_runs (H : G.Spec) (C : G.Cubic) (HD : G.DecoderBounds)
    (hf : G.factor = 1) (h : ∀ a < 2, ∀ v, (G.row a).prices.chain.Run 0 [] v → G.T a ≤ v) :
    G.bound ≤ optimalCost (1 / 5) 5 := by
  apply H.assemble C
  intro a ha z k hk g A B hg hA hl
  simpa only [c, hf, one_mul] using
    G.row_bound H HD ha (h a ha) z k hk g A B hg.measurable hA hl

end

end Frontier.Benchmark.Generic.Grid
