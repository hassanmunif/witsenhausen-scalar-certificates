/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.BenchmarkRoundKernel

/-!
# Dyadic rounding of ordered scalar policies

An estimate on one lattice passes to every real signal path. Each refinement
compares two parent paths. Opposite translations of their decoders smooth the
noise density and compensate part of the additional quadratic control cost.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Witsenhausen Finset Real Filter Topology

namespace Frontier.Benchmark
namespace Dyadic

noncomputable section

private lemma risk_pair {g : ℝ → ℝ} (hg : Admissible g) {h : ℝ} (hh : 0 < h)
    (j : ℕ) (u : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    (risk h j (shift g (step h j / 4) (q * (step h j / 4))) u +
      risk h j (shift g (-(step h j / 4)) (q * (-(step h j / 4)))) u) / 2 ≤
        risk h (j + 1) g u + q ^ 2 * (step h j / 4) ^ 2 := by
  let d := step h j / 4
  let F (a k z : ℝ) := density h j z * (u - shift g a k (u + z)) ^ 2
  have hF (a k : ℝ) : Integrable (F a k) := shift_loss_int (shift_ok hg _ _) _ _ _ _
  have hd : 0 ≤ d := by unfold d step; positivity
  have hD := density_integrable h j
  have hl := (hF d (q * d)).add (hF (-d) (q * -d))
  have hr := ((hF d 0).add (hF (-d) 0)).add (hD.const_mul (2 * q ^ 2 * d ^ 2))
  have hv := integral_mono hl hr (fun z ↦ by
    have H := hg.1 (show u + z + -d ≤ u + z + d by linarith)
    have Hz := mul_nonneg (mul_nonneg (density_nonneg h j z) (mul_nonneg hq hd))
      (sub_nonneg.mpr H)
    change F d (q * d) z + F (-d) (q * -d) z ≤
      F d 0 z + F (-d) 0 z + 2 * q ^ 2 * d ^ 2 * density h j z
    unfold F shift
    linarith only [Hz])
  simp only [Pi.add_apply] at hv
  have him : Integrable (fun z ↦ F d 0 z + F (-d) 0 z) := (hF _ _).add (hF _ _)
  rw [integral_add (hF d _) (hF (-d) _), integral_add him
    (hD.const_mul _), integral_add (hF d _) (hF (-d) _), integral_const_mul,
    integral_density] at hv
  rw [← risk_succ hg]
  unfold risk
  unfold F d at hv
  linarith only [hv]

private def cost (h c : ℝ) (j : ℕ) (g : ℝ → ℝ) (x u : ℝ) : ℝ :=
  c * (u - x) ^ 2 + risk h j g u + (1 + c) ^ 2 * spread h j

-- Both parents share the same decoder shifts across all coordinates.
-- The two shifts swap roles for odd indices after recentering.
private lemma cost_pair {g : ℝ → ℝ} (hg : Admissible g) {h : ℝ} (hh : 0 < h)
    {c : ℝ} (hc : 0 ≤ c) (j : ℕ) (x r : ℝ) (k : ℤ) :
    let d := step h j / 4
    let l := min c 1
    (cost h c j (shift g d ((1 + l) * d)) x (knot h r j (k / 2)) +
      cost h c j (shift g (-d) ((1 + l) * -d)) x (knot h r j ((k + 1) / 2))) / 2 ≤
        cost h c (j + 1) g x (knot h r (j + 1) k) := by
  let d := step h j / 4
  let l := min c 1
  let u := knot h r (j + 1) k
  have hd : 0 ≤ d ^ 2 := sq_nonneg d
  have hl : 0 ≤ l := le_min hc zero_le_one
  have hm : l ≤ 1 := min_le_right _ _
  dsimp only [cost]
  rw [spread_succ]
  rcases knot_parents h r j k with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [ha, hb]
    have hp := risk_pair hg hh j u (add_nonneg zero_le_one hl)
    have hq : (1 + l) ^ 2 ≤ (1 + c) ^ 2 := by
      have hlc : l ≤ c := min_le_left _ _
      gcongr
    have hx := mul_le_mul_of_nonneg_right hq hd
    unfold u l at hp
    unfold l d at hx
    linarith only [hx, hp]
  · rw [ha, hb, shift_recenter, shift_recenter, neg_neg]
    have hp := risk_pair hg hh j u (sub_nonneg.mpr hm)
    have hq : (1 - l) ^ 2 + 4 * c ≤ (1 + c) ^ 2 := by
      unfold l
      rcases le_total c 1 with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; nlinarith [sq_nonneg (c - 1)]
    have hx := mul_le_mul_of_nonneg_right hq hd
    unfold u l at hp
    unfold l d at hx
    linarith only [hx, hp]

private def Base (n : ℕ) (x w : ℕ → ℝ) (h r b B : ℝ) : Prop :=
  ∀ (u : ℕ → ℝ), MonotoneOn u (Set.Iio n) → (∀ i < n, ∃ k : ℤ, u i = r + k * h) →
    ∀ g : ℝ → ℝ, Admissible g →
      B ≤ ∑ i ∈ range n, w i * (b / 25 * (u i - b * x i) ^ 2 + gaussianCondRisk g (u i))

private lemma propagate {n : ℕ} {x w : ℕ → ℝ} {h r b B : ℝ}
    (hw : ∀ i < n, 0 ≤ w i) (hh : 0 < h) (hb : 0 < b) (H : Base n x w h r b B)
    (j : ℕ) (v : ℕ → ℤ) (hv : MonotoneOn v (Set.Iio n)) (g : ℝ → ℝ)
    (hg : Admissible g) :
    B ≤ ∑ i ∈ range n, w i * cost h (b / 25) j g (b * x i) (knot h r j (v i)) := by
  induction j generalizing v g with
  | zero =>
    have hm : MonotoneOn (fun i ↦ knot h r 0 (v i)) (Set.Iio n) :=
      fun _ hi _ hk hik ↦ knot_mono hh _ _ (hv hi hk hik)
    simpa [cost, risk_zero, spread, step] using
      H _ hm (fun i _ ↦ ⟨v i, by simp [knot, step]⟩) g hg
  | succ j ih =>
    let va := fun i ↦ v i / 2
    let vb := fun i ↦ (v i + 1) / 2
    have ha : MonotoneOn va (Set.Iio n) := by
      intro i hi k hk hik
      have := hv hi hk hik
      unfold va
      omega
    have hb' : MonotoneOn vb (Set.Iio n) := by
      intro i hi k hk hik
      have := hv hi hk hik
      unfold vb
      omega
    let d := step h j / 4
    let l := min (b / 25) 1
    let ga := shift g d ((1 + l) * d)
    let gb := shift g (-d) ((1 + l) * -d)
    have h₁ := ih va ha ga (shift_ok hg _ _)
    have h₂ := ih vb hb' gb (shift_ok hg _ _)
    have ht := add_le_add h₁ h₂
    rw [← sum_add_distrib] at ht
    calc
      B = (B + B) / 2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right ht (by norm_num : (0 : ℝ) ≤ 2)
      _ ≤ _ := by
        rw [sum_div]
        refine sum_le_sum fun i hi ↦ ?_
        rw [← mul_add, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (cost_pair hg hh (by positivity) j _ _ _)
          (hw i (mem_range.mp hi))

private lemma cap {g : ℝ → ℝ} (hg : Admissible g) {h b : ℝ}
    (hb : 0 < b) (hb' : 1 ≤ b ^ 2 * (1 - h ^ 2 / 12)) (j : ℕ) (u x : ℝ) :
    cost h (b / 25) j (scale g b) (b * x) u ≤
      b ^ 3 * stage1PointwiseCost (1 / 5) g x (u / b) + (1 + b / 25) ^ 2 * (h ^ 2 / 12) := by
  unfold cost stage1PointwiseCost
  have H := risk_scaled hg hb hb' j u
  have hs := mul_le_mul_of_nonneg_left (spread_le h j) (sq_nonneg (1 + b / 25))
  have he : b / 25 * (u - b * x) ^ 2 = b ^ 3 * ((1 / 5) ^ 2 * (u / b - x) ^ 2) := by
    field_simp
    ring
  linarith only [he, H, hs]

-- Round the scaled path down on successively finer meshes. The comparison
-- with the original risk is uniform in the mesh, so its continuity suffices.
private lemma finish {n : ℕ} {x w : ℕ → ℝ} {h r b B : ℝ}
    (hw : ∀ i < n, 0 ≤ w i) (hh : 0 < h) (hb : 0 < b)
    (hb' : 1 ≤ b ^ 2 * (1 - h ^ 2 / 12)) (H : Base n x w h r b B)
    (s : ℕ → ℝ) (hs : MonotoneOn s (Set.Iio n)) (g : ℝ → ℝ) (hg : Admissible g) :
    B ≤ b ^ 3 * (∑ i ∈ range n, w i * stage1PointwiseCost (1 / 5) g (x i) (s i)) +
      (∑ i ∈ range n, w i) * (1 + b / 25) ^ 2 * (h ^ 2 / 12) := by
  let v (j i : ℕ) := idx h r (b * s i) j
  let u (j i : ℕ) := knot h r j (v j i)
  have hv (j : ℕ) : MonotoneOn (v j) (Set.Iio n) := by
    intro i hi k hk hik
    apply Int.floor_mono
    exact div_le_div_of_nonneg_right
      (sub_le_sub (mul_le_mul_of_nonneg_left (hs hi hk hik) hb.le) le_rfl)
      (by unfold step; positivity)
  have hu (i : ℕ) : Tendsto (fun j ↦ u j i / b) atTop (𝓝 (s i)) := by
    simpa only [mul_div_cancel_left₀ _ hb.ne'] using
      (tendsto_knot hh r (b * s i)).div_const b
  have hc : Continuous (gaussianCondRisk g) := by
    obtain ⟨A, D, hA, hg'⟩ := hg.2
    exact ((analyticOnNhd_gaussianCondRisk_of_linear_bound hg.1.measurable hA hg').contDiff
      (n := ⊤)).continuous
  have ht : Tendsto (fun j ↦ ∑ i ∈ range n, w i * stage1PointwiseCost (1 / 5) g (x i) (u j i / b))
      atTop (𝓝 (∑ i ∈ range n, w i * stage1PointwiseCost (1 / 5) g (x i) (s i))) := by
    refine tendsto_finsetSum _ fun i _ ↦ ?_
    have hi : Continuous (fun z ↦ w i * stage1PointwiseCost (1 / 5) g (x i) z) := by
      unfold stage1PointwiseCost
      fun_prop
    exact (hi.tendsto _).comp (hu i)
  apply ge_of_tendsto ((ht.const_mul (b ^ 3)).add_const _)
  filter_upwards with j
  refine (propagate hw hh hb H j (v j) (hv j) _ (scale_ok hg hb)).trans ?_
  rw [mul_sum, sum_mul, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun i hi ↦ ?_
  convert mul_le_mul_of_nonneg_left (cap hg hb hb' j (u j i) (x i)) (hw i (mem_range.mp hi))
    using 1
  ring

end
end Dyadic

/-- A lower bound checked on one lattice extends to ordered real signals.
The scaled comparison uses only linear growth and monotonicity of the decoder. -/
theorem dyadic_rounding {n : ℕ} {x w : ℕ → ℝ} {h r b B : ℝ}
    (hw : ∀ i < n, 0 ≤ w i) (hh : 0 < h) (hb : 0 < b)
    (hb' : 1 ≤ b ^ 2 * (1 - h ^ 2 / 12))
    (H : ∀ (u : ℕ → ℝ), MonotoneOn u (Set.Iio n) → (∀ i < n, ∃ k : ℤ, u i = r + k * h) →
      ∀ g : ℝ → ℝ, Monotone g → (∃ A D : ℝ, 0 ≤ A ∧ ∀ y, |g y| ≤ A * |y| + D) →
        B ≤ ∑ i ∈ range n, w i * (b / 25 * (u i - b * x i) ^ 2 + gaussianCondRisk g (u i)))
    (s : ℕ → ℝ) (hs : MonotoneOn s (Set.Iio n)) (g : ℝ → ℝ)
    (hg : Monotone g) (hlin : ∃ A D : ℝ, 0 ≤ A ∧ ∀ y, |g y| ≤ A * |y| + D) :
    B ≤ b ^ 3 * (∑ i ∈ range n, w i * stage1PointwiseCost (1 / 5) g (x i) (s i)) +
      (∑ i ∈ range n, w i) * (1 + b / 25) ^ 2 * (h ^ 2 / 12) :=
  Dyadic.finish hw hh hb hb' (fun u hu hk f hf ↦ H u hu hk f hf.1 hf.2) s hs g ⟨hg, hlin⟩

end Frontier.Benchmark
