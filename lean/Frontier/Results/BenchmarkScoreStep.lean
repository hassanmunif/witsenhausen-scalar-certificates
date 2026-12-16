/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.BenchmarkScorePair

/-!
# Keeping the cross term under dyadic refinement

The coarsening maps preserve order and use a common decoder for all
coordinates of each parent path. Only the sign and the magnitude of the
decoder response depend on the parity of the finer integer.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Witsenhausen Finset Real

namespace Frontier.Benchmark.Dyadic

noncomputable section

/-- Uniform part of the cross term at each refinement. -/
def credit (h q : ℝ) : ℝ := q * (1 - 4 * (h ^ 2 / 12))

private lemma risk_exact {g : ℝ → ℝ} (hg : Admissible g) (h : ℝ)
    (j : ℕ) (u l : ℝ) :
    let d := step h j / 4
    (risk h j (shift g d (l * d)) u + risk h j (shift g (-d) (l * -d)) u) / 2 =
      risk h (j + 1) g u + l ^ 2 * d ^ 2 - l * d * response g h j u d := by
  let d := step h j / 4
  let F (a k z : ℝ) := density h j z * (u - shift g a k (u + z)) ^ 2
  have hF (a k : ℝ) : Integrable (F a k) := shift_loss_int (shift_ok hg _ _) _ _ _ _
  let Y (z : ℝ) := density h j z * (g (u + d + z) - g (u - d + z))
  have hY : Integrable Y := response_int hg h j u d
  let K := l ^ 2 * d ^ 2
  let D := 2 * l * d
  have hD := density_integrable h j
  have him : Integrable (fun z ↦ F d 0 z + F (-d) 0 z) := (hF _ _).add (hF _ _)
  have hi : Integrable (fun z ↦ F d 0 z + F (-d) 0 z + 2 * K * density h j z) :=
    him.add (hD.const_mul _)
  have he : (∫ z, F d (l * d) z + F (-d) (l * -d) z) =
      ∫ z, (F d 0 z + F (-d) 0 z + 2 * K * density h j z) - D * Y z := by
    apply integral_congr_ae
    filter_upwards with z
    unfold F K D Y shift
    rw [add_right_comm u z d, show u + z + -d = u - d + z by ring]
    ring
  rw [integral_add (hF _ _) (hF _ _), integral_sub hi (hY.const_mul _),
    integral_add him (hD.const_mul _), integral_add (hF _ _) (hF _ _),
    integral_const_mul, integral_density, integral_const_mul] at he
  dsimp only
  rw [← risk_succ hg]
  unfold risk response
  unfold F K D Y d at he
  linarith only [he]

private lemma budget {t z d l q : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 12)
    (hz : 0 ≤ z) (htz : z + d ^ 2 ≤ t)
    (hq : 0 ≤ q) (hl : q ≤ l) :
    2 * (q * (1 - 4 * t)) * (z + d ^ 2) ≤
      l * d * (2 * d * (1 - d ^ 2 / 2 - 2 * z)) +
      2 * (q * (1 - 4 * t)) * z * (1 - 2 * d ^ 2) := by
  have h₁ : 0 ≤ (1 - d ^ 2 / 2 - 2 * z) := by nlinarith
  have h₂ : (1 - 4 * t) * (1 + 2 * z) ≤ 1 - d ^ 2 / 2 - 2 * z := by
    nlinarith [mul_nonneg ht hz]
  have h₃ := (mul_le_mul_of_nonneg_left h₂ hq).trans (mul_le_mul_of_nonneg_right hl h₁)
  linarith only [mul_le_mul_of_nonneg_right h₃ (sq_nonneg d)]

private lemma combined_credit {g : ℝ → ℝ} (hg : Admissible g) {h q l : ℝ}
    (hh : 0 < h) (hh' : h ≤ 1) (hq : 0 ≤ q) (hl : q ≤ l) (j : ℕ) (u : ℝ) :
    let d := step h j / 4
    2 * credit h q * spread h (j + 1) * score g u ≤
      l * d * response g h j u d +
      2 * credit h q * spread h j * ((score g (u + d) + score g (u - d)) / 2) := by
  let d := step h j / 4
  have he := step_bound hh j
  have hd : 0 ≤ d := he.1
  have hs := spread_nonneg h j
  have hlt : 0 ≤ l := hq.trans hl
  have hq' : 0 ≤ credit h q := mul_nonneg hq (by nlinarith)
  have hd' : d ≤ 1 := by unfold d; linarith [he.2]
  have ht := spread_le h (j + 1)
  rw [spread_succ] at ht
  have hb := budget (by positivity) (by nlinarith) hs ht hq hl
  have H := mul_le_mul_of_nonneg_right hb (score_nonneg hg u)
  have hD := mul_le_mul_of_nonneg_left (score_le_response hg hh hh' j u hd he.2)
    (show 0 ≤ l * d by positivity)
  have hS := mul_le_mul_of_nonneg_left (score_pair hg u hd hd')
    (show 0 ≤ 2 * credit h q * spread h j by positivity)
  dsimp only
  rw [spread_succ]
  unfold credit d at *
  linarith only [H, hD, hS]

/-- The extra charge in the path comparison vanishes on the original mesh. -/
def adjusted (h c q : ℝ) (j : ℕ) (g : ℝ → ℝ) (x u : ℝ) : ℝ :=
  c * (u - x) ^ 2 + risk h j g u + (1 + c) ^ 2 * spread h j -
    2 * credit h q * spread h j * score g u

private lemma adjusted_pair {g : ℝ → ℝ} (hg : Admissible g) {h : ℝ} (hh : 0 < h)
    (hh' : h ≤ 1) {c q : ℝ} (hc : 0 ≤ c) (hq : 0 ≤ q) (hl : q ≤ 1 - c)
    (j : ℕ) (x r : ℝ) (k : ℤ) :
    let d := step h j / 4
    (adjusted h c q j (shift g d ((1 + c) * d)) x (knot h r j (k / 2)) +
      adjusted h c q j (shift g (-d) ((1 + c) * -d)) x (knot h r j ((k + 1) / 2))) / 2 ≤
        adjusted h c q (j + 1) g x (knot h r (j + 1) k) := by
  let u := knot h r (j + 1) k
  dsimp only [adjusted]
  rw [score_shift hg, score_shift hg]
  have hs := spread_succ h j
  rcases knot_parents h r j k with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [ha, hb, ← sub_eq_add_neg]
    have hr := risk_exact hg h j u (1 + c)
    have H := combined_credit hg hh hh' hq (show q ≤ 1 + c by linarith) j u
    dsimp only [u] at H hr
    rw [hs] at H ⊢
    linarith only [H, hr]
  · rw [ha, hb, shift_recenter, shift_recenter, neg_neg]
    have hr := risk_exact hg h j u (1 - c)
    have H := combined_credit hg hh hh' hq hl j u
    dsimp only [u] at H hr
    rw [hs] at H ⊢
    rw [show knot h r (j + 1) k - 2 * (step h j / 4) + step h j / 4 =
      knot h r (j + 1) k - step h j / 4 by ring,
      show knot h r (j + 1) k - 2 * -(step h j / 4) + -(step h j / 4) =
      knot h r (j + 1) k + step h j / 4 by ring]
    linarith only [H, hr]

/-- A lattice lower bound with arbitrary quadratic control coefficient. -/
def Starting (n : ℕ) (x w : ℕ → ℝ) (h r b c B : ℝ) : Prop :=
  ∀ (u : ℕ → ℝ), MonotoneOn u (Set.Iio n) → (∀ i < n, ∃ k : ℤ, u i = r + k * h) →
    ∀ g : ℝ → ℝ, Admissible g →
      B ≤ ∑ i ∈ range n, w i * (c * (u i - b * x i) ^ 2 + gaussianCondRisk g (u i))

theorem propagate_credit {n : ℕ} {x w : ℕ → ℝ} {h r b c B : ℝ}
    (hw : ∀ i < n, 0 ≤ w i) (hh : 0 < h) (hh' : h ≤ 1)
    {q : ℝ} (hc : 0 ≤ c) (hq : 0 ≤ q) (hl : q ≤ 1 - c) (H : Starting n x w h r b c B)
    (j : ℕ) (v : ℕ → ℤ) (hv : MonotoneOn v (Set.Iio n)) (g : ℝ → ℝ)
    (hg : Admissible g) :
    B ≤ ∑ i ∈ range n, w i * adjusted h c q j g (b * x i) (knot h r j (v i)) := by
  induction j generalizing v g with
  | zero =>
    have hm : MonotoneOn (fun i ↦ knot h r 0 (v i)) (Set.Iio n) :=
      fun _ hi _ hk hik ↦ knot_mono hh _ _ (hv hi hk hik)
    simpa [adjusted, risk_zero, spread, step] using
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
    let ga := shift g d ((1 + c) * d)
    let gb := shift g (-d) ((1 + c) * -d)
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
        exact mul_le_mul_of_nonneg_left (adjusted_pair hg hh hh' hc hq hl j _ _ _)
          (hw i (mem_range.mp hi))

end

end Frontier.Benchmark.Dyadic
