/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.BenchmarkDecoder
import Frontier.Results.BenchmarkScore
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Uniform loss from truncating ordered Gaussian interval increments

Keep each interval of at most `p` atoms whose endpoint signals are within `D` of the
observation. At each observation a single short block captures all atoms with small
noise and small control. Testing its mean against the full list bounds the discarded
increments, independently of the size and diameter of the list.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace Frontier.Benchmark.Truncation

noncomputable section

/-- All short intervals in the observation band. Ordered signals make the two
endpoint tests sufficient for the entire interval. -/
def retained (n p : ℕ) (D y : ℝ) (m s : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range n, ∑ i ∈ range j,
    if j < i + p ∧ |y - s i| ≤ D ∧ |y - s j| ≤ D then increment m s i j else 0

/-- Pairs at least `p` indices apart cannot lie in the same source window of radius `r`. -/
def Separated (n p : ℕ) (x : ℕ → ℝ) (r : ℝ) : Prop :=
  ∀ i j, i + p ≤ j → j < n → 2 * r < x j - x i

variable {n p a b : ℕ} {m w x s : ℕ → ℝ} {D y U A d : ℝ}

/-- A lower spacing bound gives the required separation, also on nonuniform grids. -/
theorem separated_of_spacing (hd : 0 < d)
    (hx : ∀ i j, i ≤ j → j < n → (j - i : ℕ) * d ≤ x j - x i)
    {r : ℝ} (hp : 2 * r < p * d) : Separated n p x r := by
  intro i j hij hj
  have h : (p : ℝ) ≤ ((j - i : ℕ) : ℝ) := by exact_mod_cast (show p ≤ j - i by omega)
  exact (hp.trans_le (mul_le_mul_of_nonneg_right h hd.le)).trans_le
    (hx i j (by omega) hj)

theorem retained_nonneg (hm : ∀ i < n, 0 < m i) (hs : MonotoneOn s (Set.Iio n)) :
    0 ≤ retained n p D y m s := by
  refine sum_nonneg fun j hj ↦ sum_nonneg fun i hi ↦ ?_
  split_ifs
  · exact increment_nonneg hm hs (mem_range.mp hi) (mem_range.mp hj)
  · exact le_rfl

theorem retained_le (hm : ∀ i < n, 0 < m i) (hs : MonotoneOn s (Set.Iio n)) :
    retained n p D y m s ≤ scatter m s 0 n := by
  rw [← sum_increment hm]
  refine sum_le_sum fun j hj ↦ sum_le_sum fun i hi ↦ ?_
  split_ifs
  · exact le_rfl
  · exact increment_nonneg hm hs (mem_range.mp hi) (mem_range.mp hj)

/-- The subtriangle on any contiguous block telescopes to the block scatter. -/
theorem block_sum (hm : ∀ i < n, 0 < m i) (hab : a ≤ b) (hb : b ≤ n) :
    ∑ j ∈ Ico a b, ∑ i ∈ Ico a j, increment m s i j = scatter m s a b := by
  calc
    _ = ∑ j ∈ Ico a b, (scatter m s a (j + 1) - scatter m s a j) := by
      refine sum_congr rfl fun j hj ↦ ?_
      obtain ⟨hl, hr⟩ := mem_Ico.mp hj
      have hsj : scatter m s j (j + 1) = 0 := by
        simp only [scatter, sum_Ico_succ_top le_rfl, Ico_self, sum_empty, zero_add]
        rw [sub_eq_zero, eq_div_iff (hm j (hr.trans_le hb)).ne']
        ring
      let F (i : ℕ) := scatter m s i (j + 1) - scatter m s i j
      change ∑ i ∈ Ico a j, (F i - F (i + 1)) = F a
      rw [sum_Ico_eq_sub _ hl, sum_range_sub' F, sum_range_sub' F]
      have h₀ : F j = 0 := by simp [F, hsj, show scatter m s j j = 0 by simp [scatter]]
      rw [h₀]
      ring
    _ = _ := by
      rw [sum_Ico_sub (scatter m s a) hab]
      simp [scatter]

/-- Every short block in the band is completely paid for by its retained intervals. -/
theorem block_le (hm : ∀ i < n, 0 < m i) (hs : MonotoneOn s (Set.Iio n))
    (hab : a ≤ b) (hb : b ≤ n) (hp : b ≤ a + p)
    (hD : ∀ i ∈ Ico a b, |y - s i| ≤ D) :
    scatter m s a b ≤ retained n p D y m s := by
  let c (i j : ℕ) := if j < i + p ∧ |y - s i| ≤ D ∧ |y - s j| ≤ D
    then increment m s i j else 0
  have hc (j : ℕ) (hj : j ∈ range n) (i : ℕ) (hi : i ∈ range j) : 0 ≤ c i j := by
    unfold c
    split_ifs
    · exact increment_nonneg hm hs (mem_range.mp hi) (mem_range.mp hj)
    · exact le_rfl
  calc
    _ = ∑ j ∈ Ico a b, ∑ i ∈ Ico a j, c i j := by
      rw [← block_sum hm hab hb]
      refine sum_congr rfl fun j hj ↦ sum_congr rfl fun i hi ↦ ?_
      obtain ⟨hli, hri⟩ := mem_Ico.mp hi
      have hrj := (mem_Ico.mp hj).2
      exact (ite_eq_left ⟨by omega, hD i (mem_Ico.mpr ⟨hli, hri.trans hrj⟩), hD j hj⟩).symm
    _ ≤ ∑ j ∈ Ico a b, ∑ i ∈ range j, c i j := by
      refine sum_le_sum fun j hj ↦ sum_le_sum_of_subset_of_nonneg
        (fun i hi ↦ mem_range.mpr (mem_Ico.mp hi).2) fun i hi _ ↦ ?_
      exact hc j (mem_range.mpr ((mem_Ico.mp hj).2.trans_le hb)) i hi
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (fun j hj ↦ mem_range.mpr ((mem_Ico.mp hj).2.trans_le hb)) fun j hj _ ↦
        sum_nonneg (hc j hj)

private theorem block_mean (hm : ∀ i < n, 0 < m i) (hab : a < b) (hb : b ≤ n)
    (hu : ∀ i ∈ Ico a b, |y - s i| ≤ U) :
    ∃ g : ℝ, |y - g| ≤ U ∧ ∑ i ∈ Ico a b, m i * (s i - g) ^ 2 = scatter m s a b := by
  let M := ∑ i ∈ Ico a b, m i
  let V := ∑ i ∈ Ico a b, m i * s i
  have hp (i : ℕ) (hi : i ∈ Ico a b) := hm i ((mem_Ico.mp hi).2.trans_le hb)
  have hM : 0 < M := sum_pos hp ⟨a, mem_Ico.mpr ⟨le_rfl, hab⟩⟩
  let g := V / M
  have hg : M * g = V := mul_div_cancel₀ V hM.ne'
  refine ⟨g, ?_, ?_⟩
  · apply (mul_le_mul_iff_right₀ hM).mp
    rw [← abs_of_pos hM, ← abs_mul, abs_of_pos hM, mul_sub, hg]
    dsimp only [M, V]
    rw [sum_mul, sum_mul, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi ↦ ?_)
    rw [← mul_sub, abs_mul, abs_of_pos (hp i hi)]
    exact mul_le_mul_of_nonneg_left (hu i hi) (hp i hi).le
  · calc
      _ = (∑ i ∈ Ico a b, m i * s i ^ 2) - 2 * V * g + M * g ^ 2 := by
        dsimp only [M, V]
        simp only [sum_mul, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun i _ ↦ by ring
      _ = _ := by
        change _ = _ - V ^ 2 / M
        rw [← hg, mul_pow]
        field_simp
        ring

/-- At each observation a single decoder fits inside the observation band and
agrees with a block mean on the indices selected by P and the inner noise test.
The block can be empty, in which case the trial decoder is the observation. -/
theorem covering_block (hm : ∀ i < n, 0 < m i) (hs : MonotoneOn s (Set.Iio n))
    (hU : 0 ≤ U) (hD : U ≤ D) (P : ℕ → Prop)
    (hP : ∀ i j, i + p ≤ j → j < n → P i → ¬ P j) :
    ∃ (C : Finset ℕ) (g : ℝ), C ⊆ range n ∧ |y - g| ≤ U ∧
      (∀ i < n, |y - s i| ≤ U → P i → i ∈ C) ∧
      ∑ i ∈ C, m i * (s i - g) ^ 2 ≤ retained n p D y m s := by
  classical
  let J := (range n).filter fun i ↦ |y - s i| ≤ U ∧ P i
  have hj (i : ℕ) (hi : i ∈ J) : i < n ∧ |y - s i| ≤ U ∧ P i := by
    simpa only [J, mem_filter, mem_range] using hi
  by_cases h : J.Nonempty
  · let a := J.min' h
    let b := J.max' h
    have ha : a ∈ J := J.min'_mem h
    have hb : b ∈ J := J.max'_mem h
    obtain ⟨han, hsa, hxa⟩ := hj a ha
    obtain ⟨hbn, hsb, hxb⟩ := hj b hb
    have hab : a ≤ b := J.le_max' a ha
    have hp : b < a + p := lt_of_not_ge fun h ↦ hP a b h hbn hxa hxb
    have hu (i : ℕ) (hi : i ∈ Ico a (b + 1)) : |y - s i| ≤ U := by
      obtain ⟨hl, hr⟩ := mem_Ico.mp hi
      have hin : i < n := by omega
      exact abs_le.mpr ⟨by linarith only [(abs_le.mp hsb).1, hs hin hbn (by omega)],
        by linarith only [(abs_le.mp hsa).2, hs han hin hl]⟩
    obtain ⟨g, hg, he⟩ := block_mean hm (by omega : a < b + 1) hbn hu
    refine ⟨Ico a (b + 1), g, fun i hi ↦ mem_range.mpr ((mem_Ico.mp hi).2.trans_le hbn),
      hg, ?_, he.le.trans (block_le hm hs (by omega) hbn hp fun i hi ↦ (hu i hi).trans hD)⟩
    intro i hi hsi hxi
    have hi' : i ∈ J := mem_filter.mpr ⟨mem_range.mpr hi, hsi, hxi⟩
    exact mem_Ico.mpr ⟨J.min'_le i hi', Nat.lt_succ_of_le (J.le_max' i hi')⟩
  · refine ⟨∅, y, empty_subset _, by simpa using hU, ?_, ?_⟩
    · intro i hi hsi hxi
      exact (h ⟨i, mem_filter.mpr ⟨mem_range.mpr hi, hsi, hxi⟩⟩).elim
    · rw [sum_empty]
      exact retained_nonneg hm hs

/-- Squared loss allowance for noise outside the inner band. -/
def noise (U z : ℝ) : ℝ := if U < |z| then (|z| + U) ^ 2 else 0

/-- Squared loss allowance for a large control move, used only inside the noise band. -/
def move (U A c : ℝ) : ℝ := if A < |c| then (2 * U) ^ 2 else 0

private theorem noise_nonneg (U z : ℝ) : 0 ≤ noise U z := by
  unfold noise
  split_ifs <;> positivity

private theorem move_nonneg (U A c : ℝ) : 0 ≤ move U A c := by
  unfold move
  split_ifs <;> positivity

private theorem outside_loss {v g q : ℝ} (hg : |y - g| ≤ U) (hq : 0 ≤ q)
    (hout : |y - v| ≤ U → (|y - v| + U) ^ 2 ≤ q) :
    (v - g) ^ 2 ≤ noise U (y - v) + q := by
  have hb : |v - g| ≤ |y - v| + U := by
    refine (abs_sub_le v y g).trans ?_
    rw [abs_sub_comm v y]
    exact add_le_add le_rfl hg
  have hh : (v - g) ^ 2 ≤ (|y - v| + U) ^ 2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) hb 2
  by_cases hv : U < |y - v|
  · rw [noise, ite_eq_left hv]
    exact le_add_of_le_of_nonneg hh hq
  · exact le_add_of_nonneg_of_le (noise_nonneg _ _) (hh.trans (hout (le_of_not_gt hv)))

/-- Generic short-block comparison. For an atom outside the selected set one pays
either the common noise allowance or an individual bound q on its squared loss. -/
theorem pointwise_core (hm : ∀ i < n, 0 < m i) (hs : MonotoneOn s (Set.Iio n))
    (hU : 0 ≤ U) (hD : U ≤ D) (P : ℕ → Prop)
    (hP : ∀ i j, i + p ≤ j → j < n → P i → ¬ P j)
    (q : ℕ → ℝ) (hq : ∀ i < n, 0 ≤ q i)
    (hout : ∀ i < n, |y - s i| ≤ U → ¬ P i → (|y - s i| + U) ^ 2 ≤ q i) :
    0 ≤ scatter m s 0 n - retained n p D y m s ∧
      scatter m s 0 n - retained n p D y m s ≤
        ∑ i ∈ range n, m i * (noise U (y - s i) + q i) := by
  refine ⟨sub_nonneg.mpr (retained_le hm hs), sub_le_iff_le_add.mpr ?_⟩
  obtain ⟨C, g, hC, hg, hcov, hfit⟩ := covering_block (y := y) hm hs hU hD P hP
  calc
    _ ≤ ∑ i ∈ range n, m i * (s i - g) ^ 2 := by
      rw [← sum_increment hm]
      exact sum_le_loss hm hs g (increment m s) fun _ _ _ _ ↦ Or.inr le_rfl
    _ = (∑ i ∈ range n \ C, m i * (s i - g) ^ 2) +
        ∑ i ∈ C, m i * (s i - g) ^ 2 := (sum_sdiff hC).symm
    _ ≤ _ := by
      refine add_le_add ?_ hfit
      refine (sum_le_sum fun i hi ↦ ?_).trans (sum_le_sum_of_subset_of_nonneg
        sdiff_subset fun i hi _ ↦ mul_nonneg (hm i (mem_range.mp hi)).le
          (add_nonneg (noise_nonneg _ _) (hq i (mem_range.mp hi))))
      obtain ⟨hi', hnot⟩ := mem_sdiff.mp hi
      have hin := mem_range.mp hi'
      exact mul_le_mul_of_nonneg_left (outside_loss hg (hq i hin)
        fun hv ↦ hout i hin hv (fun ht ↦ hnot (hcov i hin hv ht))) (hm i hin).le

/-- Dimension-free pointwise truncation. The masses may be arbitrary positive
numbers, with no normalization or bound on the signal alphabet. -/
theorem pointwise (hm : ∀ i < n, 0 < m i) (hs : MonotoneOn s (Set.Iio n))
    (hU : 0 ≤ U) (hD : U ≤ D) (hx : Separated n p x (U + A)) (y : ℝ) :
    0 ≤ scatter m s 0 n - retained n p D y m s ∧
      scatter m s 0 n - retained n p D y m s ≤
        ∑ i ∈ range n, m i * (noise U (y - s i) + move U A (s i - x i)) := by
  refine pointwise_core hm hs hU hD (fun i ↦ |y - x i| ≤ U + A) ?_
    (fun i ↦ move U A (s i - x i)) (fun _ _ ↦ move_nonneg _ _ _) ?_
  · intro i j hij hj hi h
    linarith only [hx i j hij hj, (abs_le.mp hi).2, (abs_le.mp h).1]
  · intro i _ h hnot
    have hc : A < |s i - x i| := by
      by_contra! h'
      exact hnot ((abs_sub_le y (s i) (x i)).trans (add_le_add h h'))
    rw [move, ite_eq_left hc]
    exact pow_le_pow_left₀ (add_nonneg (abs_nonneg _) hU) (by linarith only [h]) 2

/-- Gaussian risk of the finite posterior, with the original unnormalized prior. -/
def fullRisk (n : ℕ) (w s : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range n, w i * gaussianCondRisk (posterior n w s) (s i)

/-- Integrated short-interval part of the Gaussian risk. -/
def retainedRisk (n p : ℕ) (D : ℝ) (w s : ℕ → ℝ) : ℝ :=
  ∫ y, retained n p D y (observation w s y) s

/-- Gaussian integral of the noise allowance. -/
def noiseTail (U : ℝ) : ℝ :=
  ∫ z, gaussianPDFReal 0 1 z * noise U z

private theorem obs_pos (hw : ∀ i < n, 0 < w i) (s : ℕ → ℝ) (y : ℝ) :
    ∀ i < n, 0 < observation w s y i :=
  fun i hi ↦ mul_pos (hw i hi) (gaussianPDFReal_pos _ _ _ one_ne_zero)

theorem full_integral (hw : ∀ i < n, 0 < w i) (s : ℕ → ℝ) :
    Integrable (fun y ↦ scatter (observation w s y) s 0 n) volume ∧
    (∫ y, scatter (observation w s y) s 0 n) = fullRisk n w s := by
  by_cases hn : n = 0
  · simp [hn, fullRisk, scatter]
  obtain ⟨hi, he⟩ := posterior_integral hw (Nat.pos_of_ne_zero hn) s
  have h (y : ℝ) : ∑ j ∈ range n, ∑ i ∈ range j,
      increment (observation w s y) s i j = scatter (observation w s y) s 0 n :=
    sum_increment (obs_pos hw s y)
  simp_rw [h] at hi he
  exact ⟨hi, he⟩

private theorem measurable_retained (n p : ℕ) (D : ℝ) (w s : ℕ → ℝ) :
    Measurable (fun y ↦ retained n p D y (observation w s y) s) := by
  unfold retained
  refine Finset.measurable_sum _ fun j _ ↦ Finset.measurable_sum _ fun i _ ↦ ?_
  by_cases hp : j < i + p
  · simp only [hp, true_and]
    have hm (k : ℕ) : MeasurableSet {y | |y - s k| ≤ D} :=
      measurableSet_le (by fun_prop) measurable_const
    refine Measurable.ite ((hm i).inter (hm j)) ?_ measurable_const
    unfold increment scatter observation
    fun_prop
  · simp [hp]

/-- Clipping and shortening the increments preserve integrability. -/
theorem integrable_retained (hw : ∀ i < n, 0 < w i) (hs : MonotoneOn s (Set.Iio n))
    (p : ℕ) (D : ℝ) :
    Integrable (fun y ↦ retained n p D y (observation w s y) s) volume := by
  refine (full_integral hw s).1.mono' (measurable_retained n p D w s).aestronglyMeasurable
    (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (retained_nonneg (obs_pos hw s y) hs)]
  exact retained_le (obs_pos hw s y) hs

theorem retainedRisk_nonneg (hw : ∀ i < n, 0 < w i) (hs : MonotoneOn s (Set.Iio n)) :
    0 ≤ retainedRisk n p D w s :=
  integral_nonneg fun y ↦ retained_nonneg (obs_pos hw s y) hs

private theorem noise_bound (hU : 0 ≤ U) (z : ℝ) : noise U z ≤ 4 * z ^ 2 := by
  unfold noise
  split_ifs with h
  · have hh := pow_le_pow_left₀ (add_nonneg (abs_nonneg z) hU)
      (by linarith only [h] : |z| + U ≤ 2 * |z|) 2
    simpa [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using hh
  · positivity

private theorem noise_int (hU : 0 ≤ U) :
    Integrable (fun z ↦ gaussianPDFReal 0 1 z * noise U z) volume := by
  have hm : Measurable (noise U) := by
    unfold noise
    exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
      (by fun_prop) measurable_const
  refine ((Dyadic.power_int 2).const_mul 4).mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
  have hp := gaussianPDFReal_nonneg 0 1 z
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp (noise_nonneg _ _))]
  exact (mul_le_mul_of_nonneg_left (noise_bound hU z) hp).trans_eq (by ring)

private theorem term_integral (hU : 0 ≤ U) (w v t : ℝ) :
    let F (y : ℝ) := w * gaussianPDFReal 0 1 (y - v) *
      (noise U (y - v) + move U A (v - t))
    Integrable F volume ∧ (∫ y, F y) = w * (noiseTail U + move U A (v - t)) := by
  let c := move U A (v - t)
  let f (z : ℝ) := gaussianPDFReal 0 1 z * noise U z + gaussianPDFReal 0 1 z * c
  have hc := (integrable_gaussianPDFReal 0 1).mul_const c
  have hi : Integrable f volume := (noise_int hU).add hc
  have h (y : ℝ) : w * gaussianPDFReal 0 1 (y - v) *
      (noise U (y - v) + move U A (v - t)) = w * f (y - v) := by
    unfold f c
    ring
  dsimp only
  simp_rw [h]
  refine ⟨(hi.comp_sub_right v).const_mul w, ?_⟩
  rw [integral_const_mul, integral_sub_right_eq_self]
  unfold f
  rw [integral_add (noise_int hU) hc, integral_mul_const,
    integral_gaussianPDFReal_eq_one _ one_ne_zero, one_mul]
  rfl

/-- Integrated truncation with the exact noise-tail and control-tail allowances.
Both tails are measured under the original unnormalized prior. -/
theorem integrated (hw : ∀ i < n, 0 < w i) (hs : MonotoneOn s (Set.Iio n))
    (hU : 0 ≤ U) (hD : U ≤ D) (hx : Separated n p x (U + A)) :
    0 ≤ fullRisk n w s - retainedRisk n p D w s ∧
      fullRisk n w s - retainedRisk n p D w s ≤
        (∑ i ∈ range n, w i) * noiseTail U +
          ∑ i ∈ range n, w i * move U A (s i - x i) := by
  obtain ⟨hi, he⟩ := full_integral hw s
  have hr := integrable_retained hw hs p D
  have hh (y : ℝ) := pointwise (obs_pos hw s y) hs hU hD hx y
  let F (i : ℕ) (y : ℝ) := observation w s y i * (noise U (y - s i) + move U A (s i - x i))
  have hf (i : ℕ) (_ : i ∈ range n) : Integrable (F i) volume :=
    (term_integral (A := A) hU (w i) (s i) (x i)).1
  rw [← he, retainedRisk, ← integral_sub hi hr]
  refine ⟨integral_nonneg fun y ↦ (hh y).1, ?_⟩
  calc
    _ ≤ ∫ y, ∑ i ∈ range n, F i y :=
      integral_mono (hi.sub hr) (integrable_finsetSum _ hf) fun y ↦ (hh y).2
    _ = _ := by
      rw [integral_finsetSum _ hf, sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [← mul_add]
      exact (term_integral hU (w i) (s i) (x i)).2

/-- Total weighted squared first-stage displacement, without the control price. -/
def energy (n : ℕ) (w x s : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range n, w i * (s i - x i) ^ 2

theorem energy_nonneg (hw : ∀ i < n, 0 < w i) (x s : ℕ → ℝ) :
    0 ≤ energy n w x s :=
  sum_nonneg fun i hi ↦ mul_nonneg (hw i (mem_range.mp hi)).le (sq_nonneg _)

private theorem noise_fourth (hU : 0 ≤ U) (z : ℝ) : U ^ 2 * noise U z ≤ 4 * z ^ 4 := by
  by_cases h : U < |z|
  · have hh : U ^ 2 ≤ z ^ 2 := by simpa using pow_le_pow_left₀ hU h.le 2
    exact (mul_le_mul hh (noise_bound hU z) (noise_nonneg _ _) (sq_nonneg _)).trans_eq (by ring)
  · rw [noise, ite_eq_right h, mul_zero]
    positivity

private theorem move_fourth (U c : ℝ) : U ^ 2 * move U (2 * U ^ 2) c ≤ c ^ 2 := by
  unfold move
  split_ifs with h
  · have hh : (2 * U ^ 2) ^ 2 ≤ c ^ 2 := by
      simpa using pow_le_pow_left₀ (by positivity) h.le 2
    exact (show U ^ 2 * (2 * U) ^ 2 = (2 * U ^ 2) ^ 2 by ring).le.trans hh
  · rw [mul_zero]
    exact sq_nonneg _

/-- A convenient polynomial version that can be used without indicator functions. -/
theorem pointwise_fourth (hm : ∀ i < n, 0 < m i) (hs : MonotoneOn s (Set.Iio n))
    (hU : 0 ≤ U) (hD : U ≤ D) (hx : Separated n p x (U + 2 * U ^ 2)) (y : ℝ) :
    U ^ 2 * (scatter m s 0 n - retained n p D y m s) ≤
      ∑ i ∈ range n, m i * (4 * (y - s i) ^ 4 + (s i - x i) ^ 2) := by
  apply (mul_le_mul_of_nonneg_left (pointwise hm hs hU hD hx y).2 (sq_nonneg U)).trans
  rw [mul_sum]
  refine sum_le_sum fun i hi ↦ ?_
  rw [mul_left_comm, mul_add]
  exact mul_le_mul_of_nonneg_left (add_le_add (noise_fourth hU _) (move_fourth _ _))
    (hm i (mem_range.mp hi)).le

/-- The fourth moment gives a pure rational estimate of the Gaussian allowance. -/
theorem noiseTail_fourth (hU : 0 ≤ U) : U ^ 2 * noiseTail U ≤ 12 := by
  rw [noiseTail, ← integral_const_mul]
  calc
    _ ≤ ∫ z, 4 * (gaussianPDFReal 0 1 z * z ^ 4) := by
      refine integral_mono ((noise_int hU).const_mul _) ((Dyadic.power_int 4).const_mul _)
        fun z ↦ ?_
      change U ^ 2 * (_ * _) ≤ 4 * (_ * _)
      rw [mul_left_comm, mul_left_comm (4 : ℝ)]
      exact mul_le_mul_of_nonneg_left (noise_fourth hU z) (gaussianPDFReal_nonneg _ _ _)
    _ = _ := by rw [integral_const_mul, Dyadic.power_four]; norm_num

/-- With source radius U + 2U² the error times U² is bounded by twelve times
the prior mass plus the control energy. -/
theorem integrated_fourth (hw : ∀ i < n, 0 < w i) (hs : MonotoneOn s (Set.Iio n))
    (hU : 0 ≤ U) (hD : U ≤ D) (hx : Separated n p x (U + 2 * U ^ 2)) :
    U ^ 2 * (fullRisk n w s - retainedRisk n p D w s) ≤
      12 * (∑ i ∈ range n, w i) + energy n w x s := by
  apply (mul_le_mul_of_nonneg_left (integrated hw hs hU hD hx).2 (sq_nonneg U)).trans
  rw [mul_add, mul_left_comm, mul_comm (12 : ℝ), mul_sum (range n)]
  refine add_le_add (mul_le_mul_of_nonneg_left (noiseTail_fourth hU)
    (sum_nonneg fun i hi ↦ (hw i (mem_range.mp hi)).le)) ?_
  refine sum_le_sum fun i hi ↦ ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (move_fourth _ _) (hw i (mem_range.mp hi)).le

private theorem scaled_pdf (z : ℝ) :
    gaussianPDFReal 0 1 (2 * z) =
      gaussianPDFReal 0 1 z * Real.exp (-(3 * (2 * z) ^ 2 / 8)) := by
  simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- Dilating the standard Gaussian by two bounds the clipped second moment
exponentially, with no numerical estimate of the distribution function. -/
theorem noiseTail_exp (hU : 0 ≤ U) : noiseTail U ≤ 32 * Real.exp (-(3 * U ^ 2 / 8)) := by
  let F (z : ℝ) := gaussianPDFReal 0 1 z * noise U z
  have ht : (2 : ℝ) ≠ 0 := by norm_num
  have hi : Integrable (fun z ↦ 2 * F (2 * z)) volume :=
    ((integrable_comp_mul_left_iff F ht).mpr (noise_int hU)).const_mul _
  calc
    _ = ∫ z, 2 * F (2 * z) := by
      have hh := Measure.integral_comp_mul_left F 2
      rw [abs_of_pos (by norm_num : 0 < (2 : ℝ)⁻¹), smul_eq_mul] at hh
      rw [integral_const_mul, hh, ← mul_assoc, mul_inv_cancel₀ ht, one_mul]
      rfl
    _ ≤ ∫ z, 32 * Real.exp (-(3 * U ^ 2 / 8)) * (gaussianPDFReal 0 1 z * z ^ 2) := by
      refine integral_mono hi ((Dyadic.power_int 2).const_mul _) fun z ↦ ?_
      have hp := gaussianPDFReal_nonneg 0 1 z
      dsimp only [F]
      by_cases hz : U < |2 * z|
      · have hb : U ^ 2 ≤ (2 * z) ^ 2 := by
          simpa only [sq_abs] using pow_le_pow_left₀ hU hz.le 2
        have hφ : gaussianPDFReal 0 1 (2 * z) ≤
            gaussianPDFReal 0 1 z * Real.exp (-(3 * U ^ 2 / 8)) := by
          rw [scaled_pdf]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hb])) hp
        have hh := mul_le_mul hφ (noise_bound hU (2 * z)) (noise_nonneg _ _) (by positivity)
        linarith only [hh]
      · rw [noise, ite_eq_right hz, mul_zero, mul_zero]
        positivity
    _ = _ := by rw [integral_const_mul, Dyadic.power_two, mul_one]

/-- For a freely chosen control cutoff the discarded risk is at most an
exponential in the noise radius plus a multiple of the control energy. -/
theorem integrated_exp (hw : ∀ i < n, 0 < w i) (hs : MonotoneOn s (Set.Iio n))
    (hU : 0 ≤ U) (hA : 0 < A) (hD : U ≤ D) (hx : Separated n p x (U + A)) :
    fullRisk n w s - retainedRisk n p D w s ≤
      32 * Real.exp (-(3 * U ^ 2 / 8)) * (∑ i ∈ range n, w i) +
        (2 * U / A) ^ 2 * energy n w x s := by
  apply (integrated hw hs hU hD hx).2.trans
  rw [mul_comm (32 * _), energy, mul_sum]
  refine add_le_add (mul_le_mul_of_nonneg_left (noiseTail_exp hU)
    (sum_nonneg fun i hi ↦ (hw i (mem_range.mp hi)).le)) ?_
  refine sum_le_sum fun i hi ↦ ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (hw i (mem_range.mp hi)).le
  unfold move
  split_ifs with h
  · have hb : A ^ 2 ≤ (s i - x i) ^ 2 := by simpa using pow_le_pow_left₀ hA.le h.le 2
    exact (show (2 * U) ^ 2 = (2 * U / A) ^ 2 * A ^ 2 by field_simp).le.trans
      (mul_le_mul_of_nonneg_left hb (sq_nonneg _))
  · positivity

/-- Infimum including the first-stage price and optimal full Gaussian decoding. -/
def fullValue (n : ℕ) (c : ℝ) (w x : ℕ → ℝ) (S : Set (ℕ → ℝ)) : ℝ :=
  sInf ((fun s ↦ c * energy n w x s + fullRisk n w s) '' S)

/-- Corresponding infimum after clipping and shortening the increments. -/
def retainedValue (n p : ℕ) (D c : ℝ) (w x : ℕ → ℝ) (S : Set (ℕ → ℝ)) : ℝ :=
  sInf ((fun s ↦ c * energy n w x s + retainedRisk n p D w s) '' S)

variable {S : Set (ℕ → ℝ)} {c : ℝ}

/-- Passage to infima needs no minimizer and does not require bounded alphabets. -/
theorem compare_witnesses (hw : ∀ i < n, 0 < w i) (hS : S.Nonempty)
    (hs : ∀ s ∈ S, MonotoneOn s (Set.Iio n)) (hc : 0 < c)
    {K E : ℝ} (hK : 0 ≤ K)
    (h : ∀ s ∈ S, ∃ t ∈ S, c * energy n w x t + fullRisk n w t ≤
      c * energy n w x s + retainedRisk n p D w s + (E + K * energy n w x s)) :
    0 ≤ fullValue n c w x S - retainedValue n p D c w x S ∧
      fullValue n c w x S - retainedValue n p D c w x S ≤
        E + K / c * retainedValue n p D c w x S := by
  let F (s : ℕ → ℝ) := c * energy n w x s + fullRisk n w s
  let R (s : ℕ → ℝ) := c * energy n w x s + retainedRisk n p D w s
  have hr (s : ℕ → ℝ) (hh : s ∈ S) : 0 ≤ R s :=
    add_nonneg (mul_nonneg hc.le (energy_nonneg hw x s)) (retainedRisk_nonneg hw (hs s hh))
  have hl (s : ℕ → ℝ) (hh : s ∈ S) : R s ≤ F s := by
    refine add_le_add le_rfl ?_
    rw [← (full_integral hw s).2]
    exact integral_mono (integrable_retained hw (hs s hh) p D) (full_integral hw s).1
      fun y ↦ retained_le (obs_pos hw s y) (hs s hh)
  have br : BddBelow (R '' S) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨s, hh, rfl⟩
    exact hr s hh
  have bf : BddBelow (F '' S) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨s, hh, rfl⟩
    exact (hr s hh).trans (hl s hh)
  have hK' := div_nonneg hK hc.le
  have hk : 0 < 1 + K / c := by positivity
  have hi : sInf (R '' S) ≤ sInf (F '' S) := by
    refine le_csInf (hS.image F) ?_
    rintro _ ⟨s, hh, rfl⟩
    exact (csInf_le br (Set.mem_image_of_mem R hh)).trans (hl s hh)
  refine ⟨sub_nonneg.mpr hi, ?_⟩
  have hx : (sInf (F '' S) - E) / (1 + K / c) ≤ sInf (R '' S) := by
    refine le_csInf (hS.image R) ?_
    rintro _ ⟨s, hh, rfl⟩
    apply (div_le_iff₀ hk).mpr
    obtain ⟨t, ht, hcost⟩ := h s hh
    have hi' : sInf (F '' S) ≤ F t := csInf_le bf (Set.mem_image_of_mem F ht)
    have he : K / c * (c * energy n w x s) = K * energy n w x s := by field_simp
    have hd := mul_nonneg hK' (retainedRisk_nonneg (p := p) (D := D) hw (hs s hh))
    dsimp only [F, R] at hi' ⊢
    linarith only [hi', he, hd, hcost]
  change sInf (F '' S) - sInf (R '' S) ≤ E + K / c * sInf (R '' S)
  linarith only [(div_le_iff₀ hk).mp hx]

/-- Special case of the comparison using the same ordered list at both costs. -/
theorem compare_infima (hw : ∀ i < n, 0 < w i) (hS : S.Nonempty)
    (hs : ∀ s ∈ S, MonotoneOn s (Set.Iio n)) (hc : 0 < c)
    {K E : ℝ} (hK : 0 ≤ K)
    (h : ∀ s ∈ S, fullRisk n w s - retainedRisk n p D w s ≤ E + K * energy n w x s) :
    0 ≤ fullValue n c w x S - retainedValue n p D c w x S ∧
      fullValue n c w x S - retainedValue n p D c w x S ≤
        E + K / c * retainedValue n p D c w x S := by
  refine compare_witnesses hw hS hs hc hK fun s hh ↦ ⟨s, hh, ?_⟩
  linarith only [h s hh]

/-- Uniform rational truncation error at the optimal value of any nonempty family
of ordered lists. This holds even if the infimum is not attained. -/
theorem value_fourth (hw : ∀ i < n, 0 < w i) (hS : S.Nonempty)
    (hs : ∀ s ∈ S, MonotoneOn s (Set.Iio n)) (hc : 0 < c)
    (hU : 0 < U) (hD : U ≤ D) (hx : Separated n p x (U + 2 * U ^ 2)) :
    0 ≤ fullValue n c w x S - retainedValue n p D c w x S ∧
      U ^ 2 * (fullValue n c w x S - retainedValue n p D c w x S) ≤
        12 * (∑ i ∈ range n, w i) + retainedValue n p D c w x S / c := by
  have hi : ∀ s ∈ S, fullRisk n w s - retainedRisk n p D w s ≤
      12 * (∑ i ∈ range n, w i) / U ^ 2 + 1 / U ^ 2 * energy n w x s := by
    intro s hh
    rw [one_div, inv_mul_eq_div, ← add_div, le_div_iff₀ (by positivity), mul_comm]
    exact integrated_fourth hw (hs s hh) hU.le hD hx
  obtain ⟨hl, hh⟩ := compare_infima hw hS hs hc (by positivity) hi
  refine ⟨hl, (mul_le_mul_of_nonneg_left hh (sq_nonneg U)).trans_eq ?_⟩
  field_simp

/-- Exponential version with independent noise and control cutoffs. With bounded
mass and values it allows a slowly increasing noise radius and nearly inverse-square
error in the control radius. -/
theorem value_exp (hw : ∀ i < n, 0 < w i) (hS : S.Nonempty)
    (hs : ∀ s ∈ S, MonotoneOn s (Set.Iio n)) (hc : 0 < c)
    (hU : 0 ≤ U) (hA : 0 < A) (hD : U ≤ D) (hx : Separated n p x (U + A)) :
    0 ≤ fullValue n c w x S - retainedValue n p D c w x S ∧
      fullValue n c w x S - retainedValue n p D c w x S ≤
        32 * Real.exp (-(3 * U ^ 2 / 8)) * (∑ i ∈ range n, w i) +
        (2 * U / A) ^ 2 / c * retainedValue n p D c w x S :=
  compare_infima hw hS hs hc (sq_nonneg _) fun s hh ↦
    integrated_exp hw (hs s hh) hU hA hD hx

theorem retainedValue_nonneg (hw : ∀ i < n, 0 < w i) (hS : S.Nonempty)
    (hs : ∀ s ∈ S, MonotoneOn s (Set.Iio n)) (hc : 0 ≤ c) :
    0 ≤ retainedValue n p D c w x S := by
  refine le_csInf (hS.image _) ?_
  rintro _ ⟨s, hh, rfl⟩
  exact add_nonneg (mul_nonneg hc (energy_nonneg hw x s)) (retainedRisk_nonneg hw (hs s hh))

/-- A logarithm over a squared physical window width. The hypothesis on the
observation cutoff needs only a constant times the square root of the logarithm.
No relation between p and n beyond the spacing assumption is necessary. -/
theorem value_rate {B z : ℝ} (hw : ∀ i < n, 0 < w i) (hS : S.Nonempty)
    (hs : ∀ s ∈ S, MonotoneOn s (Set.Iio n)) (hc : 0 < c)
    (hd : 0 < d) (hx : ∀ i j, i ≤ j → j < n → (j - i : ℕ) * d ≤ x j - x i)
    (hz : 1 ≤ z) (hB : 5 * z ≤ B) (hb : B = Real.exp (z ^ 2 / 4))
    (hp : B ≤ p * d) (hD : 6 * z / 5 ≤ D) :
    0 ≤ fullValue n c w x S - retainedValue n p D c w x S ∧
      fullValue n c w x S - retainedValue n p D c w x S ≤
        (128 * (∑ i ∈ range n, w i) + 400 * retainedValue n p D c w x S / c) *
          Real.log B / B ^ 2 := by
  have hb' : 0 < B := by linarith
  have hsep : Separated n p x (6 * z / 5 + B / 4) :=
    separated_of_spacing hd hx (by linarith only [hB, hp, hz])
  obtain ⟨hl, hh⟩ := value_exp hw hS hs hc (by linarith : 0 ≤ 6 * z / 5)
    (by positivity : 0 < B / 4) hD hsep
  have h₁ : 32 * Real.exp (-(3 * (6 * z / 5) ^ 2 / 8)) ≤ 32 * z ^ 2 / B ^ 2 := by
    calc
      _ ≤ 32 * Real.exp (-(z ^ 2 / 2)) := by
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (by linarith only [sq_nonneg z])) (by norm_num)
      _ = 32 / B ^ 2 := by
        rw [Real.exp_neg, hb, sq (Real.exp _), ← Real.exp_add,
          show z ^ 2 / 4 + z ^ 2 / 4 = z ^ 2 / 2 by ring, div_eq_mul_inv (32 : ℝ)]
      _ ≤ _ := div_le_div_of_nonneg_right
        (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hz)) (sq_nonneg _)
  have h₂ : (2 * (6 * z / 5) / (B / 4)) ^ 2 ≤ 100 * z ^ 2 / B ^ 2 := by
    field_simp
    linarith only [sq_nonneg z]
  have hW : 0 ≤ ∑ i ∈ range n, w i := sum_nonneg fun i hi ↦ (hw i (mem_range.mp hi)).le
  have hJ : 0 ≤ retainedValue n p D c w x S := retainedValue_nonneg hw hS hs hc.le
  refine ⟨hl, hh.trans ((add_le_add (mul_le_mul_of_nonneg_right h₁ hW)
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h₂ hc.le) hJ)).trans_eq ?_)⟩
  rw [show Real.log B = z ^ 2 / 4 by rw [hb, Real.log_exp]]
  ring

private theorem quadratic_term (hU : 0 ≤ U) (w v b : ℝ) :
    let F (y : ℝ) := w * gaussianPDFReal 0 1 (y - v) *
      (noise U (y - v) + b * ((y - v) ^ 2 + U))
    Integrable F volume ∧ (∫ y, F y) = w * (noiseTail U + b * (1 + U)) := by
  let f (z : ℝ) := gaussianPDFReal 0 1 z * noise U z +
    b * (gaussianPDFReal 0 1 z * z ^ 2 + gaussianPDFReal 0 1 z * U)
  have hc := (integrable_gaussianPDFReal 0 1).mul_const U
  have hb : Integrable (fun z ↦ b * (gaussianPDFReal 0 1 z * z ^ 2 +
      gaussianPDFReal 0 1 z * U)) volume := ((Dyadic.power_int 2).add hc).const_mul b
  have hi : Integrable f volume := (noise_int hU).add hb
  have h (y : ℝ) : w * gaussianPDFReal 0 1 (y - v) *
      (noise U (y - v) + b * ((y - v) ^ 2 + U)) = w * f (y - v) := by
    unfold f
    ring
  dsimp only
  simp_rw [h]
  refine ⟨(hi.comp_sub_right v).const_mul w, ?_⟩
  rw [integral_const_mul, integral_sub_right_eq_self]
  unfold f
  rw [integral_add (noise_int hU) hb, integral_const_mul,
    integral_add (Dyadic.power_int 2) hc, Dyadic.power_two, integral_mul_const,
    integral_gaussianPDFReal_eq_one _ one_ne_zero, one_mul]
  rfl

/-- Testing a constant decoder on an arbitrary contiguous block needs no signal order. -/
theorem scatter_le_test (hm : ∀ i < n, 0 < m i) (hn : a < n) (s : ℕ → ℝ) (z : ℝ) :
    scatter m s a n ≤ ∑ i ∈ Ico a n, m i * (s i - z) ^ 2 := by
  have hp : 0 < ∑ i ∈ Ico a n, m i :=
    sum_pos (fun i hi ↦ hm i (mem_Ico.mp hi).2) ⟨a, mem_Ico.mpr ⟨le_rfl, hn⟩⟩
  have he : ∑ i ∈ Ico a n, m i * (s i - z) ^ 2 =
      (∑ i ∈ Ico a n, m i * s i ^ 2) - 2 * (∑ i ∈ Ico a n, m i * s i) * z +
        (∑ i ∈ Ico a n, m i) * z ^ 2 := by
    simp only [sum_mul, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  rw [he, scatter]
  have hh := sq_nonneg ((∑ i ∈ Ico a n, m i * s i) - (∑ i ∈ Ico a n, m i) * z)
  field_simp
  nlinarith only [hh]

/-- A new (possibly unordered) list may replace the exceptional atoms. The
centroid is fitted to the old block. Old residuals at replaced atoms can simply
be dropped even if their indices are interior to the block. -/
theorem replacement_pointwise {t : ℕ → ℝ} (hw : ∀ i < n, 0 < w i)
    (hs : MonotoneOn s (Set.Iio n)) (hU : 0 ≤ U) (hD : U ≤ D)
    (bad : ℕ → Prop) [DecidablePred bad] (ht : ∀ i < n, ¬ bad i → t i = s i)
    (hbad : ∀ i j, i + p ≤ j → j < n → |y - s i| ≤ U → |y - s j| ≤ U → bad i ∨ bad j) :
    scatter (observation w t y) t 0 n - retained n p D y (observation w s y) s ≤
      ∑ i ∈ range n, observation w t y i * (noise U (y - t i) +
        (if bad i then 1 + U else 0) * ((y - t i) ^ 2 + U)) := by
  by_cases hn : n = 0
  · simp [hn, scatter, retained]
  let P (i : ℕ) := |y - s i| ≤ U ∧ ¬ bad i
  have hP (i j : ℕ) (hij : i + p ≤ j) (hj : j < n) (hi : P i) (hj' : P j) : False :=
    (hbad i j hij hj hi.1 hj'.1).elim hi.2 hj'.2
  obtain ⟨C, g, hC, hg, hcov, hfit⟩ :=
    covering_block (y := y) (obs_pos hw s y) hs hU hD P hP
  let q (i : ℕ) := (if bad i then 1 + U else 0) * ((y - t i) ^ 2 + U)
  let f (i : ℕ) := observation w t y i * (noise U (y - t i) + q i)
  let r (i : ℕ) := observation w s y i * (s i - g) ^ 2
  have hq (i : ℕ) : 0 ≤ q i := by unfold q; split_ifs <;> positivity
  have hm := obs_pos hw t y
  have hfull := scatter_le_test hm (Nat.pos_of_ne_zero hn) t g
  rw [Nat.Ico_zero_eq_range] at hfull
  refine sub_le_iff_le_add.mpr (hfull.trans ?_)
  calc
    _ ≤ ∑ i ∈ range n, (f i + if i ∈ C then r i else 0) := by
      refine sum_le_sum fun i hi ↦ ?_
      have hin := mem_range.mp hi
      by_cases h : ¬ bad i ∧ i ∈ C
      · rw [ite_eq_left h.2]
        refine le_add_of_nonneg_of_le (mul_nonneg (hm i hin).le
          (add_nonneg (noise_nonneg _ _) (hq i))) ?_
        unfold r observation
        rw [ht i hin h.1]
      · have hr : 0 ≤ r i := mul_nonneg (obs_pos hw s y i hin).le (sq_nonneg _)
        have hr' : 0 ≤ if i ∈ C then r i else 0 := by split_ifs <;> positivity
        refine le_add_of_le_of_nonneg ?_ hr'
        refine mul_le_mul_of_nonneg_left (outside_loss hg (hq i) ?_) (hm i hin).le
        intro ht'
        have hb : bad i := by
          by_contra hb
          rw [ht i hin hb] at ht'
          exact h ⟨hb, hcov i hin ht' ⟨ht', hb⟩⟩
        unfold q
        rw [ite_eq_left hb]
        calc
          _ ≤ (1 + U) * (|y - t i| ^ 2 + U) := by
            linarith only [mul_nonneg hU (sq_nonneg (|y - t i| - 1))]
          _ = _ := by rw [sq_abs]
    _ ≤ _ := by
      have he : (range n).filter (fun i ↦ i ∈ C) = C := by
        ext i
        rw [mem_filter]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hC h, h⟩⟩
      rw [sum_add_distrib, ← sum_filter, he]
      exact add_le_add le_rfl hfit

/-- The comparison remains valid when replacing every exceptional signal by
an arbitrary new level before full Gaussian decoding. -/
theorem replacement_integral {t : ℕ → ℝ} (hw : ∀ i < n, 0 < w i)
    (hs : MonotoneOn s (Set.Iio n)) (hU : 0 ≤ U) (hD : U ≤ D)
    (bad : ℕ → Prop) [DecidablePred bad] (ht : ∀ i < n, ¬ bad i → t i = s i)
    (hbad : ∀ y i j, i + p ≤ j → j < n → |y - s i| ≤ U → |y - s j| ≤ U → bad i ∨ bad j) :
    fullRisk n w t - retainedRisk n p D w s ≤
      32 * Real.exp (-(3 * U ^ 2 / 8)) * (∑ i ∈ range n, w i) +
        (1 + U) ^ 2 * ∑ i ∈ (range n).filter bad, w i := by
  let b (i : ℕ) := if bad i then 1 + U else 0
  let q (y : ℝ) (i : ℕ) := b i * ((y - t i) ^ 2 + U)
  let F (i : ℕ) (y : ℝ) := observation w t y i * (noise U (y - t i) + q y i)
  have hh (y : ℝ) : scatter (observation w t y) t 0 n -
      retained n p D y (observation w s y) s ≤ ∑ i ∈ range n, F i y :=
    replacement_pointwise hw hs hU hD bad ht (hbad y)
  have hf (i : ℕ) (_ : i ∈ range n) : Integrable (F i) volume :=
    (quadratic_term hU (w i) (t i) (b i)).1
  obtain ⟨hi, he⟩ := full_integral hw t
  have hr := integrable_retained hw hs p D
  rw [← he, retainedRisk, ← integral_sub hi hr]
  calc
    _ ≤ ∫ y, ∑ i ∈ range n, F i y :=
      integral_mono (hi.sub hr) (integrable_finsetSum _ hf) hh
    _ = noiseTail U * (∑ i ∈ range n, w i) +
        (1 + U) ^ 2 * ∑ i ∈ (range n).filter bad, w i := by
      rw [integral_finsetSum _ hf, sum_filter, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      refine (quadratic_term hU (w i) (t i) (b i)).2.trans ?_
      unfold b
      split_ifs <;> ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (noiseTail_exp hU)
      (sum_nonneg fun i hi' ↦ (hw i (mem_range.mp hi')).le)) le_rfl

/-- A fixed exceptional subset meeting every pair p indices apart pays only its
prior mass times (1+U)². No signal range or control-energy bound is needed. -/
theorem integrated_subset (hw : ∀ i < n, 0 < w i) (hs : MonotoneOn s (Set.Iio n))
    (hU : 0 ≤ U) (hD : U ≤ D) (bad : ℕ → Prop) [DecidablePred bad]
    (hbad : ∀ i j, i + p ≤ j → j < n → bad i ∨ bad j) :
    fullRisk n w s - retainedRisk n p D w s ≤
      32 * Real.exp (-(3 * U ^ 2 / 8)) * (∑ i ∈ range n, w i) +
        (1 + U) ^ 2 * ∑ i ∈ (range n).filter bad, w i :=
  replacement_integral hw hs hU hD bad (fun _ _ _ ↦ rfl)
    (fun _ i j hij hj _ _ ↦ hbad i j hij hj)

/-- A centered source window. Endpoints of the open core are charged to the
source tail, allowing exactly R = p d / 2 on a grid of spacing d. -/
theorem integrated_source {R : ℝ} (hw : ∀ i < n, 0 < w i) (hs : MonotoneOn s (Set.Iio n))
    (hU : 0 ≤ U) (hD : U ≤ D) (hx : ∀ i j, i + p ≤ j → j < n → 2 * R ≤ x j - x i) :
    fullRisk n w s - retainedRisk n p D w s ≤
      32 * Real.exp (-(3 * U ^ 2 / 8)) * (∑ i ∈ range n, w i) +
        (1 + U) ^ 2 * ∑ i ∈ (range n).filter (fun i ↦ R ≤ |x i|), w i := by
  refine integrated_subset hw hs hU hD (fun i ↦ R ≤ |x i|) ?_
  intro i j hij hj
  by_contra! h
  linarith only [hx i j hij hj, (abs_lt.mp h.1).1, (abs_lt.mp h.2).2]

/-- At the level of infima, the uniform source-tail estimate is independent of
the positive price c, including prices varying with the grid. -/
theorem value_source {R : ℝ} (hw : ∀ i < n, 0 < w i) (hS : S.Nonempty)
    (hs : ∀ s ∈ S, MonotoneOn s (Set.Iio n)) (hc : 0 < c)
    (hU : 0 ≤ U) (hD : U ≤ D) (hx : ∀ i j, i + p ≤ j → j < n → 2 * R ≤ x j - x i) :
    0 ≤ fullValue n c w x S - retainedValue n p D c w x S ∧
      fullValue n c w x S - retainedValue n p D c w x S ≤
        32 * Real.exp (-(3 * U ^ 2 / 8)) * (∑ i ∈ range n, w i) +
          (1 + U) ^ 2 * ∑ i ∈ (range n).filter (fun i ↦ R ≤ |x i|), w i := by
  let E := 32 * Real.exp (-(3 * U ^ 2 / 8)) * (∑ i ∈ range n, w i) +
    (1 + U) ^ 2 * ∑ i ∈ (range n).filter (fun i ↦ R ≤ |x i|), w i
  have h (s : ℕ → ℝ) (hh : s ∈ S) :
      fullRisk n w s - retainedRisk n p D w s ≤ E + 0 * energy n w x s := by
    rw [zero_mul, add_zero]
    exact integrated_source hw (hs s hh) hU hD hx
  simpa only [zero_div, zero_mul, add_zero] using compare_infima hw hS hs hc le_rfl h

open Filter
open scoped Topology

/-- Uniform consistency of the retained values. The observation cutoff and
physical window width tend to infinity independently. The alphabets, ordered
families, spacings, costs and even the number of source atoms may vary. Only
the displayed joint mass and value bound is needed. -/
theorem value_tendsto {ι : Type*} {l : Filter ι} (n p : ι → ℕ) (D d c : ι → ℝ)
    (w x : ι → ℕ → ℝ) (S : ι → Set (ℕ → ℝ)) {C : ℝ}
    (hw : ∀ r, ∀ i < n r, 0 < w r i) (hS : ∀ r, (S r).Nonempty)
    (hs : ∀ r, ∀ s ∈ S r, MonotoneOn s (Set.Iio (n r)))
    (hc : ∀ r, 0 < c r) (hd : ∀ r, 0 < d r)
    (hx : ∀ r i j, i ≤ j → j < n r → (j - i : ℕ) * d r ≤ x r j - x r i)
    (hC : ∀ᶠ r in l, 12 * (∑ i ∈ range (n r), w r i) +
      retainedValue (n r) (p r) (D r) (c r) (w r) (x r) (S r) / c r ≤ C)
    (hD : Tendsto D l atTop) (hp : Tendsto (fun r ↦ p r * d r) l atTop) :
    Tendsto (fun r ↦ fullValue (n r) (c r) (w r) (x r) (S r) -
      retainedValue (n r) (p r) (D r) (c r) (w r) (x r) (S r)) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let U := max 1 ((C + 1) / ε)
  have h₁ : 1 ≤ U := le_max_left _ _
  have hU : 0 < U := zero_lt_one.trans_le h₁
  have ht : C < U ^ 2 * ε := by
    have hh := (div_le_iff₀ hε).mp (show (C + 1) / ε ≤ U from le_max_right _ _)
    have hu : U ≤ U ^ 2 := by rw [sq]; exact le_mul_of_one_le_right hU.le h₁
    exact (show C < C + 1 by linarith).trans_le (hh.trans (mul_le_mul_of_nonneg_right hu hε.le))
  filter_upwards [hC, hD.eventually (eventually_ge_atTop U),
    hp.eventually (eventually_gt_atTop (2 * (U + 2 * U ^ 2)))] with r hbound hcut hwidth
  have hsep : Separated (n r) (p r) (x r) (U + 2 * U ^ 2) :=
    separated_of_spacing (hd r) (hx r) hwidth
  obtain ⟨hl, hh⟩ := value_fourth (hw r) (hS r) (hs r) (hc r) hU hcut hsep
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hl]
  exact (mul_lt_mul_iff_right₀ (sq_pos_of_pos hU)).mp ((hh.trans hbound).trans_lt ht)

/-- Restricting the observation radius alone, keeping every interval length. -/
theorem range_bound (hw : ∀ i < n, 0 < w i) (hs : MonotoneOn s (Set.Iio n))
    (hD : 0 ≤ D) :
    fullRisk n w s - retainedRisk n n D w s ≤
      32 * Real.exp (-(3 * D ^ 2 / 8)) * (∑ i ∈ range n, w i) := by
  simpa using integrated_subset (p := n) hw hs hD le_rfl (fun _ ↦ False)
    (fun _ _ hij hj ↦ by omega)

/-- A single omitted interval gives a lower bound for the full pointwise loss
from truncation, regardless of the observation radius. -/
theorem omitted_pair {i j : ℕ} (hm : ∀ k < n, 0 < m k) (hs : MonotoneOn s (Set.Iio n))
    (hij : i < j) (hj : j < n) (hlen : i + p ≤ j) :
    increment m s i j ≤ scatter m s 0 n - retained n p D y m s := by
  let c (k l : ℕ) := if l < k + p ∧ |y - s k| ≤ D ∧ |y - s l| ≤ D
    then increment m s k l else 0
  have hc (l : ℕ) (hl : l ∈ range n) (k : ℕ) (hk : k ∈ range l) :
      0 ≤ increment m s k l - c k l := by
    refine sub_nonneg.mpr ?_
    unfold c
    split_ifs
    · exact le_rfl
    · exact increment_nonneg hm hs (mem_range.mp hk) (mem_range.mp hl)
  rw [← sum_increment hm]
  change _ ≤ (∑ l ∈ range n, ∑ k ∈ range l, increment m s k l) -
    ∑ l ∈ range n, ∑ k ∈ range l, c k l
  calc
    _ = increment m s i j - c i j := by simp [c, not_lt.mpr hlen]
    _ ≤ ∑ k ∈ range j, (increment m s k j - c k j) :=
      single_le_sum (hc j (mem_range.mpr hj)) (mem_range.mpr hij)
    _ ≤ ∑ l ∈ range n, ∑ k ∈ range l, (increment m s k l - c k l) :=
      single_le_sum (fun l hl ↦ sum_nonneg (hc l hl)) (mem_range.mpr hj)
    _ = _ := by simp_rw [sum_sub_distrib]

/-- Integrating one missing increment on a compact observation interval
gives a lower bound for the entire discrepancy. -/
theorem omitted_single {i j : ℕ} {a b K : ℝ} (hw : ∀ k < n, 0 < w k)
    (hs : MonotoneOn s (Set.Iio n)) (hij : i < j) (hj : j < n) (hlen : i + p ≤ j)
    (hab : a ≤ b) (hl : ∀ y ∈ Set.Icc a b, K ≤ increment (observation w s y) s i j) :
    (b - a) * K ≤ fullRisk n w s - retainedRisk n p D w s := by
  let F (y : ℝ) := scatter (observation w s y) s 0 n - retained n p D y (observation w s y) s
  obtain ⟨hi, he⟩ := full_integral hw s
  have hr := integrable_retained hw hs p D
  have hf : Integrable F volume := hi.sub hr
  rw [← he, retainedRisk, ← integral_sub hi hr]
  calc
    _ = ∫ _y in a..b, K := by rw [intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ ∫ y in a..b, F y :=
      intervalIntegral.integral_mono_on hab intervalIntegrable_const hf.intervalIntegrable
        fun y hy ↦ (hl y hy).trans (omitted_pair (obs_pos hw s y) hs hij hj hlen)
    _ ≤ _ := by
      rw [intervalIntegral.integral_of_le hab]
      refine setIntegral_le_integral hf (ae_of_all _ fun y ↦ ?_)
      exact sub_nonneg.mpr (retained_le (obs_pos hw s y) hs)

end

end Frontier.Benchmark.Truncation
