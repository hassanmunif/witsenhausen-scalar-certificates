/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import control_lean.Witsenhausen.Model

/-!
# Gaussian moment formulas for the upper benchmark

All locations, levels and slopes are real. Positive-half-line cells start at
the listed cuts. The final cell extends to infinity. The first-stage formula
is the correction to the uncontrolled second moment, before scaling by 1/25.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Witsenhausen Finset

namespace Frontier.Benchmark.Upper

noncomputable section

/-- Gaussian distribution function at a real argument. -/
def cdf (z : ℝ) : ℝ := ∫ t in Set.Iic z, gaussianPDFReal 0 1 t

/-- A cell with its left endpoint removed, including the final unbounded tail. -/
def cell (n : ℕ) (x : ℕ → ℝ) (i : ℕ) : Set ℝ :=
  if i + 1 < n then Set.Ioc (x i) (x (i + 1)) else Set.Ioi (x i)

/-- Probability of the source cell under the Gaussian law of variance 25. -/
def mass (n : ℕ) (x : ℕ → ℝ) (i : ℕ) : ℝ :=
  (if i + 1 < n then cdf (x (i + 1) / 5) else 1) - cdf (x i / 5)

/-- Integral of the change in squared control cost from transmitting zero. -/
def control (n : ℕ) (x s : ℕ → ℝ) (i : ℕ) : ℝ :=
  (s i) ^ 2 * mass n x i - 10 * s i * (gaussianPDFReal 0 1 (x i / 5) -
    if i + 1 < n then gaussianPDFReal 0 1 (x (i + 1) / 5) else 0)

/-- Conditional loss on one decoder interval. On this interval the decoder
has slope `v j` and its affine formula extends to `u j` at the left endpoint `y j`. -/
def piece (m : ℕ) (y u v : ℕ → ℝ) (s : ℝ) (j : ℕ) : ℝ :=
  let a := y j - s
  let b := y (j + 1) - s
  let r := s - u j + v j * a
  (r ^ 2 + (v j) ^ 2) * ((if j + 1 < m then cdf b else 1) - cdf a) +
    v j * (v j * a - 2 * r) * gaussianPDFReal 0 1 a -
    (if j + 1 < m then v j * (v j * b - 2 * r) * gaussianPDFReal 0 1 b else 0)

theorem cdf_eq (z : ℝ) : cdf z = 1 - stdNormalTail z := by
  have he := integral_add_compl (s := Set.Iic z) measurableSet_Iic
    (integrable_gaussianPDFReal 0 1)
  rw [Set.compl_Iic, integral_gaussianPDFReal_eq_one 0 one_ne_zero] at he
  exact eq_sub_of_add_eq he

variable {n m i j : ℕ} {x y : ℕ → ℝ}

theorem mass_eq (hx : MonotoneOn x (Set.Iio n)) (hi : i < n) :
    mass n x i = ∫ _ in cell n x i, (1 : ℝ) ∂stateMeasure 5 := by
  unfold mass cell stateMeasure
  by_cases h : i + 1 < n
  · have h' := hx (Set.mem_Iio.mpr hi) (Set.mem_Iio.mpr h) (Nat.le_succ i)
    rw [ite_eq_left h, ite_eq_left h, cdf_eq, cdf_eq,
      integral_Ioc_one_gaussianReal_zero (by norm_num : (0 : ℝ) < 5) h']
    ring
  · rw [ite_eq_right h, ite_eq_right h, cdf_eq,
      integral_Ioi_one_gaussianReal_zero (by norm_num : (0 : ℝ) < 5)]
    ring

theorem mass_nonneg (hx : MonotoneOn x (Set.Iio n)) (hi : i < n) : 0 ≤ mass n x i := by
  rw [mass_eq hx hi]
  exact integral_nonneg fun _ ↦ zero_le_one

theorem piece_eq (hy : MonotoneOn y (Set.Iio m)) (hj : j < m) (u v : ℕ → ℝ) (s : ℝ) :
    piece m y u v s j = ∫ z in cell m (fun k ↦ y k - s) j,
      (-v j * z + (s - u j + v j * (y j - s))) ^ 2 ∂gaussianReal 0 1 := by
  let r := s - u j + v j * (y j - s)
  unfold piece cell
  by_cases h : j + 1 < m
  · have he := integral_Ioc_affine_sq_gaussianReal_zero (by norm_num : (0 : ℝ) < 1)
      (sub_le_sub (hy (Set.mem_Iio.mpr hj) (Set.mem_Iio.mpr h) (Nat.le_succ j)) (le_refl s))
      (-v j) r
    norm_num [r] at he
    simp only [ite_eq_left h, cdf_eq, neg_mul]
    rw [he]
    ring
  · have he := integral_Ioi_affine_sq_gaussianReal_zero (by norm_num : (0 : ℝ) < 1)
      (y j - s) (-v j) r
    norm_num [r] at he
    simp only [ite_eq_right h, cdf_eq, neg_mul]
    rw [he]
    ring

theorem piece_nonneg (hy : MonotoneOn y (Set.Iio m)) (hj : j < m) (u v : ℕ → ℝ) (s : ℝ) :
    0 ≤ piece m y u v s j := by
  rw [piece_eq hy hj]
  exact integral_nonneg fun _ ↦ sq_nonneg _

end

end Frontier.Benchmark.Upper
