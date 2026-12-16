/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.BenchmarkExp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Certified Gaussian distribution function by a positive polynomial

Multiplying a finite odd polynomial by the density gives a primitive whose
derivative is at most the density. Its nonnegative error from zero increases
on the positive axis. A single endpoint calculation bounds this error.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set

namespace Frontier.Benchmark.Cdf

/-- Real integral of the standard normal density on the left half-line. -/
noncomputable def value (x : ℝ) : ℝ := ∫ y in Iic x, gaussianPDFReal 0 1 y

theorem density_neg (x : ℝ) : gaussianPDFReal 0 1 (-x) = gaussianPDFReal 0 1 x := by
  simp only [gaussianPDFReal, sub_zero, neg_sq]

theorem value_neg (x : ℝ) : value (-x) = 1 - value x := by
  have hi := integrable_gaussianPDFReal 0 1
  have h := intervalIntegral.integral_Iic_add_Ioi (b := x) hi.integrableOn hi.integrableOn
  rw [integral_gaussianPDFReal_eq_one 0 one_ne_zero] at h
  unfold value
  rw [← integral_comp_neg_Ioi]
  simp only [density_neg]
  linarith

@[simp] theorem value_zero : value 0 = 1 / 2 := by
  have h := value_neg 0
  rw [neg_zero] at h
  linarith

theorem value_le_one (x : ℝ) : value x ≤ 1 := by
  unfold value
  refine le_trans (setIntegral_le_integral (integrable_gaussianPDFReal 0 1)
    (ae_of_all _ (gaussianPDFReal_nonneg 0 1))) ?_
  exact (integral_gaussianPDFReal_eq_one 0 one_ne_zero).le

private theorem value_deriv (x : ℝ) : HasDerivAt value (gaussianPDFReal 0 1 x) x := by
  have hi := integrable_gaussianPDFReal 0 1
  have hc : Continuous (gaussianPDFReal 0 1) := by
    unfold gaussianPDFReal
    fun_prop
  have he : value = fun y ↦ value 0 + ∫ z in (0 : ℝ)..y, gaussianPDFReal 0 1 z := by
    funext y
    rw [← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn]
    unfold value
    ring
  rw [he]
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add _

theorem value_mono : Monotone value :=
  monotone_of_hasDerivAt_nonneg value_deriv (gaussianPDFReal_nonneg 0 1)

private theorem density_deriv (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
  convert (((hasDerivAt_pow 2 x).neg.div_const 2).exp.const_mul (√(2 * π))⁻¹) using 1
  norm_num
  ring

/-- Positive nested polynomial. At j=0 its product with x begins x+x³/3+x⁵/15. -/
noncomputable def poly (j : ℕ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n + 1, x => 1 + x ^ 2 / (↑(2 * j + 3 : ℕ) : ℝ) * poly (j + 1) n x

private theorem atom_deriv (j : ℕ) (x : ℝ) :
    HasDerivAt (fun y ↦ gaussianPDFReal 0 1 y * y ^ (2 * j + 1))
      (gaussianPDFReal 0 1 x * (↑(2 * j + 1 : ℕ) : ℝ) * x ^ (2 * j) -
        gaussianPDFReal 0 1 x * x ^ (2 * (j + 1))) x := by
  convert (density_deriv x).mul (hasDerivAt_pow (2 * j + 1) x) using 1
  rw [Nat.add_sub_cancel]
  ring

private theorem poly_deriv (n j : ℕ) (x : ℝ) :
    ∃ u : ℝ, HasDerivAt (fun y ↦ gaussianPDFReal 0 1 y * y ^ (2 * j + 1) * poly j n y) u x ∧
      u ≤ gaussianPDFReal 0 1 x * (↑(2 * j + 1 : ℕ) : ℝ) * x ^ (2 * j) := by
  induction n generalizing j with
  | zero =>
    simp only [poly, mul_one]
    refine ⟨_, atom_deriv j x, sub_le_self _ ?_⟩
    exact mul_nonneg (gaussianPDFReal_nonneg _ _ _)
      (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)
  | succ n ih =>
    obtain ⟨u, hu, hlu⟩ := ih (j + 1)
    have he : (fun y ↦ gaussianPDFReal 0 1 y * y ^ (2 * j + 1) * poly j (n + 1) y) =
        fun y ↦ gaussianPDFReal 0 1 y * y ^ (2 * j + 1) +
          (gaussianPDFReal 0 1 y * y ^ (2 * (j + 1) + 1) * poly (j + 1) n y) /
            (↑(2 * j + 3 : ℕ) : ℝ) := by
      funext y
      rw [poly]
      ring
    rw [he]
    refine ⟨_, (atom_deriv j x).add (hu.div_const _), ?_⟩
    have hdiv : u / (↑(2 * j + 3 : ℕ) : ℝ) ≤
        gaussianPDFReal 0 1 x * x ^ (2 * (j + 1)) := by
      rw [div_le_iff₀ (by positivity : 0 < (↑(2 * j + 3 : ℕ) : ℝ))]
      refine hlu.trans_eq ?_
      push_cast
      ring
    linarith only [hdiv]

/-- No tail series is needed. The remainder is nondecreasing on the whole line. -/
theorem error_mono (n : ℕ) :
    Monotone (fun x ↦ value x - gaussianPDFReal 0 1 x * x * poly 0 n x) := by
  have hd (x : ℝ) : ∃ u : ℝ,
      HasDerivAt (fun y ↦ value y - gaussianPDFReal 0 1 y * y * poly 0 n y) u x ∧ 0 ≤ u := by
    obtain ⟨u, hu, hlu⟩ := poly_deriv n 0 x
    norm_num at hu hlu
    exact ⟨_, (value_deriv x).sub hu, sub_nonneg.mpr hlu⟩
  apply monotone_of_deriv_nonneg
  · intro x
    obtain ⟨_, h, _⟩ := hd x
    exact h.differentiableAt
  · intro x
    obtain ⟨_, h, hu⟩ := hd x
    rw [h.deriv]
    exact hu

/-- Output scale for both functions. -/
def scale : ℕ := 1000000000000000000

/-- Internal scale for repeated squaring. -/
def Q : ℕ := 2 ^ 192

/-- Internal scale for the nested polynomial. -/
def H : ℕ := 2 ^ 96

theorem scale_pos : 0 < (scale : ℝ) := by norm_num [scale]

private theorem down (a : ℕ) {b : ℕ} (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / b := by
  rw [le_div_iff₀ (by positivity : 0 < (b : ℝ))]
  exact_mod_cast Nat.div_mul_le_self a b

private theorem up (a : ℕ) {b : ℕ} (hb : 0 < b) :
    (a : ℝ) / b ≤ ((a / b + 1 : ℕ) : ℝ) := by
  rw [div_le_iff₀ (by positivity : 0 < (b : ℝ)), mul_comm]
  exact_mod_cast (Nat.lt_mul_div_succ a hb).le

/-- One integer recursion suffices for both directed bounds. -/
def nest (n d j : ℕ) : ℕ → ℕ
  | 0 => H
  | k + 1 => H + nest n d (j + 1) k * n ^ 2 / (d ^ 2 * (2 * j + 3))

private theorem nest_spec {d : ℕ} (hd : 0 < d) (n j k : ℕ) :
    (nest n d j k : ℝ) / H ≤ poly j k ((n : ℝ) / d) ∧
      poly j k ((n : ℝ) / d) ≤ (nest n d j k : ℝ) / ((H : ℝ) - 1) := by
  have hH : 0 < (H : ℝ) := by norm_num [H]
  have hH' : 0 < (H : ℝ) - 1 := by norm_num [H]
  induction k generalizing j with
  | zero =>
    rw [poly, nest, div_self hH.ne', le_div_iff₀ hH']
    exact ⟨le_rfl, by linarith⟩
  | succ k ih =>
    let c := ((n : ℝ) / d) ^ 2 / (↑(2 * j + 3 : ℕ) : ℝ)
    let a := nest n d (j + 1) k
    let b := d ^ 2 * (2 * j + 3)
    let m := a * n ^ 2 / b
    have hc : 0 ≤ c := by unfold c; positivity
    have hb : 0 < b := by unfold b; positivity
    have he : (↑(a * n ^ 2 : ℕ) : ℝ) / b = c * a := by
      unfold c b
      push_cast
      rw [← div_mul_div_comm]
      ring
    have hl := down (a * n ^ 2) hb
    have hu := up (a * n ^ 2) hb
    rw [he] at hl
    rw [he, Nat.cast_add, Nat.cast_one] at hu
    obtain ⟨hl', hu'⟩ := ih (j + 1)
    rw [nest, poly, Nat.cast_add]
    change ((H : ℝ) + m) / H ≤ 1 + c * poly (j + 1) k ((n : ℝ) / d) ∧
      1 + c * poly (j + 1) k ((n : ℝ) / d) ≤ ((H : ℝ) + m) / ((H : ℝ) - 1)
    rw [div_le_iff₀ hH, le_div_iff₀ hH']
    change (m : ℝ) ≤ c * a at hl
    change c * a ≤ (m : ℝ) + 1 at hu
    change (a : ℝ) / H ≤ _ at hl'
    change _ ≤ (a : ℝ) / ((H : ℝ) - 1) at hu'
    constructor
    · linarith only [hl, mul_le_mul_of_nonneg_left ((div_le_iff₀ hH).mp hl') hc]
    · linarith only [hu, mul_le_mul_of_nonneg_left ((le_div_iff₀ hH').mp hu') hc]

/-- Lower density numerator before final rounding, in units of scale times Q. -/
def kernelLo (n d : ℕ) : ℕ :=
  398942280401432677 * Dyadic.expLo Q (n ^ 2) (2 * d ^ 2) 72

/-- Upper density numerator before final rounding, in the same units. -/
def kernelHi (n d : ℕ) : ℕ :=
  398942280401432678 * Dyadic.expHi Q (n ^ 2) (2 * d ^ 2) 72

private theorem kernel_spec {d : ℕ} (hd : 0 < d) (n : ℕ) :
    (kernelLo n d : ℝ) / (scale * (Q : ℝ)) ≤ gaussianPDFReal 0 1 ((n : ℝ) / d) ∧
      gaussianPDFReal 0 1 ((n : ℝ) / d) ≤ (kernelHi n d : ℝ) / (scale * (Q : ℝ)) := by
  obtain ⟨hl, hu⟩ := Dyadic.exp_spec (by decide : 0 < Q)
    (show 0 < 2 * d ^ 2 by positivity) (n ^ 2) 72
  have he : -((n : ℝ) / d) ^ 2 / 2 = -(↑(n ^ 2 : ℕ) : ℝ) / ↑(2 * d ^ 2 : ℕ) := by
    push_cast
    ring
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, he]
  have h₁ := mul_le_mul Dyadic.normalizer.1 hl (by positivity) (by positivity)
  have h₂ := mul_le_mul Dyadic.normalizer.2 hu (exp_pos _).le (by positivity)
  rw [div_mul_div_comm] at h₁ h₂
  simpa only [kernelLo, kernelHi, scale, Nat.cast_mul, Nat.cast_ofNat] using And.intro h₁ h₂

/-- Lower numerator of the polynomial approximation to the integral from zero. -/
def areaLo (n d : ℕ) : ℕ := kernelLo n d * n * nest n d 0 123 / (Q * d * H)

/-- Upper numerator of that approximation, before accounting for its truncation. -/
def areaHi (n d : ℕ) : ℕ := kernelHi n d * n * nest n d 0 123 / (Q * d * (H - 1)) + 1

private theorem area_spec {d : ℕ} (hd : 0 < d) (n : ℕ) :
    (areaLo n d : ℝ) / scale ≤ gaussianPDFReal 0 1 ((n : ℝ) / d) *
        ((n : ℝ) / d) * poly 0 123 ((n : ℝ) / d) ∧
      gaussianPDFReal 0 1 ((n : ℝ) / d) * ((n : ℝ) / d) * poly 0 123 ((n : ℝ) / d) ≤
        (areaHi n d : ℝ) / scale := by
  have hq : 0 < Q := by decide
  have hh : 0 < H := by decide
  have hh' : 0 < H - 1 := by decide
  obtain ⟨hl, hu⟩ := kernel_spec hd n
  obtain ⟨pl, pu⟩ := nest_spec hd n 0 123
  have hx : 0 ≤ (n : ℝ) / d := by positivity
  have hp : 0 ≤ poly 0 123 ((n : ℝ) / d) := le_trans (by positivity) pl
  constructor
  · unfold areaLo
    refine le_trans (div_le_div_of_nonneg_right
      (down _ (by positivity)) scale_pos.le) ?_
    refine le_trans ?_ (mul_le_mul (mul_le_mul_of_nonneg_right hl hx) pl (by positivity)
      (mul_nonneg (gaussianPDFReal_nonneg _ _ _) hx))
    push_cast
    exact le_of_eq (by ring)
  · unfold areaHi
    refine le_trans ?_ (div_le_div_of_nonneg_right
      (up _ (by positivity)) scale_pos.le)
    refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_right hu hx) pu hp (by positivity)) ?_
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub (by decide : 1 ≤ H), Nat.cast_one]
    rw [← div_mul_div_comm]
    exact le_of_eq (by ring)

private theorem endpoint : 499999999999999998 ≤ areaLo 10 1 := by decide +kernel

/-- Lower standard normal density numerator, with right tail clipped at ten. -/
def phiLo (n d : ℕ) : ℕ := if n ≤ 10 * d then kernelLo n d / Q else 0

/-- Upper standard normal density numerator, including one unit on the right tail. -/
def phiHi (n d : ℕ) : ℕ := if n ≤ 10 * d then kernelHi n d / Q + 1 else 1

/-- Lower CDF numerator, including a uniform enclosure for arguments larger than ten. -/
def cdfLo (n d : ℕ) : ℕ := if n ≤ 10 * d then scale / 2 + areaLo n d else scale - 2

/-- Upper CDF numerator. Two units cover the error of the polynomial. -/
def cdfHi (n d : ℕ) : ℕ := if n ≤ 10 * d then scale / 2 + areaHi n d + 2 else scale

private theorem endpoint_area :
    1 / 2 - 2 / (scale : ℝ) ≤ gaussianPDFReal 0 1 10 * 10 * poly 0 123 10 := by
  have h := (area_spec (by decide : 0 < 1) 10).1
  norm_num only [Nat.cast_one, Nat.cast_ofNat, div_one] at h
  have h₀ : (499999999999999998 : ℝ) ≤ (areaLo 10 1 : ℝ) := by exact_mod_cast endpoint
  exact le_trans (by norm_num [scale]) ((div_le_div_of_nonneg_right h₀ scale_pos.le).trans h)

/-- The same polynomial gives both bounds at every point of the interval. -/
theorem polynomial_bounds {x : ℝ} (hx : 0 ≤ x) (h10 : x ≤ 10) :
    1 / 2 + gaussianPDFReal 0 1 x * x * poly 0 123 x ≤ value x ∧
      value x ≤ 1 / 2 + gaussianPDFReal 0 1 x * x * poly 0 123 x + 2 / scale := by
  have hl := error_mono 123 hx
  have hu := error_mono 123 h10
  dsimp only at hl hu
  rw [value_zero, mul_zero, zero_mul] at hl
  constructor
  · linarith only [hl]
  · linarith only [hu, endpoint_area, value_le_one 10]

private theorem phi_inner {d : ℕ} (hd : 0 < d) (n : ℕ) :
    ((kernelLo n d / Q : ℕ) : ℝ) / scale ≤ gaussianPDFReal 0 1 ((n : ℝ) / d) ∧
      gaussianPDFReal 0 1 ((n : ℝ) / d) ≤ ((kernelHi n d / Q + 1 : ℕ) : ℝ) / scale := by
  have hq : 0 < Q := by decide
  obtain ⟨hl, hu⟩ := kernel_spec hd n
  constructor
  · refine le_trans (div_le_div_of_nonneg_right (down _ hq) scale_pos.le) ?_
    convert hl using 1
    ring
  · refine le_trans ?_ (div_le_div_of_nonneg_right (up _ hq) scale_pos.le)
    convert hu using 1
    ring

private theorem ten_le {n d : ℕ} (hd : 0 < d) (hn : ¬n ≤ 10 * d) :
    10 ≤ (n : ℝ) / d := by
  rw [le_div_iff₀ (by positivity : 0 < (d : ℝ))]
  exact_mod_cast (lt_of_not_ge hn).le

/-- Directed bounds on the normal density for every nonnegative rational argument. -/
theorem phi_spec {d : ℕ} (hd : 0 < d) (n : ℕ) :
    (phiLo n d : ℝ) / scale ≤ gaussianPDFReal 0 1 ((n : ℝ) / d) ∧
      gaussianPDFReal 0 1 ((n : ℝ) / d) ≤ (phiHi n d : ℝ) / scale := by
  by_cases hn : n ≤ 10 * d
  · simpa only [phiLo, phiHi, ite_eq_left hn] using phi_inner hd n
  · have h10 := ten_le hd hn
    have hc : gaussianPDFReal 0 1 ((n : ℝ) / d) ≤ gaussianPDFReal 0 1 10 := by
      simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Real.exp_le_exp]
      nlinarith only [h10]
    have he := (phi_inner (by decide : 0 < 1) 10).2
    rw [show kernelHi 10 1 / Q + 1 = 1 by decide +kernel] at he
    norm_num only [Nat.cast_one, Nat.cast_ofNat, div_one] at he
    simp only [phiLo, phiHi, ite_eq_right hn, Nat.cast_zero, zero_div, Nat.cast_one]
    exact ⟨gaussianPDFReal_nonneg _ _ _, hc.trans he⟩

/-- Directed half-line integral bounds for every nonnegative rational argument. -/
theorem cdf_spec {d : ℕ} (hd : 0 < d) (n : ℕ) :
    (cdfLo n d : ℝ) / scale ≤ (∫ y in Iic ((n : ℝ) / d), gaussianPDFReal 0 1 y) ∧
      (∫ y in Iic ((n : ℝ) / d), gaussianPDFReal 0 1 y) ≤ (cdfHi n d : ℝ) / scale := by
  change (cdfLo n d : ℝ) / scale ≤ value ((n : ℝ) / d) ∧
    value ((n : ℝ) / d) ≤ (cdfHi n d : ℝ) / scale
  by_cases hn : n ≤ 10 * d
  · have hx : (n : ℝ) / d ≤ 10 := by
      rw [div_le_iff₀ (by positivity : 0 < (d : ℝ))]
      exact_mod_cast hn
    obtain ⟨hl, hu⟩ := polynomial_bounds (by positivity) hx
    obtain ⟨al, au⟩ := area_spec hd n
    have hhalf : ((scale / 2 : ℕ) : ℝ) / scale = 1 / 2 := by norm_num [scale]
    simp only [cdfLo, cdfHi, ite_eq_left hn, Nat.cast_add, Nat.cast_ofNat, add_div, hhalf]
    constructor
    · linarith only [hl, al]
    · linarith only [hu, au]
  · simp only [cdfLo, cdfHi, ite_eq_right hn, div_self scale_pos.ne']
    refine ⟨le_trans ?_ (value_mono (ten_le hd hn)), value_le_one _⟩
    have h10 := (polynomial_bounds (show (0 : ℝ) ≤ 10 by norm_num) le_rfl).1
    have he : ((scale - 2 : ℕ) : ℝ) / scale = 1 - 2 / (scale : ℝ) := by norm_num [scale]
    rw [he]
    linarith only [h10, endpoint_area]

/-- Reflection gives directed bounds for the opposite half-line. -/
theorem cdf_neg_spec {d : ℕ} (hd : 0 < d) (n : ℕ) :
    1 - (cdfHi n d : ℝ) / scale ≤ (∫ y in Iic (-((n : ℝ) / d)), gaussianPDFReal 0 1 y) ∧
      (∫ y in Iic (-((n : ℝ) / d)), gaussianPDFReal 0 1 y) ≤ 1 - (cdfLo n d : ℝ) / scale := by
  change _ ≤ value (-((n : ℝ) / d)) ∧ value (-((n : ℝ) / d)) ≤ _
  rw [value_neg]
  obtain ⟨hl, hu⟩ := cdf_spec hd n
  exact ⟨sub_le_sub_left hu _, sub_le_sub_left hl _⟩

end Frontier.Benchmark.Cdf
