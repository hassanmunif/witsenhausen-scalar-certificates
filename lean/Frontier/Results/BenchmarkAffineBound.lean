/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.BenchmarkUpperBridge

/-!
# Directed integer arithmetic for step encoders with affine decoders

Physical source coordinates use units of 5/1000 so the standardized source,
signals, and observations all lie on the same grid of thousandths. Both
decoder coefficients use units of 1/100000. All arithmetic comparisons are
signed and valid for either sign of each level or slope.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace Frontier.Benchmark.Affine

/-- Grid denominator. -/
def D : ℤ := 1000

/-- Decoder coefficient denominator. -/
def C : ℤ := 100000

/-- Probability denominator. -/
def P : ℤ := 1000000000000000000

/-- Integer endpoints for the two functions at a common argument. -/
structure Bounds where
  /-- Lower CDF. -/
  low : ℤ
  /-- Upper CDF. -/
  high : ℤ
  /-- Lower density. -/
  pLow : ℤ
  /-- Upper density. -/
  pHigh : ℤ

/-- Directed bounds on a pair of real values. -/
def Bounds.Encloses (b : Bounds) (f p : ℝ) : Prop :=
  b.low ≤ (P : ℝ) * f ∧ (P : ℝ) * f ≤ b.high ∧
  b.pLow ≤ (P : ℝ) * p ∧ (P : ℝ) * p ≤ b.pHigh

/-- The locator is signed. Neither endpoint of the array needs to be a tail. -/
def Accurate (T : ℤ → Bounds) : Prop := ∀ n : ℤ,
  (T n).Encloses (Upper.cdf (n / (D : ℝ))) (gaussianPDFReal 0 1 (n / (D : ℝ)))

/-- Exact limiting values at the right end of an unbounded interval. -/
def infinity : Bounds := ⟨P, P, 0, 0⟩

theorem infinity_spec : infinity.Encloses 1 0 := by
  simp [infinity, Bounds.Encloses]

/-- Scale a density in the direction required by its signed coefficient. -/
def Bounds.times (b : Bounds) (k : ℤ) : ℤ := k * (if k < 0 then b.pLow else b.pHigh)

variable {T : ℤ → Bounds} {l r : Bounds} {f g p q : ℝ}

/-- The coefficient has no sign restriction. -/
theorem Bounds.Encloses.times_ge (hl : l.Encloses f p) (k : ℤ) :
    (k : ℝ) * ((P : ℝ) * p) ≤ (l.times k : ℝ) := by
  rw [times, Int.cast_mul]
  split_ifs with h
  · exact mul_le_mul_of_nonpos_left hl.2.2.1 (by exact_mod_cast h.le)
  · exact mul_le_mul_of_nonneg_left hl.2.2.2 (by exact_mod_cast le_of_not_gt h)

/-- Upper mass in probability units. -/
def amount (l r : Bounds) : ℤ := r.high - l.low

theorem amount_ge (hl : l.Encloses f p) (hr : r.Encloses g q) :
    (P : ℝ) * (g - f) ≤ (amount l r : ℝ) := by
  rw [mul_sub, amount, Int.cast_sub]
  exact sub_le_sub hr.2.1 hl.1

/-- The integer control correction to the uncontrolled second moment. -/
def correction (s : ℤ) (l r : Bounds) : ℤ :=
  s * s * amount l r + l.times (-10 * D * s) + r.times (10 * D * s)

/-- Bounds for the change in first-stage cost allow signed levels. -/
theorem correction_ge (s : ℤ) (hl : l.Encloses f p) (hr : r.Encloses g q) :
    (P : ℝ) * D ^ 2 * (((s : ℝ) / D) ^ 2 * (g - f) -
      10 * ((s : ℝ) / D) * (p - q)) ≤ (correction s l r : ℝ) := by
  have hm := mul_le_mul_of_nonneg_left (amount_ge hl hr) (sq_nonneg (s : ℝ))
  have hs := add_le_add (add_le_add hm (hl.times_ge (-10 * D * s))) (hr.times_ge (10 * D * s))
  unfold correction
  push_cast at hs ⊢
  convert hs using 1
  · norm_num [D]
    ring
  · ring

/-- Directed decoder numerator on an interval in noise coordinates [z,t].
The right endpoint density is exactly zero in a tail interval. -/
def part (z t e v : ℤ) (l r : Bounds) : ℤ :=
  (e * e + (D * v) * (D * v)) * amount l r +
    l.times (D * v * (v * z - 2 * e)) + r.times (-(D * v * (v * t - 2 * e)))

/-- A scaled piece of decoder risk using independent directed endpoint bounds. -/
theorem part_ge (z t e v : ℤ) (hl : l.Encloses f p) (hr : r.Encloses g q) :
    let a := (z : ℝ) / D
    let b := (t : ℝ) / D
    let u := (e : ℝ) / (C * D : ℤ)
    let w := (v : ℝ) / C
    (P : ℝ) * (↑(C * D) : ℝ) ^ 2 *
      ((u ^ 2 + w ^ 2) * (g - f) + w * (w * a - 2 * u) * p - w * (w * b - 2 * u) * q) ≤
      (part z t e v l r : ℝ) := by
  have hm := mul_le_mul_of_nonneg_left (amount_ge hl hr)
    (add_nonneg (sq_nonneg (e : ℝ)) (sq_nonneg ((D : ℝ) * v)))
  have hs := add_le_add (add_le_add hm (hl.times_ge (D * v * (v * z - 2 * e))))
    (hr.times_ge (-(D * v * (v * t - 2 * e))))
  dsimp only [part]
  push_cast at hs ⊢
  convert hs using 1
  · norm_num [D, C]
    ring
  · ring

/-- All cuts are left endpoints. Source cuts are in units of 5/D, signals
and observation cuts in units of 1/D. Decoder coefficients have scale C. -/
structure Policy where
  /-- Number of source pieces on the positive half-line. -/
  n : ℕ
  /-- Number of decoder pieces on the positive half-line. -/
  m : ℕ
  /-- Source cutpoints divided by five, scaled by D. -/
  x : ℕ → ℤ
  /-- Signals scaled by D. -/
  s : ℕ → ℤ
  /-- Decoder cuts scaled by D. -/
  y : ℕ → ℤ
  /-- Decoder value at the left endpoint scaled by C. -/
  u : ℕ → ℤ
  /-- Decoder slope scaled by C. -/
  v : ℕ → ℤ

namespace Policy

variable (d : Policy)

/-- A sufficient condition for the two odd policies to be defined and
for the finite Gaussian moment formula to cover both half-lines. -/
structure Valid : Prop where
  /-- The source has a last piece. -/
  n : 0 < d.n
  /-- The decoder has a last piece. -/
  m : 0 < d.m
  /-- Source starts at zero. -/
  x : d.x 0 = 0
  /-- Decoder starts at zero. -/
  y : d.y 0 = 0
  /-- Source cells are ordered. -/
  mx : MonotoneOn d.x (Set.Iio d.n)
  /-- Decoder cells are ordered. -/
  my : MonotoneOn d.y (Set.Iio d.m)

/-- Upper endpoint of a source bin, using exact tail values when required. -/
def edgeX (T : ℤ → Bounds) (i : ℕ) : Bounds :=
  if i + 1 < d.n then T (d.x (i + 1)) else infinity

/-- Upper endpoint of a decoder bin, conditional on a scaled signal. -/
def edgeY (T : ℤ → Bounds) (s : ℤ) (j : ℕ) : Bounds :=
  if j + 1 < d.m then T (d.y (j + 1) - s) else infinity

/-- Control contribution for one positive cell. -/
def first (T : ℤ → Bounds) (i : ℕ) : ℤ :=
  correction (d.s i) (T (d.x i)) (d.edgeX T i)

/-- Decoder contribution at a fixed signed signal and positive observation bin. -/
def second (T : ℤ → Bounds) (s : ℤ) (j : ℕ) : ℤ :=
  let z := d.y j - s
  let t := d.y (j + 1) - s
  let e := C * s - D * d.u j + d.v j * z
  part z t e (d.v j) (T z) (d.edgeY T s j)

/-- An integer sum for direct kernel evaluation. -/
def total (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => total f n + f n

theorem total_eq (f : ℕ → ℤ) (n : ℕ) : total f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, sum_range_succ]

/-- Decoder total for both signs of one source bin. -/
def risk (T : ℤ → Bounds) (i : ℕ) : ℤ :=
  amount (T (d.x i)) (d.edgeX T i) *
    total (fun j ↦ d.second T (d.s i) j + d.second T (-d.s i) j) d.m

/-- Source correction and decoder total on a common scale. -/
def score (T : ℤ → Bounds) (i : ℕ) : ℤ :=
  P * C * C * d.first T i + 25 * d.risk T i

/-- Denominator for the sum of all scores in the cost expression. -/
def denom : ℤ := 25 * (P * C * D) ^ 2

noncomputable section

/-- Physical source coordinates. -/
def source (i : ℕ) : ℝ := ((d.x i : ℝ) / D) * 5

/-- Physical signal values. -/
def level (i : ℕ) : ℝ := (d.s i : ℝ) / D

/-- Physical observation coordinates. -/
def obs (j : ℕ) : ℝ := (d.y j : ℝ) / D

/-- Left endpoint values. -/
def left (j : ℕ) : ℝ := (d.u j : ℝ) / C

/-- Slopes. -/
def slope (j : ℕ) : ℝ := (d.v j : ℝ) / C

/-- State sent to the channel by this integer policy. -/
def encoder : ℝ → ℝ := Upper.signal d.n d.source d.level

/-- The actual observation controller, including its two unbounded pieces. -/
def decoder : ℝ → ℝ := Upper.decoder d.m d.obs d.left d.slope

variable {d}

theorem Valid.source_mono (hv : d.Valid) : MonotoneOn d.source (Set.Iio d.n) := by
  intro i hi j hj hij
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by exact_mod_cast hv.mx hi hj hij)
      (by norm_num [D])) (by norm_num)

theorem Valid.obs_mono (hv : d.Valid) : MonotoneOn d.obs (Set.Iio d.m) := by
  intro i hi j hj hij
  exact div_le_div_of_nonneg_right (by exact_mod_cast hv.my hi hj hij) (by norm_num [D])

@[simp]
theorem source_std (i : ℕ) : d.source i / 5 = (d.x i : ℝ) / D := by
  unfold source
  ring

theorem edgeX_spec (h : Accurate T) (i : ℕ) :
    (d.edgeX T i).Encloses
      (if i + 1 < d.n then Upper.cdf (d.source (i + 1) / 5) else 1)
      (if i + 1 < d.n then gaussianPDFReal 0 1 (d.source (i + 1) / 5) else 0) := by
  rw [edgeX, source_std]
  split_ifs
  · exact h _
  · exact infinity_spec

theorem edgeY_spec (h : Accurate T) (s : ℤ) (j : ℕ) :
    (d.edgeY T s j).Encloses
      (if j + 1 < d.m then Upper.cdf (d.obs (j + 1) - (s : ℝ) / D) else 1)
      (if j + 1 < d.m then gaussianPDFReal 0 1 (d.obs (j + 1) - (s : ℝ) / D) else 0) := by
  rw [edgeY]
  split_ifs
  · simpa only [obs, Int.cast_sub, sub_div] using h (d.y (j + 1) - s)
  · exact infinity_spec

theorem first_ge (h : Accurate T) (i : ℕ) :
    (P : ℝ) * D ^ 2 * Upper.control d.n d.source d.level i ≤ (d.first T i : ℝ) := by
  rw [Upper.control, Upper.mass, source_std i]
  exact correction_ge _ (h _) (edgeX_spec (d := d) h i)

theorem mass_ge (h : Accurate T) (i : ℕ) :
    (P : ℝ) * Upper.mass d.n d.source i ≤ (amount (T (d.x i)) (d.edgeX T i) : ℝ) := by
  rw [Upper.mass, source_std i]
  exact amount_ge (h _) (edgeX_spec (d := d) h i)

theorem second_ge (h : Accurate T) (s : ℤ) (j : ℕ) :
    (P : ℝ) * (↑(C * D) : ℝ) ^ 2 *
      Upper.piece d.m d.obs d.left d.slope ((s : ℝ) / D) j ≤ (d.second T s j : ℝ) := by
  let z := d.y j - s
  let t := d.y (j + 1) - s
  let e := C * s - D * d.u j + d.v j * z
  have he : (e : ℝ) / (↑(C * D) : ℝ) =
      (s : ℝ) / D - d.left j + d.slope j * (d.obs j - (s : ℝ) / D) := by
    norm_num [e, z, left, slope, obs, C, D]
    ring
  have hz : (z : ℝ) / D = d.obs j - (s : ℝ) / D := by rw [obs, ← sub_div, ← Int.cast_sub]
  have ht : (t : ℝ) / D = d.obs (j + 1) - (s : ℝ) / D := by rw [obs, ← sub_div, ← Int.cast_sub]
  have hs := part_ge z t e (d.v j) (h z) (edgeY_spec (d := d) h s j)
  dsimp only at hs
  rw [he, hz, ht] at hs
  unfold Upper.piece
  change _ ≤ (part z t e (d.v j) (T z) (d.edgeY T s j) : ℝ)
  split_ifs with hj
  · simpa only [ite_eq_left hj, slope] using hs
  · simpa only [ite_eq_right hj, slope, mul_zero] using hs

/-- Conditional cost for the positive and negative signals, each integrated
over positive observations. -/
def riskAt (d : Policy) (i : ℕ) : ℝ :=
  ∑ j ∈ range d.m, (Upper.piece d.m d.obs d.left d.slope (d.level i) j +
    Upper.piece d.m d.obs d.left d.slope (-d.level i) j)

theorem Valid.riskAt_nonneg (hv : d.Valid) (i : ℕ) : 0 ≤ d.riskAt i := by
  refine sum_nonneg fun j hj ↦ ?_
  exact add_nonneg (Upper.piece_nonneg hv.obs_mono (mem_range.mp hj) _ _ _)
    (Upper.piece_nonneg hv.obs_mono (mem_range.mp hj) _ _ _)

theorem sum_second_ge (h : Accurate T) (i : ℕ) :
    (P : ℝ) * (↑(C * D) : ℝ) ^ 2 * d.riskAt i ≤
      (total (fun j ↦ d.second T (d.s i) j + d.second T (-d.s i) j) d.m : ℝ) := by
  rw [total_eq, Int.cast_sum, riskAt, mul_sum]
  refine sum_le_sum fun j _ ↦ ?_
  rw [Int.cast_add, mul_add]
  refine add_le_add (second_ge h _ j) ?_
  simpa only [level, Int.cast_neg, neg_div] using second_ge (d := d) h (-d.s i) j

theorem risk_ge (hv : d.Valid) (h : Accurate T) {i : ℕ} (hi : i < d.n) :
    ((P : ℝ) * C * D) ^ 2 * (Upper.mass d.n d.source i * d.riskAt i) ≤
      (d.risk T i : ℝ) := by
  have hp : (0 : ℝ) ≤ P := by norm_num [P]
  have hm := mass_ge (d := d) h i
  have ha := mul_nonneg hp (Upper.mass_nonneg hv.source_mono hi)
  have he := mul_le_mul hm (sum_second_ge (d := d) h i)
    (mul_nonneg (mul_nonneg hp (sq_nonneg _)) (hv.riskAt_nonneg i)) (ha.trans hm)
  rw [risk, Int.cast_mul]
  refine le_trans (le_of_eq ?_) he
  rw [Int.cast_mul]
  ring

theorem score_ge (hv : d.Valid) (h : Accurate T) {i : ℕ} (hi : i < d.n) :
    (denom : ℝ) * (Upper.control d.n d.source d.level i / 25 +
      Upper.mass d.n d.source i * d.riskAt i) ≤ (d.score T i : ℝ) := by
  have hp : (0 : ℝ) ≤ P * C * C := by norm_num [P, C]
  have he := add_le_add (mul_le_mul_of_nonneg_left (first_ge (d := d) h i) hp)
    (mul_le_mul_of_nonneg_left (risk_ge hv h hi) (by norm_num : (0 : ℝ) ≤ 25))
  rw [score, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_mul, Int.cast_mul, Int.cast_ofNat]
  refine le_trans (le_of_eq ?_) he
  unfold denom
  push_cast
  ring

/-- Admissibility, finiteness and a cost certificate for the explicit policy. -/
theorem policy_le (hv : d.Valid) (h : Accurate T) :
    Measurable d.encoder ∧ Measurable d.decoder ∧
      Witsenhausen.witsenhausenECost (1 / 5) 5 d.encoder d.decoder ≠ ⊤ ∧
      Witsenhausen.witsenhausenCost (1 / 5) 5 d.encoder d.decoder ≤
        1 + 2 * (total (d.score T) d.n : ℝ) / denom := by
  have hx : d.source 0 = 0 := by simp [source, hv.x]
  have hy : d.obs 0 = 0 := by simp [obs, hv.y]
  obtain ⟨hf, hg, hfin, hu⟩ := Upper.policy_formula hv.n hv.m hx hy hv.source_mono
    hv.obs_mono d.level d.left d.slope
  refine ⟨hf, hg, hfin, ?_⟩
  have hs := sum_le_sum (s := range d.n) fun _ hi ↦ score_ge hv h (mem_range.mp hi)
  rw [← mul_sum, sum_add_distrib, ← sum_div, ← Int.cast_sum, ← total_eq] at hs
  have hp : 0 < (denom : ℝ) := by norm_num [denom, P, C, D]
  have ht := (le_div_iff₀' hp).mpr hs
  refine le_trans (le_of_eq hu) ?_
  change 1 + 2 / 25 * (∑ i ∈ range d.n, Upper.control d.n d.source d.level i) +
    2 * (∑ i ∈ range d.n, Upper.mass d.n d.source i * d.riskAt i) ≤ _
  rw [show 2 * (total (d.score T) d.n : ℝ) / denom =
    2 * ((total (d.score T) d.n : ℝ) / denom) by ring]
  linarith only [ht]

/-- The same cost certificate in extended nonnegative reals. -/
theorem extended_le (hv : d.Valid) (h : Accurate T) :
    Witsenhausen.witsenhausenECost (1 / 5) 5 d.encoder d.decoder ≤
      ENNReal.ofReal (1 + 2 * (total (d.score T) d.n : ℝ) / denom) := by
  obtain ⟨_, _, hfin, hu⟩ := policy_le hv h
  have he := ENNReal.ofReal_le_ofReal hu
  rw [Witsenhausen.witsenhausenCost, ENNReal.ofReal_toReal hfin] at he
  exact he

/-- Upper bound on the two-controller infimum expressed entirely in terms
of the signed integer scores. -/
theorem optimalCost_le (hv : d.Valid) (h : Accurate T) :
    Witsenhausen.optimalCost (1 / 5) 5 ≤
      1 + 2 * (total (d.score T) d.n : ℝ) / denom := by
  obtain ⟨hf, hg, hfin, hu⟩ := policy_le hv h
  exact (Witsenhausen.optimalCost_le _ _ hf hg hfin).trans hu

end

end Policy

end Frontier.Benchmark.Affine
