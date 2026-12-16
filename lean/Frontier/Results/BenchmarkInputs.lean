/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.BenchmarkExp

/-!
# Concrete scalar benchmark parameters and directed integer tables

The real source weights are unnormalized. Each of the three source chains has
nineteen stages. A kernel check at every table entry compares the cached values
with the integer evaluations proved correct in BenchmarkExp.
-/

@[expose] public section

open ProbabilityTheory Real

namespace Frontier.Benchmark.Inputs

/-- Number of signal steps per scaled source step. -/
def K : ℕ := 10

/-- Number of observation steps per signal step. -/
def M : ℕ := 2

/-- Last retained noise index. -/
def W : ℕ := 51

/-- Radius in signal steps before overflow. -/
def R : ℕ := 19

/-- Number of source values on each side of the central index. -/
def half : ℕ := 9

/-- Number of representatives after reflection. -/
def m : ℕ := 3

/-- Maximum number of signals in each charged interval. -/
def p : ℕ := 6

/-- Integer scale of weights and densities. -/
def P : ℕ := 2 ^ 32

/-- Common target for each finite certificate. -/
def T : ℕ := 6208545750

/-- Mesh step for signals. -/
noncomputable def h : ℝ := 1843 / 10000

/-- Variance of the uniform rounding offset. -/
noncomputable def t : ℝ := h ^ 2 / 12

/-- Signal scaling factor. -/
noncomputable def b : ℝ := (2 - t) / (2 - 2 * t)

/-- Spacing within one source chain. -/
noncomputable def d : ℝ := K * h / b

/-- Spacing of the interleaved source knots. -/
noncomputable def q : ℝ := d / (2 * m)

/-- Midpoint quadrature coefficient. -/
noncomputable def F : ℝ := 1 - (1 + (W * (h / M)) ^ 2) * (h / M) ^ 2 / 24

/-- Conversion between the integral and integer quadrature scales. -/
noncomputable def S : ℝ := (5 * h) ^ 3

/-- Source knot in residue j at stage i, with both indices starting at zero. -/
noncomputable def x (j i : ℕ) : ℝ :=
  ((i : ℝ) - half) * d + ((j : ℝ) + 1 / 2) * q

theorem h_pos : 0 < h := by norm_num [h]
theorem t_pos : 0 < t := by norm_num [t, h]
theorem t_lt_one : t < 1 := by norm_num [t, h]
theorem b_pos : 0 < b := by norm_num [b, t, h]
theorem one_le_b : 1 ≤ b := by norm_num [b, t, h]
theorem b_le_two : b ≤ 2 := by norm_num [b, t, h]
theorem b_sq : 1 ≤ b ^ 2 * (1 - h ^ 2 / 12) := by norm_num [b, t, h]
theorem d_pos : 0 < d := by norm_num [d, K, b, t, h]
theorem q_pos : 0 < q := by norm_num [q, d, m, K, b, t, h]
theorem F_pos : 0 < F := by norm_num [F, h, M, W]
theorem S_pos : 0 < S := by norm_num [S, h]
theorem P_pos : 0 < P := by decide
theorem M_pos : 0 < M := by decide
theorem m_pos : 0 < m := by decide
theorem F_eq : F = 1 - (1 + (W * (h / M)) ^ 2) * (h / M) ^ 2 / 24 := rfl
theorem mesh_le : (1 + (W * (h / M)) ^ 2) * (h / M) ^ 2 ≤ 8 := by norm_num [W, h, M]
theorem q_sq : q ^ 2 ≤ 300 := by norm_num [q, d, m, K, b, t, h]
theorem d_eq : d = ((m + m : ℕ) : ℝ) * q := by
  norm_num [m, q]
  ring
theorem b_mul_d : b * d = K * h := by norm_num [d, K, h, b, t]
theorem S_eq : S = (5 * h) ^ 3 := rfl

theorem x_step (j i : ℕ) : x j (i + 1) = x j i + d := by
  simp only [x, Nat.cast_add, Nat.cast_one]
  ring

/-- The arithmetic comparison needed after assembling the three lower bounds. -/
theorem target : 4 / 25 ≤
    F * S * d * (1 - q ^ 2 / 300) * T / (5 * 2.506629 * P * b ^ 3) -
      (1 + b / 25) ^ 2 * t / b ^ 3 - q ^ 2 / 100 := by
  norm_num [F, S, d, q, T, P, b, t, h, W, K, M, m]

/-- Restore the missing normalization of the real Gaussian weights. -/
theorem source_ineq (y : ℝ) :
    1 / (5 * 2.506629) * exp (-y ^ 2 / 50) ≤ gaussianPDFReal 0 25 y := by
  have hn : 1 / 2.506629 ≤ (√(2 * π))⁻¹ := le_trans (by norm_num) Dyadic.normalizer.1
  have hs : √(2 * π * 25) = √(2 * π) * 5 := by
    rw [Real.sqrt_mul (by positivity), show (25 : ℝ) = 5 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
  have h₁ := mul_le_mul_of_nonneg_right hn (exp_pos (-y ^ 2 / 50)).le
  convert div_le_div_of_nonneg_right h₁ (by norm_num : (0 : ℝ) ≤ 5) using 1
  · ring
  · norm_num [gaussianPDFReal, hs]
    ring

/-- Natural absolute difference. -/
def gap (u v : ℕ) : ℕ := (u - v) + (v - u)

theorem gap_cast (u v : ℕ) : (gap u v : ℝ) = |(u : ℝ) - v| := by
  unfold gap
  rcases le_total u v with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h,
      abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
    ring
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]

/-- Every retained observation has a table index in range. -/
theorem sample_index_le {y z : ℕ} (hy : y ≤ 2 * W) : gap W (y - M * z) ≤ W := by
  unfold gap
  omega

/-- Express the signed physical residual by the absolute table index. -/
theorem sample_abs {y z : ℕ} (hzy : M * z ≤ y) :
    |((y : ℝ) - W) * (h / M) - z * h| = (gap W (y - M * z) : ℝ) * (h / M) := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast M_pos
  have he : ((y : ℝ) - W) * (h / M) - z * h =
      ((↑(y - M * z : ℕ) : ℝ) - W) * (h / M) := by
    rw [Nat.cast_sub hzy, Nat.cast_mul]
    field_simp
    ring
  rw [he, abs_mul, abs_of_pos (div_pos h_pos hm), gap_cast, abs_sub_comm]

/-- Numerator of the absolute source knot on a common denominator. -/
def xNum (j i : ℕ) : ℕ := 2205339975893 * gap (12 * i + 2 * j + 1) 108

/-- Common denominator of the absolute source knots. -/
def xDen : ℕ := 14379620106000

theorem x_abs (j i : ℕ) : |x j i| = (xNum j i : ℝ) / xDen := by
  have he : x j i =
      (2205339975893 / (xDen : ℝ)) * ((↑(12 * i + 2 * j + 1 : ℕ) : ℝ) - 108) := by
    norm_num [x, half, q, d, b, t, h, m, K, xDen]
    ring
  rw [he, abs_mul, abs_of_pos (by norm_num [xDen] : (0 : ℝ) < 2205339975893 / xDen),
    xNum, Nat.cast_mul, gap_cast]
  norm_num
  ring

/-- Packed lower source endpoints, row-major with the first entry least significant. -/
def priorPack : ℕ :=
  0xc79a176a8fdeccd75a8f7f0131c810d517e5d7fd0a04c79403aafe94012c37e8 + 2 ^ 256 *
    (0x14deafb32c777f9b52bd534286727d41bec9d035ec6f8b59ffe12d82f1d5d093 + 2 ^ 256 *
    (0x3785a84f1b4326f60bb0aefc0460ad27016e7d2f00f501e6030fcfa6088dcd61 + 2 ^ 256 *
    (0x7d2b5c19b5adccc6e649da6ffeeb1f07f66dca40d009cb30996023fc62bf9b6e + 2 ^ 256 *
    (0x05347cb001bdb52e00c732e6028bd10c07469fe8122838072791fde84b4f5fa7 + 2 ^ 256 *
    (0xfd01c704fa2aa213d8044535a2e503ec6b45b1583db12b391efbd0880d96dc85 + 2 ^ 256 *
    (0x021c0394062a61190fbcd4be2314a7c2444a4a12741812d0ac5ac4badf75631f + 2 ^ 256 *
    (0xa158bd)))))))

/-- Packed lower noise endpoints in increasing displacement order. -/
def noisePack : ℕ :=
  0x52f244ca57a7413a5bd81d4a5f6bf400624cdd706468cd5f65b24f3d662114cf + 2 ^ 256 *
    (0x2749d9e92c6fbaaf31d57ed4376a1f923d19591142cc06834868a8d44dd41505 + 2 ^ 256 *
    (0x0ace9f1f0d1516d60fb3e7b912b048f2160ddd2519ce437c1df0abd8227174be + 2 ^ 256 *
    (0x01b9f2a2023c996d02df9a1703a90417049f7c8605ca25fe07307c1f08da216f + 2 ^ 256 *
    (0x0028ffa20038da4f004e2bd1006a9317009011db00c11c160100a75c0152391a + 2 ^ 256 *
    (0x0002356f000347340004d2ff00070a17000a2f59000e9c870014c8d5001d50c8 + 2 ^ 256 *
    (0x6b0b0000a45c0000fa3c000179c1))))))

/-- Read a base-2^32 digit. -/
def digit (code i : ℕ) : ℕ := (code >>> (32 * i)) % P

/-- Rounded raw prior at stage i of chain j. -/
def priorLo (j i : ℕ) : ℕ := digit priorPack (19 * j + i)

/-- Upper endpoint of the same raw prior. -/
def priorHi (j i : ℕ) : ℕ := priorLo j i + 1

/-- Lower noise endpoint, with zero padding outside the retained interval. -/
def noiseLo (z : ℕ) : ℕ := if z ≤ W then digit noisePack z else 0

/-- Upper noise endpoint on the retained interval. Both entries vanish outside it. -/
def noiseHi (z : ℕ) : ℕ := if z ≤ W then noiseLo z + 1 else 0

/-- Lower endpoint of the unnormalized joint density. -/
def massLo (j i z : ℕ) : ℕ := priorLo j i * noiseLo z / P

/-- Upper endpoint of the unnormalized joint density. -/
def massHi (j i z : ℕ) : ℕ := (priorHi j i * noiseHi z + P - 1) / P

set_option maxHeartbeats 2000000 in
-- The kernel evaluates both directed recursions at all 57 source knots.
set_option maxRecDepth 8192 in
private theorem priorAgreement : ∀ j : Fin 3, ∀ i : Fin 19,
    priorLo j i = Dyadic.sourceLo P (xNum j i) xDen ∧
    priorHi j i = Dyadic.sourceHi P (xNum j i) xDen ∧
    10574013 ≤ priorLo j i := by
  decide +kernel

set_option maxHeartbeats 2000000 in
-- The 52 density checks each involve 40 stages of directed squaring.
set_option maxRecDepth 8192 in
private theorem noiseAgreement : ∀ z : Fin 52,
    noiseLo z = Dyadic.densityLo P (1843 * (z : ℕ)) 20000 ∧
    noiseHi z = Dyadic.densityHi P (1843 * (z : ℕ)) 20000 ∧
    27403 ≤ noiseLo z := by
  decide +kernel

variable {j i z : ℕ}

theorem prior_eq (hj : j < m) (hi : i < 19) :
    priorLo j i = Dyadic.sourceLo P (xNum j i) xDen ∧
    priorHi j i = Dyadic.sourceHi P (xNum j i) xDen ∧ 10574013 ≤ priorLo j i :=
  priorAgreement ⟨j, hj⟩ ⟨i, hi⟩

theorem noise_eq (hz : z ≤ W) :
    noiseLo z = Dyadic.densityLo P (1843 * z) 20000 ∧
    noiseHi z = Dyadic.densityHi P (1843 * z) 20000 ∧ 27403 ≤ noiseLo z :=
  noiseAgreement ⟨z, Nat.lt_succ_of_le hz⟩

/-- The prior encloses the true unnormalized exponential at each source knot. -/
theorem prior_spec (hj : j < m) (hi : i < 19) :
    (priorLo j i : ℝ) / P ≤ exp (-(x j i) ^ 2 / 50) ∧
      exp (-(x j i) ^ 2 / 50) ≤ (priorHi j i : ℝ) / P := by
  obtain ⟨hl, hh, _⟩ := prior_eq hj hi
  rw [hl, hh]
  exact Dyadic.source_abs_spec P_pos (by decide : 0 < xDen) (x_abs j i)

/-- The noise table encloses the real Gaussian density at a retained index. -/
theorem noise_spec (hz : z ≤ W) :
    (noiseLo z : ℝ) / P ≤ gaussianPDFReal 0 1 (z * (h / M)) ∧
      gaussianPDFReal 0 1 (z * (h / M)) ≤ (noiseHi z : ℝ) / P := by
  obtain ⟨hl, hh, _⟩ := noise_eq hz
  rw [hl, hh]
  have he : (z : ℝ) * (h / M) = (↑(1843 * z : ℕ) : ℝ) / ↑(20000 : ℕ) := by
    norm_num [h, M]
    ring
  rw [he]
  exact Dyadic.density_spec P_pos (by decide : 0 < 20000)

/-- The joint enclosure uses the unrounded source weight on the real side. -/
theorem mass_spec (hj : j < m) (hi : i < 19) (hz : z ≤ W) :
    (massLo j i z : ℝ) / P ≤
        exp (-(x j i) ^ 2 / 50) * gaussianPDFReal 0 1 (z * (h / M)) ∧
      exp (-(x j i) ^ 2 / 50) * gaussianPDFReal 0 1 (z * (h / M)) ≤
        (massHi j i z : ℝ) / P :=
  Dyadic.mul_spec P_pos (prior_spec hj hi) (noise_spec hz)

/-- Either sign of the retained noise displacement is permissible. -/
theorem mass_abs_spec (hj : j < m) (hi : i < 19) (hz : z ≤ W)
    {y : ℝ} (hy : |y| = z * (h / M)) :
    (massLo j i z : ℝ) / P ≤ exp (-(x j i) ^ 2 / 50) * gaussianPDFReal 0 1 y ∧
      exp (-(x j i) ^ 2 / 50) * gaussianPDFReal 0 1 y ≤ (massHi j i z : ℝ) / P := by
  simpa only [← hy, gaussianPDFReal, sub_zero, sq_abs] using mass_spec hj hi hz

/-- All retained masses are strictly positive. -/
theorem mass_lower (hj : j < m) (hi : i < 19) (hz : z ≤ W) : 67 ≤ massLo j i z := by
  unfold massLo
  refine le_trans ?_ (Nat.div_le_div_right (Nat.mul_le_mul (prior_eq hj hi).2.2
    (noise_eq hz).2.2))
  decide +kernel

theorem mass_zero (j i : ℕ) (hz : W < z) :
    massLo j i z = 0 ∧ massHi j i z = 0 := by
  simp only [massLo, massHi, noiseHi, noiseLo, ite_eq_right hz.not_ge, mul_zero]
  decide +kernel

theorem mass_order (hj : j < m) (hi : i < 19) (z : ℕ) : massLo j i z ≤ massHi j i z := by
  rcases le_or_gt z W with hz | hz
  · have hc := mass_spec hj hi hz
    have hp : 0 < (P : ℝ) := by exact_mod_cast P_pos
    exact_mod_cast (div_le_div_iff_of_pos_right hp).mp (hc.1.trans hc.2)
  · exact (mass_zero j i hz).1.le.trans (mass_zero j i hz).2.ge

/-- Numerator of the unrounded control multiplier. -/
def ctrlNum : ℕ := 14724730988544000000000000000

/-- Denominator of the unrounded control multiplier. -/
def ctrlDen : ℕ := 8399330651761492354247520866707

/-- A symbol a has displacement a−R. The overflow symbol is 2R+1. -/
def control (j i a : ℕ) : ℕ := priorLo j i * ctrlNum * gap a R ^ 2 / ctrlDen

theorem ctrl_eq : (ctrlNum : ℝ) / ctrlDen = b * h ^ 2 / (25 * S * F) := by
  norm_num [ctrlNum, ctrlDen, h, b, t, F, S, W, M]

/-- The exact scaled control charge dominates its directed integer approximation. -/
theorem control_le (hj : j < m) (hi : i < 19) (a : ℕ) :
    (S * F / P) * control j i a ≤
      exp (-(x j i) ^ 2 / 50) * (b / 25 * (((a : ℝ) - R) * h) ^ 2) := by
  have hc : (control j i a : ℝ) ≤
      (↑(priorLo j i * ctrlNum * gap a R ^ 2 : ℕ) : ℝ) / ctrlDen := by
    rw [le_div_iff₀ (by norm_num [ctrlDen] : (0 : ℝ) < ctrlDen)]
    unfold control
    exact_mod_cast Nat.div_mul_le_self _ _
  have hs := S_pos
  have hf := F_pos
  have hb := b_pos
  have hp := P_pos
  refine le_trans (mul_le_mul_of_nonneg_left hc (by positivity)) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (prior_spec hj hi).1 (by positivity))
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, gap_cast, sq_abs]
  calc
    _ = (S * F / P) * priorLo j i * ((ctrlNum : ℝ) / ctrlDen) *
          ((a : ℝ) - R) ^ 2 := by ring
    _ ≤ _ := by
      apply le_of_eq
      rw [ctrl_eq]
      field_simp

end Frontier.Benchmark.Inputs
