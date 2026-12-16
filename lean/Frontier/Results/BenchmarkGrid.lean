/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.BenchmarkInputs
public import Frontier.Results.BenchmarkRow

/-!
# A pair of weighted lattice rows

A common signal grid governs two integer priors. The prior in each row is
an exact rational number at every stage. Both rounding directions on a
joint density therefore use the same integer prior.
-/

@[expose] public section

open ProbabilityTheory Real

namespace Frontier.Benchmark.Generic

/-- All input data for two weighted rows. Their lower bounds need not agree. -/
structure Grid where
  /-- Signal step numerator. -/
  hNum : ℕ
  /-- Signal step denominator. -/
  hDen : ℕ
  /-- Number of signal steps per rescaled source step. -/
  K : ℕ
  /-- Subdivisions per signal step. -/
  M : ℕ
  /-- Retained radius in observation steps. -/
  W : ℕ
  /-- Retained radius of the displacement alphabet. -/
  R : ℕ
  /-- Number of nodes on either side of the central node. -/
  half : ℕ
  /-- Maximum length of a charged interval. -/
  p : ℕ
  /-- Arithmetic scale. -/
  P : ℕ
  /-- Exact integer prior for each row and stage. -/
  priorLo : ℕ → ℕ → ℕ
  /-- Lower density at each absolute step. -/
  noiseLo : ℕ → ℕ
  /-- Upper density at each absolute step. -/
  noiseHi : ℕ → ℕ
  /-- Numerator of the control multiplier. -/
  ctrlNum : ℕ
  /-- Denominator of the control multiplier. -/
  ctrlDen : ℕ
  /-- Target integer floor for each row. -/
  T : ℕ → ℕ
  /-- An effective noise kernel whose sampling inequality absorbs the
  attenuation. The default uses the elementary Gaussian estimate. -/
  rule : Option (ℝ → ℝ) := none
  /-- An optional scale allows two different meshes to have the same source pitch. -/
  dilation : Option ℝ := none
  /-- Relative weight of the first-stage control in this lattice test. -/
  factor : ℝ := 1

namespace Grid

variable (G : Grid)

/-- Length of either row. -/
def n : ℕ := 2 * G.half + 1

/-- The extra symbol representing the two tails. -/
def over : ℕ := 2 * G.R + 1

/-- Lower enclosure of the joint density. -/
def massLo (a i z : ℕ) : ℕ := G.priorLo a i * G.noiseLo z / G.P

/-- Upper enclosure of the joint density. -/
def massHi (a i z : ℕ) : ℕ := (G.priorLo a i * G.noiseHi z + G.P - 1) / G.P

/-- Charge for a single control, including overflow. -/
def control (a i u : ℕ) : ℕ :=
  G.priorLo a i * G.ctrlNum * Inputs.gap u G.R ^ 2 / G.ctrlDen

/-- Integer comparison supplied to the checker. -/
def row (a : ℕ) : Row where
  horizon := G.n
  gap := G.K
  over := G.over
  p := G.p
  control := G.control a
  q := ⟨G.M, G.W, G.massLo a, G.massHi a⟩

noncomputable section

/-- Signal step. -/
def h : ℝ := (G.hNum : ℝ) / G.hDen

/-- Variance of the common random shift. -/
def t : ℝ := G.h ^ 2 / 12

/-- Compensating signal dilation. -/
def b : ℝ := G.dilation.getD ((2 - G.t) / (2 - 2 * G.t))

/-- Control coefficient in the lattice problem, before the sampling adjustment. -/
def c : ℝ := G.factor * G.b / 25

/-- Physical spacing between source cells. -/
def d : ℝ := G.K * G.h / G.b

/-- Locations before applying a common translation. -/
def x (i : ℕ) : ℝ := ((i : ℝ) - G.half) * G.d

/-- Sampling factor, equal to one for a corrected effective kernel. -/
def F : ℝ :=
  match G.rule with
  | none => 1 - (1 + (G.W * (G.h / G.M)) ^ 2) * (G.h / G.M) ^ 2 / 24
  | some _ => 1

/-- Values enclosed by the two directed likelihood tables. -/
def noise (x : ℝ) : ℝ :=
  match G.rule with
  | none => gaussianPDFReal 0 1 x
  | some f => f x

/-- Conversion of integer units to integrated quadratic loss. -/
def S : ℝ := (5 * G.h) ^ 3

/-- The prior is exact, with no uncertainty on either side. -/
def prior (a i : ℕ) : ℝ := (G.priorLo a i : ℝ) / G.P

/-- Two distinct coefficients in a cubic Bernstein expansion. The other
two coefficients are obtained by changing the sign of the argument. -/
def tilt (a : ℕ) (u : ℝ) : ℝ :=
  if a = 0 then 1 + u + u ^ 2 / 2 + u ^ 3 / 6 else 1 + u / 3 - u ^ 2 / 6 - u ^ 3 / 6

/-- Conditions needed for a pointwise lower envelope of translated priors. -/
def Cubic : Prop := ∀ a < 2, ∀ i < G.n, G.prior a i ≤
  exp (-(G.x i) ^ 2 / 50) * tilt a (G.x i * G.d / 50)

/-- Arithmetic and analytic conditions on the input tables. -/
structure Spec : Prop where
  h_pos : 0 < G.h
  b_pos : 0 < G.b
  b_sq : 1 ≤ G.b ^ 2 * (1 - G.h ^ 2 / 12)
  d_pos : 0 < G.d
  d_sq : (G.d / 2) ^ 2 ≤ 50
  F_pos : 0 < G.F
  M_pos : 0 < G.M
  P_pos : 0 < G.P
  mesh_le : (1 + (G.W * (G.h / G.M)) ^ 2) * (G.h / G.M) ^ 2 ≤ 8
  ctrl_pos : 0 < G.ctrlDen
  factor_nonneg : 0 ≤ G.factor
  ctrl_eq : (G.ctrlNum : ℝ) / G.ctrlDen = G.factor * G.b * G.h ^ 2 / (25 * G.S * G.F)
  prior_pos : ∀ {a i : ℕ}, a < 2 → i < G.n → 0 < G.prior a i
  mass_lower : ∀ {a i z : ℕ}, a < 2 → i < G.n → z ≤ G.W → 0 < G.massLo a i z
  noise_spec : ∀ {z : ℕ}, z ≤ G.W →
    (G.noiseLo z : ℝ) / G.P ≤ G.noise (z * (G.h / G.M)) ∧
    G.noise (z * (G.h / G.M)) ≤ (G.noiseHi z : ℝ) / G.P

/-- Lower bound on one row after paying for its own rounding error. -/
def rowLower (a : ℕ) : ℝ :=
  (G.S * G.F / G.P * G.T a - (Quadrature.total (G.priorLo a) G.n : ℝ) / G.P *
    ((1 + G.b / 25) ^ 2 * G.t)) / G.b ^ 3

/-- Average with the exact integrals of the paired Bernstein weights. -/
def bound : ℝ :=
  G.d / (5 * 2.506629) *
    ((1 - 7 * (G.d / 2) ^ 2 / 750) / 2 * G.rowLower 0 +
      (1 - (G.d / 2) ^ 2 / 250) / 2 * G.rowLower 1)

variable {G} {a i z : ℕ}

theorem Spec.S_pos (H : G.Spec) : 0 < G.S := pow_pos (mul_pos (by norm_num) H.h_pos) _

theorem Spec.b_mul_d (H : G.Spec) : G.b * G.d = G.K * G.h := by
  have hb := H.b_pos
  unfold d
  field_simp

theorem sample_index_le {y z : ℕ} (hy : y ≤ 2 * G.W) :
    Inputs.gap G.W (y - G.M * z) ≤ G.W := by
  unfold Inputs.gap
  omega

theorem Spec.sample_abs (H : G.Spec) {y z : ℕ} (hzy : G.M * z ≤ y) :
    |((y : ℝ) - G.W) * (G.h / G.M) - z * G.h| =
      (Inputs.gap G.W (y - G.M * z) : ℝ) * (G.h / G.M) := by
  have hm : 0 < (G.M : ℝ) := by exact_mod_cast H.M_pos
  have he : ((y : ℝ) - G.W) * (G.h / G.M) - z * G.h =
      ((↑(y - G.M * z : ℕ) : ℝ) - G.W) * (G.h / G.M) := by
    rw [Nat.cast_sub hzy, Nat.cast_mul]
    field_simp
    ring
  rw [he, abs_mul, abs_of_pos (div_pos H.h_pos hm), Inputs.gap_cast, abs_sub_comm]

theorem Spec.mass_abs_spec (H : G.Spec) (_ha : a < 2) (_hi : i < G.n) (hz : z ≤ G.W)
    (hneg : ∀ x, G.noise (-x) = G.noise x)
    {y : ℝ} (hy : |y| = z * (G.h / G.M)) :
    (G.massLo a i z : ℝ) / G.P ≤ G.prior a i * G.noise y ∧
      G.prior a i * G.noise y ≤ (G.massHi a i z : ℝ) / G.P := by
  have hpr : (G.priorLo a i : ℝ) / G.P ≤ G.prior a i ∧
      G.prior a i ≤ (G.priorLo a i : ℝ) / G.P := ⟨le_rfl, le_rfl⟩
  have hmass := Dyadic.mul_spec H.P_pos hpr (H.noise_spec hz)
  have he : G.noise y = G.noise (z * (G.h / G.M)) := by
    rw [← hy]
    rcases le_total 0 y with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, hneg]
  rw [he]
  exact hmass

theorem Spec.c_nonneg (H : G.Spec) : 0 ≤ G.c :=
  div_nonneg (mul_nonneg H.factor_nonneg H.b_pos.le) (by norm_num)

theorem Spec.control_le (H : G.Spec) (a i u : ℕ) :
    (G.S * G.F / G.P) * G.control a i u ≤
      G.prior a i * (G.c * (((u : ℝ) - G.R) * G.h) ^ 2) := by
  have hd : 0 < (G.ctrlDen : ℝ) := by exact_mod_cast H.ctrl_pos
  have hc : (G.control a i u : ℝ) ≤
      (↑(G.priorLo a i * G.ctrlNum * Inputs.gap u G.R ^ 2 : ℕ) : ℝ) / G.ctrlDen := by
    rw [le_div_iff₀ hd]
    unfold control
    exact_mod_cast Nat.div_mul_le_self _ _
  have hs := H.S_pos
  have hf := H.F_pos
  have hp := H.P_pos
  refine le_trans (mul_le_mul_of_nonneg_left hc (by positivity)) ?_
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Inputs.gap_cast, sq_abs]
  calc
    _ = (G.S * G.F / G.P) * G.priorLo a i * ((G.ctrlNum : ℝ) / G.ctrlDen) *
          ((u : ℝ) - G.R) ^ 2 := by ring
    _ ≤ _ := by
      apply le_of_eq
      rw [H.ctrl_eq, prior, c]
      field_simp

end

end Grid

end Frontier.Benchmark.Generic
