/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.BenchmarkGrid
public import Frontier.Results.BenchmarkQuarticTable

/-!
# Arithmetic hypotheses for a finite scalar certificate

A mesh uses the five-point observation rule by construction. The only entries
read from a table have bounded indices. The optional analytic kernel field of
the original grid is ignored. The source certificate allows a rational upper
bound on each standardized distance so that irrational parameters can also
be covered. Only arithmetic comparisons are needed for rational data.
-/

@[expose] public section

open Frontier.Benchmark Frontier.Benchmark.Generic

namespace Paper5

noncomputable section

/-- Replace any choice of observation kernel by the corrected one. -/
def corrected (G : Grid) : Grid :=
  { G with rule := some (Quartic.rho (G.h / G.M)) }

/-- A rational mesh test. The factor 25 is the unit for expressing the control
coefficient in a grid, independent of the source variance. -/
structure MeshChecks (G : Grid) : Prop where
  h_pos : 0 < G.h
  h_le : G.h ≤ 1
  b_pos : 0 < G.b
  b_sq : 1 ≤ G.b ^ 2 * (1 - G.h ^ 2 / 12)
  d_pos : 0 < G.d
  d_sq : (G.d / 2) ^ 2 ≤ 50
  M_pos : 0 < G.M
  P_pos : 0 < G.P
  hDen_pos : 0 < G.hDen
  mesh_le : (1 + (G.W * (G.h / G.M)) ^ 2) * (G.h / G.M) ^ 2 ≤ 8
  ctrl_pos : 0 < G.ctrlDen
  factor_nonneg : 0 ≤ G.factor
  c_le : G.c ≤ 1
  ctrl_eq : (G.ctrlNum : ℝ) / G.ctrlDen = G.factor * G.b * G.h ^ 2 / (25 * G.S)
  prior_pos : ∀ j < 2, ∀ i < G.n, 0 < G.priorLo j i
  mass_pos : ∀ j < 2, ∀ i < G.n, ∀ z ≤ G.W, 0 < G.massLo j i z
  stencil : ∀ z ≤ G.W, Quartic.Accept G.P G.hNum (G.hDen * G.M) z (G.noiseLo z) (G.noiseHi z)

/-- The finite stencil checks imply every noise inequality used by the grid proof. -/
theorem MeshChecks.spec {G : Grid} (H : MeshChecks G) : (corrected G).Spec where
  h_pos := H.h_pos
  b_pos := H.b_pos
  b_sq := H.b_sq
  d_pos := H.d_pos
  d_sq := H.d_sq
  F_pos := zero_lt_one
  M_pos := H.M_pos
  P_pos := H.P_pos
  mesh_le := H.mesh_le
  ctrl_pos := H.ctrl_pos
  factor_nonneg := H.factor_nonneg
  ctrl_eq := by
    change (G.ctrlNum : ℝ) / G.ctrlDen = G.factor * G.b * G.h ^ 2 / (25 * G.S * 1)
    rw [mul_one, H.ctrl_eq]
  prior_pos := by
    intro j i hj hi
    exact div_pos (Nat.cast_pos.mpr (H.prior_pos j hj i hi)) (Nat.cast_pos.mpr H.P_pos)
  mass_lower := fun {j i z} hj hi hz ↦ H.mass_pos j hj i hi z hz
  noise_spec := by
    intro z hz
    have h := Quartic.accept_spec H.P_pos (Nat.mul_pos H.hDen_pos H.M_pos) (H.stencil z hz)
    have he : G.h / G.M = (G.hNum : ℝ) / ↑(G.hDen * G.M : ℕ) := by
      rw [Grid.h, Nat.cast_mul]
      ring
    rw [← he] at h
    exact h

/-- The numerators bound five times the standardized source distances, in
the units used by the integer exponential routine. -/
structure Source where
  half : ℕ
  d : ℝ
  scale : ℕ
  den : ℕ
  num : ℕ → ℕ
  weight : ℕ → ℕ → ℝ

namespace Source

variable (S : Source)

/-- Number of locations in a symmetric source row. -/
def n : ℕ := 2 * S.half + 1

/-- Source locations before the common translation. -/
def x (i : ℕ) : ℝ := ((i : ℝ) - S.half) * S.d

/-- The two cubic coefficients needed before reflecting the row. -/
def coefficient (σ : ℝ) (j i : ℕ) : ℝ :=
  Grid.tilt j (S.x i * S.d / (2 * σ ^ 2))

/-- Conditions for covering every shift of the source. There are only
two weights per node, even when the certificate uses many meshes. -/
structure Covers (σ : ℝ) : Prop where
  d_pos : 0 < S.d
  radius : S.d ^ 2 / 4 ≤ 2 * σ ^ 2
  positive : 0 < S.scale
  den_pos : 0 < S.den
  distance : ∀ i < S.n,
    (S.x i) ^ 2 * 50 ≤ ((S.num i : ℝ) / S.den) ^ 2 * (2 * σ ^ 2)
  tilt : ∀ j < 2, ∀ i < S.n, 0 ≤ S.coefficient σ j i
  prior : ∀ j < 2, ∀ i < S.n, 0 ≤ S.weight j i ∧
    S.weight j i ≤ (Dyadic.sourceLo S.scale (S.num i) S.den : ℝ) / S.scale *
      S.coefficient σ j i

variable {S} {σ : ℝ}

/-- No comparison with an exponential is required of the certificate writer. -/
theorem Covers.envelope (h : S.Covers σ) (hσ : 0 < σ) (j : ℕ) (hj : j < 2)
    (i : ℕ) (hi : i < S.n) :
    0 ≤ S.weight j i ∧ S.weight j i ≤
      Real.exp (-(S.x i) ^ 2 / (2 * σ ^ 2)) * S.coefficient σ j i := by
  obtain ⟨hl, hu⟩ := h.prior j hj i hi
  refine ⟨hl, hu.trans (mul_le_mul_of_nonneg_right ?_ (h.tilt j hj i hi))⟩
  refine (Dyadic.source_spec (n := S.num i) h.positive h.den_pos).1.trans ?_
  apply Real.exp_le_exp.mpr
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 50) (by positivity)]
  simpa only [neg_mul, neg_le_neg_iff] using h.distance i hi

end Source

end

end Paper5
