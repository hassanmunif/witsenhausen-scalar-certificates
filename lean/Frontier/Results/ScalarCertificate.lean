/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.ScalarInputs
public import Frontier.Results.ScalarGrid
public import Frontier.Results.ScalarCubic
public import Frontier.Results.ScalarPolicy
import control_lean.Witsenhausen.UpperBounds

/-!
# Finite two-sided certificates for the scalar Witsenhausen problem

The data consist of a finite family of meshes, two vectors of source
weights, a nonnegative multiplier per mesh and vector, and a policy table.
Only finite tests and scalar arithmetic enter the hypotheses. In particular,
there is no premise about a competing policy, a real-valued signal list,
a Gaussian integral or a continuum of translations.

The integer path test can be proved by a compressed Bellman certificate
using `checkFloor_iff`. The bound on a policy is a polynomial in the
source scale and the squared control parameter once its three integer
coefficients are known.
-/

@[expose] public section

open Frontier.Benchmark Frontier.Benchmark.Generic Witsenhausen Finset

namespace Paper5

noncomputable section

/-- Coefficient of estimation risk after rounding an ordered list. -/
def riskWeight (G : Grid) : ℝ :=
  Dyadic.weight G.b (ScoreTrial.mix G) (G.b / ScoreTrial.den G) 28

/-- The arithmetic floor produced by a mesh with the corrected observation rule. -/
def meshFloor (G : Grid) (j : ℕ) : ℝ :=
  (G.S * 1 / G.P * G.T j - (Quadrature.total (G.priorLo j) G.n : ℝ) / G.P *
    Dyadic.allowance G.h G.b G.c (ScoreTrial.mix G) (G.b / ScoreTrial.den G) 28) / G.b ^ 3

/-- A mesh gives an inequality for all ordered real lists, using only
arithmetic checks and the bounded Boolean test on paths. -/
theorem MeshChecks.row {G : Grid} (H : MeshChecks G) {j : ℕ} (hj : j < 2)
    (ht : checkFloor (G.row j).prices (G.T j) = true) :
    RowBound G.n G.x (fun i ↦ G.factor / 25 * G.prior j i)
      (fun i ↦ riskWeight G * G.prior j i) (meshFloor G j) :=
  row_of_sharp_grid H.spec H.h_le H.c_le (Or.inr rfl) hj ht

variable {ι : Type*} [Fintype ι]

/-- A finite family of grids. Only their source locations need agree.
The two weight vectors may have different multipliers. -/
structure LowerData (ι : Type*) where
  source : Source
  grid : ι → Grid
  multiplier : ℕ → ι → ℝ

namespace LowerData

variable (B : LowerData ι)

/-- All checks for the converse. Each control and risk inequality is imposed
separately at each source point. The tests need not share their priors. -/
structure Accepts (k σ : ℝ) : Prop where
  source : B.source.Covers σ
  mesh : ∀ t, MeshChecks (B.grid t)
  size : ∀ t, (B.grid t).half = B.source.half
  pitch : ∀ t, (B.grid t).d = B.source.d
  paths : ∀ j < 2, ∀ t, checkFloor ((B.grid t).row j).prices ((B.grid t).T j) = true
  nonneg : ∀ j < 2, ∀ t, 0 ≤ B.multiplier j t
  displacement : ∀ j < 2, ∀ i < B.source.n,
    ∑ t, B.multiplier j t * ((B.grid t).factor / 25 * (B.grid t).prior j i) ≤
      k ^ 2 * B.source.weight j i
  estimation : ∀ j < 2, ∀ i < B.source.n,
    ∑ t, B.multiplier j t * (riskWeight (B.grid t) * (B.grid t).prior j i) ≤
      B.source.weight j i

/-- The two sums of row bounds do not involve the source variance. -/
def subtotal (j : ℕ) : ℝ :=
  ∑ t, B.multiplier j t * meshFloor (B.grid t) j

/-- Exact integral of the cubic interpolation with the quadratic attenuation. -/
def lower (σ : ℝ) : ℝ :=
  let d := B.source.d
  d / (2 * σ * 2.506629) *
    ((1 - 7 * (d / 2) ^ 2 / (30 * σ ^ 2)) * B.subtotal 0 +
      (1 - (d / 2) ^ 2 / (10 * σ ^ 2)) * B.subtotal 1)

variable {B} {k σ : ℝ}

/-- The two pointwise budgets suffice even if the meshes use different
likelihood tables and control prices. -/
theorem Accepts.row (H : B.Accepts k σ) (j : ℕ) (hj : j < 2) :
    RowBound B.source.n B.source.x (fun i ↦ k ^ 2 * B.source.weight j i)
      (B.source.weight j) (B.subtotal j) := by
  intro s hs g hg
  have ht (t : ι) (_ : t ∈ univ) :
      RowBound B.source.n B.source.x
        (fun i ↦ (B.grid t).factor / 25 * (B.grid t).prior j i)
        (fun i ↦ riskWeight (B.grid t) * (B.grid t).prior j i)
        (meshFloor (B.grid t) j) := by
    have e := (H.mesh t).row hj (H.paths j hj t)
    unfold Grid.n Grid.x at e
    rw [H.size t, H.pitch t] at e
    exact e
  have hu := combine (k := k) (θ := B.multiplier j) (w := B.source.weight j) ht
    (fun t _ ↦ H.nonneg j hj t) (H.displacement j hj) (H.estimation j hj) hs hg
  refine hu.trans_eq (sum_congr rfl fun i _ ↦ ?_)
  unfold stage1PointwiseCost
  ring

/-- Soundness of the lower certificate for every positive parameter pair. -/
theorem Accepts.lower_le (H : B.Accepts k σ) (hk : 0 < k) (hσ : 0 < σ) :
    B.lower σ ≤ optimalCost k σ :=
  cubic_lower (a := B.source.half) (w := B.source.weight) (V := B.subtotal)
    hk hσ H.source.d_pos H.source.radius (H.source.envelope hσ) H.row

end LowerData

open Frontier.Benchmark.Affine

/-- A policy and the three signed integer totals defining its upper polynomial. -/
structure UpperData where
  policy : Policy
  square : ℤ
  cross : ℤ
  risk : ℤ

namespace UpperData

variable (P : UpperData)

/-- Check the finite cuts, the two first-stage totals and the estimation total. -/
structure Accepts : Prop where
  valid : P.policy.Valid
  control : Feasible.controlTotal P.policy = (P.square, P.cross)
  noise : Feasible.decoderTotal P.policy = P.risk

/-- An arithmetic upper bound with no Gaussian functions left to evaluate. -/
def upper (k σ : ℝ) : ℝ := Feasible.ceiling k σ P.square P.cross P.risk

end UpperData

open scoped ENNReal

/-- **Finite certification theorem.** Every accepted pair of certificates
bounds the Borel optimum. The indicated policy has finite cost. The universal
inequality is stated in extended nonnegative reals to include infinite costs. -/
theorem finite_certificate {k σ : ℝ} (hk : 0 < k) (hσ : 0 < σ)
    (B : LowerData ι) (P : UpperData) (hB : B.Accepts k σ) (hP : P.Accepts) :
    let f := Feasible.scaledEncoder P.policy σ
    let g := P.policy.decoder
    Measurable f ∧ Measurable g ∧ witsenhausenECost k σ f g ≠ ⊤ ∧
    (∀ u v : ℝ → ℝ, Measurable u → Measurable v →
      ENNReal.ofReal (B.lower σ) ≤ witsenhausenECost k σ u v) ∧
    B.lower σ ≤ optimalCost k σ ∧
    optimalCost k σ ≤ witsenhausenCost k σ f g ∧
    witsenhausenCost k σ f g ≤ P.upper k σ := by
  obtain ⟨hf, hg, hfin, hu, _⟩ :=
    Feasible.policy_upper_of_sums P.policy k hσ hP.valid hP.control hP.noise
  have hl := hB.lower_le hk hσ
  refine ⟨hf, hg, hfin, ?_, hl, optimalCost_le k σ hf hg hfin, hu⟩
  intro u v h₁ h₂
  refine (ENNReal.ofReal_le_ofReal hl).trans ?_
  rw [ofReal_optimalCost]
  exact optimalECost_le _ _ h₁ h₂

/-- Short numerical consequence of the finite certificate. -/
theorem bracket {k σ : ℝ} (hk : 0 < k) (hσ : 0 < σ)
    {B : LowerData ι} {P : UpperData} (hB : B.Accepts k σ) (hP : P.Accepts) :
    B.lower σ ≤ optimalCost k σ ∧ optimalCost k σ ≤ P.upper k σ := by
  obtain ⟨_, _, _, _, hl, hopt, hu⟩ := finite_certificate hk hσ B P hB hP
  exact ⟨hl, hopt.trans hu⟩

end

end Paper5
