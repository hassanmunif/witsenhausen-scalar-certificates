/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.BenchmarkCubicAssembly
public import Frontier.Results.BenchmarkScoreLimit

/-!
# Combining two lower estimates on the same pair of policies

A change in the control coefficient trades part of the displacement charge for
a stronger estimate of the decoder risk. The source list and prior are shared
by both comparisons, but each can have its own signal and observation meshes.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Witsenhausen Finset Real

namespace Frontier.Benchmark.Generic.Grid

noncomputable section

/-- All root inequalities of a finite certificate. -/
def Floors (G : Grid) : Prop :=
  ∀ j < 2, ∀ v, (G.row j).prices.chain.Run 0 [] v → G.T j ≤ v

/-- Parameters and side conditions for the compensated rounding comparison. -/
structure Comparison (G : Grid) where
  q : ℝ
  a : ℝ
  m : ℝ
  L : ℝ
  h_le : G.h ≤ 1
  b_ge : 1 ≤ G.b
  q_nonneg : 0 ≤ q
  q_le : q ≤ 1 - G.c
  a_nonneg : 0 ≤ a
  a_le : a ≤ 1
  m_nonneg : 0 ≤ m
  damping : G.b * Dyadic.damping G.h G.t ≤ m
  cancel : a * m = Dyadic.credit G.h q * G.t * G.b
  L_pos : 0 < L

variable {G H : Grid}

/-- Coefficient on the original decoder risk. -/
def Comparison.eta (U : G.Comparison) : ℝ :=
  Dyadic.weight G.b U.a U.m U.L

/-- Lower bound obtained by one comparison, with the exact total prior. -/
def Comparison.value (U : G.Comparison) (j : ℕ) : ℝ :=
  (G.S * G.F / G.P * G.T j - (Quadrature.total (G.priorLo j) G.n : ℝ) / G.P *
    Dyadic.allowance G.h G.b G.c U.a U.m U.L) / G.b ^ 3

/-- The finite comparison is uniform over the common source shift. -/
theorem Spec.starting (hG : G.Spec) (hD : G.DecoderBounds) (h : G.Floors)
    {j : ℕ} (hj : j < 2) (z : ℝ) :
    Dyadic.Starting G.n (fun i ↦ G.x i + z) (G.prior j) G.h
      (G.b * (G.x 0 + z)) G.b G.c (G.S * G.F / G.P * G.T j) := by
  intro u hu hk f hf
  obtain ⟨A, B, hA, hl⟩ := hf.2
  choose! k hki using hk
  have hm : MonotoneOn k (Set.Iio G.n) := by
    intro i hi l hi' hil
    have he := hu hi hi' hil
    rw [hki i hi, hki l hi'] at he
    exact_mod_cast le_of_mul_le_mul_right (le_of_add_le_add_left he) hG.h_pos
  refine (G.row_bound hG hD hj (h j hj) z k hm f A B hf.1.measurable hA hl).trans_eq ?_
  exact sum_congr rfl fun i hi ↦ by rw [hki i (mem_range.mp hi)]

/-- A bound for the weighted sum of the two costs on an arbitrary real path. -/
theorem Comparison.row_le (U : G.Comparison) (hG : G.Spec) (hD : G.DecoderBounds)
    (h : G.Floors) {j : ℕ} (hj : j < 2) (z : ℝ) {g : ℝ → ℝ}
    (u : ℕ → ℝ) (hu : MonotoneOn u (Set.Iio G.n)) (hg : Dyadic.Admissible g) :
    U.value j ≤ ∑ i ∈ range G.n, G.prior j i *
      (G.factor * ((1 / 5 : ℝ) ^ 2 * (u i - (G.x i + z)) ^ 2) +
        U.eta * gaussianCondRisk g (u i)) := by
  have hmass : (Quadrature.total (G.priorLo j) G.n : ℝ) / G.P =
      ∑ i ∈ range G.n, G.prior j i := by
    rw [Quadrature.total_eq, Nat.cast_sum, sum_div]
    rfl
  rw [value, hmass]
  refine (Dyadic.weighted_rounding (fun _ hi ↦ (hG.prior_pos hj hi).le)
    hG.h_pos U.h_le U.b_ge hG.b_sq hG.c_nonneg U.q_nonneg U.q_le
    U.a_nonneg U.a_le U.m_nonneg U.damping U.cancel U.L_pos
    (hG.starting hD h hj z) hu hg).trans_eq ?_
  have hcoef : G.c / G.b = G.factor * (1 / 5 : ℝ) ^ 2 := by
    have hb := hG.b_pos
    unfold c
    field_simp
    ring
  exact sum_congr rfl fun i _ ↦ by rw [hcoef, mul_assoc G.factor]; rfl

/-- Two inequalities with complementary coefficients recover the original objective. -/
def Comparison.combine (U : G.Comparison) (V : H.Comparison) (j : ℕ) : ℝ :=
  ((V.eta - H.factor) * U.value j + (1 - U.eta) * V.value j) / (V.eta - H.factor * U.eta)

/-- Both comparisons apply to the same signals and decoder before taking any infimum. -/
theorem Comparison.combine_le (U : G.Comparison) (V : H.Comparison)
    (hG : G.Spec) (hD : G.DecoderBounds) (h : G.Floors)
    (hH : H.Spec) (hD' : H.DecoderBounds) (h' : H.Floors)
    (hn : H.n = G.n) (hx : H.x = G.x) (hp : H.prior = G.prior)
    (hf : G.factor = 1) (he : U.eta ≤ 1) (hc : H.factor < V.eta) :
    G.RealBounds (U.combine V) := by
  intro j hj z s hs g A B hg hA hl
  have had : Dyadic.Admissible g := ⟨hg, A, B, hA, hl⟩
  have hu := U.row_le hG hD h hj z s hs had
  have haux := V.row_le hH hD' h' hj z s (by rwa [hn]) had
  rw [hn, hx, hp] at haux
  rw [hf] at hu
  have hd : 0 < V.eta - H.factor * U.eta := by
    exact sub_pos.mpr (lt_of_le_of_lt (mul_le_of_le_one_right hH.factor_nonneg he) hc)
  rw [combine, div_le_iff₀' hd]
  refine (add_le_add (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hc.le))
    (mul_le_mul_of_nonneg_left haux (sub_nonneg.mpr he))).trans_eq ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  unfold stage1PointwiseCost
  ring

end

end Frontier.Benchmark.Generic.Grid
