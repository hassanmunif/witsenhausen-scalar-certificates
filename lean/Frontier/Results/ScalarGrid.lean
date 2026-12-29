/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.ScalarRows
public import Frontier.Results.BenchmarkCheckOffset
public import Frontier.Results.BenchmarkScoreTrial

/-!
# A finite integer test for a scalar row inequality

The test visits at most `over + 1` children at each of `horizon` stages.
The equivalence with a lower bound on runs lets a compressed Bellman proof
certify the same Boolean result without evaluating the exhaustive recursion.
Only one of the two prior vectors of a grid is needed.
-/

@[expose] public section

open Finset Witsenhausen Frontier.Benchmark Frontier.Benchmark.Generic

namespace Paper5

/-- The ordering test includes the exceptional overflow symbol. -/
@[instance_reducible] def legalDec (d : PriceData) (i : ℕ) (c : List ℕ) (x : ℕ) :
    Decidable (d.legal i c x) := by
  cases c <;> unfold PriceData.legal <;> infer_instance

attribute [local instance] legalDec

/-- Check the outstanding lower bound on a subtree of a given depth. A legal
move reduces the target by its integer price, with subtraction truncated at zero. -/
def checkFrom (d : PriceData) : ℕ → ℕ → List ℕ → ℕ → Bool
  | 0, _, _, target => decide (target = 0)
  | fuel + 1, i, c, target =>
      Check.Offset.allBelow (fun x ↦ if d.legal i c x then
        checkFrom d fuel (i + 1) (x :: c) (target - d.price i c x)
        else true) (d.over + 1)

/-- An executable test using only bounded branching and integer arithmetic. -/
def checkFloor (d : PriceData) (target : ℕ) : Bool :=
  checkFrom d d.horizon 0 [] target

private theorem checkFrom_iff {d : PriceData} {fuel i : ℕ} {c : List ℕ} {target : ℕ}
    (he : d.horizon = i + fuel) :
    checkFrom d fuel i c target = true ↔ ∀ v, d.chain.Run i c v → target ≤ v := by
  induction fuel generalizing i c target with
  | zero =>
    have hi : i = d.horizon := by omega
    subst i
    rw [checkFrom, decide_eq_true_eq]
    constructor
    · rintro rfl v _
      exact Nat.zero_le v
    · intro h
      exact Nat.eq_zero_of_le_zero (h 0 (.done c))
  | succ fuel ih =>
    have hi : i < d.chain.horizon := by change i < d.horizon; omega
    have hn : d.horizon = i + 1 + fuel := by omega
    rw [checkFrom, Check.Offset.allBelow_iff]
    constructor
    · intro h v r
      cases r with
      | done => exact False.elim ((Nat.lt_irrefl _) hi)
      | @step _ _ x w _ hx r =>
        have hl : d.legal i c x := hx
        have hh := h x (Nat.lt_succ_of_le hl.1)
        rw [ite_eq_left hl, ih hn] at hh
        have hw := hh w r
        change target ≤ d.price i c x + w
        omega
    · intro h x _
      split
      · rename_i hx
        rw [ih hn]
        intro v r
        have hw : target ≤ d.price i c x + v := h _ (.step hi hx r)
        omega
      · rfl

/-- A compressed certificate establishing the right side can discharge the
finite test without expanding the full tree. -/
theorem checkFloor_iff {d : PriceData} {target : ℕ} :
    checkFloor d target = true ↔ ∀ v, d.chain.Run 0 [] v → target ≤ v :=
  checkFrom_iff (by simp)

variable {G : Grid} {j : ℕ}

private theorem start_of_check (H : G.Spec) (HD : G.DecoderBounds) (hj : j < 2)
    (h : checkFloor (G.row j).prices (G.T j) = true) :
    Dyadic.Starting G.n G.x (G.prior j) G.h (G.b * G.x 0) G.b G.c
      (G.S * G.F / G.P * G.T j) := by
  intro u hu hk f hf
  obtain ⟨A, B, hA, hl⟩ := hf.2
  choose! k hki using hk
  have hm : MonotoneOn k (Set.Iio G.n) := by
    intro i hi l hi' hil
    have he := hu hi hi' hil
    rw [hki i hi, hki l hi'] at he
    exact_mod_cast le_of_mul_le_mul_right (le_of_add_le_add_left he) H.h_pos
  have hh := G.row_bound H HD hj (checkFloor_iff.mp h) 0 k hm f A B hf.1.measurable hA hl
  simp only [add_zero] at hh
  exact hh.trans_eq (sum_congr rfl fun i hi ↦ by rw [hki i (mem_range.mp hi)])

/-- A single finite test implies the compensated comparison for every ordered
real list and admissible decoder, for any kernel with a sampling theorem. -/
theorem row_of_grid_decoder (U : G.Comparison) (H : G.Spec) (HD : G.DecoderBounds)
    (hj : j < 2) (h : checkFloor (G.row j).prices (G.T j) = true) :
    RowBound G.n G.x (fun i ↦ G.factor / 25 * G.prior j i)
      (fun i ↦ U.eta * G.prior j i) (U.value j) := by
  intro s hs g hg
  have hmass : (Quadrature.total (G.priorLo j) G.n : ℝ) / G.P =
      ∑ i ∈ range G.n, G.prior j i := by
    rw [Quadrature.total_eq, Nat.cast_sum, sum_div]
    rfl
  rw [Grid.Comparison.value, hmass]
  refine (Dyadic.weighted_rounding (fun _ hi ↦ (H.prior_pos hj hi).le)
    H.h_pos U.h_le U.b_ge H.b_sq H.c_nonneg U.q_nonneg U.q_le
    U.a_nonneg U.a_le U.m_nonneg U.damping U.cancel U.L_pos
    (start_of_check H HD hj h) hs hg).trans_eq ?_
  have hc : G.c / G.b = G.factor / 25 := by
    have hb := H.b_pos
    unfold Grid.c
    field_simp
  refine sum_congr rfl fun i _ ↦ ?_
  rw [hc, Grid.Comparison.eta]
  ring

/-- For either specified sampling rule the only path hypothesis is a finite
Boolean test on the chosen prior. No source envelope or second row is needed. -/
theorem row_of_grid (U : G.Comparison) (H : G.Spec)
    (hker : G.rule = none ∨ G.rule = some (Quartic.rho (G.h / G.M)))
    (hj : j < 2) (h : checkFloor (G.row j).prices (G.T j) = true) :
    RowBound G.n G.x (fun i ↦ G.factor / 25 * G.prior j i)
      (fun i ↦ U.eta * G.prior j i) (U.value j) := by
  apply row_of_grid_decoder U H _ hj h
  rcases hker with h₀ | h₁
  · exact G.gaussian_decoder H h₀
  · exact G.quartic_decoder h₁

/-- The compensated parameters used by the two example grids work at every
step at most one with lattice control coefficient at most one. -/
noncomputable def sharpComparison (H : G.Spec) (hh : G.h ≤ 1) (hc : G.c ≤ 1) :
    G.Comparison := by
  have ht : 0 ≤ G.t := by unfold Grid.t; positivity
  have ht' : G.t ≤ 1 / 12 := by
    unfold Grid.t
    nlinarith only [H.h_pos, hh]
  have hb' : 1 ≤ G.b ^ 2 := H.b_sq.trans
    (mul_le_of_le_one_right (sq_nonneg _) (sub_le_self _ ht))
  have hb : 1 ≤ G.b := by nlinarith only [hb', H.b_pos]
  have hd : 0 < ScoreTrial.den G := by
    unfold ScoreTrial.den
    nlinarith only [ht, ht']
  have hd' : ScoreTrial.den G ≤ 2 := by
    unfold ScoreTrial.den
    nlinarith only [ht', sq_nonneg G.t]
  have hp : 0 ≤ Dyadic.credit G.h (1 - G.c) := by
    change 0 ≤ (1 - G.c) * (1 - 4 * G.t)
    exact mul_nonneg (sub_nonneg.mpr hc) (by linarith only [ht'])
  have hu : Dyadic.credit G.h (1 - G.c) ≤ 1 := by
    change (1 - G.c) * (1 - 4 * G.t) ≤ 1
    exact (mul_le_of_le_one_right (sub_nonneg.mpr hc) (by linarith only [ht])).trans
      (sub_le_self _ H.c_nonneg)
  refine ScoreTrial.test G H hh hb hc hd (mul_nonneg (mul_nonneg hp ht) hd.le) ?_
  exact (mul_le_mul (mul_le_mul hu ht' ht zero_le_one) hd' hd.le (by norm_num)).trans
    (by norm_num)

/-- In the standard compensated comparison all the extra side conditions on
the rounding parameters are scalar inequalities in the mesh and control price. -/
theorem row_of_sharp_grid (H : G.Spec) (hh : G.h ≤ 1) (hc : G.c ≤ 1)
    (hker : G.rule = none ∨ G.rule = some (Quartic.rho (G.h / G.M)))
    (hj : j < 2) (h : checkFloor (G.row j).prices (G.T j) = true) :
    let U := sharpComparison H hh hc
    RowBound G.n G.x (fun i ↦ G.factor / 25 * G.prior j i)
      (fun i ↦ U.eta * G.prior j i) (U.value j) :=
  row_of_grid (sharpComparison H hh hc) H hker hj h

end Paper5
