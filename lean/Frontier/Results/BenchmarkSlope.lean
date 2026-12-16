/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Integral of a nonnegative derivative with bounded primitive

The fundamental theorem of calculus bounds the integral on every symmetric
interval. An exhaustion of the line gives integrability and the same bound
on the whole line without requiring continuity of the derivative.
-/

public section

open Filter MeasureTheory Set

namespace Frontier.Benchmark.Truncation

/-- A nonnegative derivative of a function taking values in `[-1, 1]`
is integrable on the real line with integral at most two. -/
theorem integral_of_bounded_primitive {F f : ℝ → ℝ} (hd : ∀ x, HasDerivAt F (f x) x)
    (hb : ∀ x, F x ∈ Set.Icc (-1 : ℝ) 1) (hn : ∀ x, 0 ≤ f x) :
    Integrable f volume ∧ (∫ x, f x) ≤ 2 := by
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hi (r : ℝ) : IntegrableOn f (Ioc (-r) r) :=
    intervalIntegral.integrableOn_deriv_of_nonneg hc.continuousOn
      (fun x _ => hd x) (fun x _ => hn x)
  have bound : ∀ᶠ r : ℝ in atTop, (∫ x in Ioc (-r) r, f x) ≤ 2 := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    have hle : -r ≤ r := neg_le_self hr
    rw [← intervalIntegral.integral_of_le hle,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mpr (hi r))]
    exact (sub_le_sub (hb r).2 (hb (-r)).1).trans (by norm_num)
  have cover : AECover volume atTop (fun r : ℝ => Ioc (-r) r) :=
    aecover_Ioc tendsto_neg_atTop_atBot tendsto_id
  have hf := cover.integrable_of_integral_bounded_of_nonneg_ae 2 hi (ae_of_all _ hn) bound
  exact ⟨hf, le_of_tendsto (cover.integral_tendsto_of_countably_generated hf) bound⟩

end Frontier.Benchmark.Truncation
