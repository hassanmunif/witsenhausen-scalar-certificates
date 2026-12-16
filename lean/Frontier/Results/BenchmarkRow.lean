/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.BenchmarkCheckPrice
public import Frontier.Results.BenchmarkQuadrature

/-!
# A row of integer control and observation prices

The observation rule and the geometry may vary between rows. A lower
bound on one row only concerns integer paths for its own prices.
-/

@[expose] public section

namespace Frontier.Benchmark.Generic

/-- Parameters of a finite chain together with its integer pricing rules. -/
structure Row where
  /-- Number of decisions, with the first at stage zero. -/
  horizon : ℕ
  /-- Spacing between consecutive reference levels, in signal steps. -/
  gap : ℕ
  /-- The single code combining both kinds of overflow. -/
  over : ℕ
  /-- Maximum number of levels in one charged interval. -/
  p : ℕ
  /-- Integer control price of a symbol at a given stage. -/
  control : ℕ → ℕ → ℕ
  /-- Observation grid and directed mass bounds. -/
  q : Quadrature

/-- An interval containing an overflow has price zero. All other interval
prices use the actual offsets of the listed symbols. -/
def Row.prices (row : Row) : PriceData where
  horizon := row.horizon
  gap := row.gap
  over := row.over
  p := row.p
  control := row.control
  delta i block := if valid row.over block then row.q.delta i (offsetsOf row.gap block) else 0

end Frontier.Benchmark.Generic
