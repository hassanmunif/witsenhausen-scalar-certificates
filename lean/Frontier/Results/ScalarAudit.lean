/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.ScalarMath
public import Frontier.Results.ScalarExample

/-!
# Complete verification of the scalar certificates

The main mathematical audit is in `ScalarMath`. Here we check the path
proofs and the numerical applications without any path hypotheses.
-/

public section

set_option linter.hashCommand false

/-- info: 'Paper5.fine_floors'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Paper5.fine_floors

/-- info: 'Paper5.coarse_floors'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Paper5.coarse_floors

/-- info: 'Paper5.Example.accepts_lower'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Paper5.Example.accepts_lower

/-- info: 'Paper5.Example.at_five'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Paper5.Example.at_five

/-- info: 'Paper5.Example.at_six'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Paper5.Example.at_six

/-- info: 'Paper5.benchmark'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Paper5.benchmark

/-- info: 'Paper5.six_policy'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Paper5.six_policy

/-- info: 'Paper5.Application.interval_lower'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Paper5.Application.interval_lower

/-- info: 'Paper5.interval_certificate'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Paper5.interval_certificate
