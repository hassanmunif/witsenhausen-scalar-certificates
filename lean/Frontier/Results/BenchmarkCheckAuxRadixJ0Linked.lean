/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.BenchmarkCheckAuxRadixJ0Part0
public import Frontier.Results.BenchmarkCheckAuxRadixJ0Part1
public import Frontier.Results.BenchmarkCheckAuxRadixJ0Part2
public import Frontier.Results.BenchmarkCheckAuxRadixJ0Part3
public import Frontier.Results.BenchmarkCheckAuxRadixJ0Part4

/-!
# Composing verified stages of residue 0

The packed path checker verifies the stages in reverse order.
The kernel checks every numerical comparison in the proof.
-/

@[expose] public section

set_option Elab.async false
set_option maxRecDepth 8192
-- Packed hexadecimal literals are single tokens.
set_option linter.style.longLine false

namespace Frontier.Benchmark.Generic
open Frontier.Benchmark.Generic.Check

namespace BenchmarkCheckAuxRadixJ0

/-- The terminal table imposes no conditions on earlier stages. -/
theorem step38 : BenchmarkCheckAuxJ0.S38.table.Proved (AuxData.row 0) 38 :=
  S38.proved

/-- Every continuation from stage 37 meets the corresponding verified bound. -/
theorem step37 : BenchmarkCheckAuxJ0.S37.table.Proved (AuxData.row 0) 37 :=
  S37.proved step38

/-- Every continuation from stage 36 meets the corresponding verified bound. -/
theorem step36 : BenchmarkCheckAuxJ0.S36.table.Proved (AuxData.row 0) 36 :=
  S36.proved step37

/-- Every continuation from stage 35 meets the corresponding verified bound. -/
theorem step35 : BenchmarkCheckAuxJ0.S35.table.Proved (AuxData.row 0) 35 :=
  S35.proved step36

/-- Every continuation from stage 34 meets the corresponding verified bound. -/
theorem step34 : BenchmarkCheckAuxJ0.S34.table.Proved (AuxData.row 0) 34 :=
  S34.proved step35

/-- Every continuation from stage 33 meets the corresponding verified bound. -/
theorem step33 : BenchmarkCheckAuxJ0.S33.table.Proved (AuxData.row 0) 33 :=
  S33.proved step34

/-- Every continuation from stage 32 meets the corresponding verified bound. -/
theorem step32 : BenchmarkCheckAuxJ0.S32.table.Proved (AuxData.row 0) 32 :=
  S32.proved step33

/-- Every continuation from stage 31 meets the corresponding verified bound. -/
theorem step31 : BenchmarkCheckAuxJ0.S31.table.Proved (AuxData.row 0) 31 :=
  S31.proved step32

/-- Every continuation from stage 30 meets the corresponding verified bound. -/
theorem step30 : BenchmarkCheckAuxJ0.S30.table.Proved (AuxData.row 0) 30 :=
  S30.proved step31

/-- Every continuation from stage 29 meets the corresponding verified bound. -/
theorem step29 : BenchmarkCheckAuxJ0.S29.table.Proved (AuxData.row 0) 29 :=
  S29.proved step30

/-- Every continuation from stage 28 meets the corresponding verified bound. -/
theorem step28 : BenchmarkCheckAuxJ0.S28.table.Proved (AuxData.row 0) 28 :=
  S28.proved step29

/-- Every continuation from stage 27 meets the corresponding verified bound. -/
theorem step27 : BenchmarkCheckAuxJ0.S27.table.Proved (AuxData.row 0) 27 :=
  S27.proved step28

/-- Every continuation from stage 26 meets the corresponding verified bound. -/
theorem step26 : BenchmarkCheckAuxJ0.S26.table.Proved (AuxData.row 0) 26 :=
  S26.proved step27

/-- Every continuation from stage 25 meets the corresponding verified bound. -/
theorem step25 : BenchmarkCheckAuxJ0.S25.table.Proved (AuxData.row 0) 25 :=
  S25.proved step26

/-- Every continuation from stage 24 meets the corresponding verified bound. -/
theorem step24 : BenchmarkCheckAuxJ0.S24.table.Proved (AuxData.row 0) 24 :=
  S24.proved step25

/-- Every continuation from stage 23 meets the corresponding verified bound. -/
theorem step23 : BenchmarkCheckAuxJ0.S23.table.Proved (AuxData.row 0) 23 :=
  S23.proved step24

/-- Every continuation from stage 22 meets the corresponding verified bound. -/
theorem step22 : BenchmarkCheckAuxJ0.S22.table.Proved (AuxData.row 0) 22 :=
  S22.proved step23

/-- Every continuation from stage 21 meets the corresponding verified bound. -/
theorem step21 : BenchmarkCheckAuxJ0.S21.table.Proved (AuxData.row 0) 21 :=
  S21.proved step22

/-- Every continuation from stage 20 meets the corresponding verified bound. -/
theorem step20 : BenchmarkCheckAuxJ0.S20.table.Proved (AuxData.row 0) 20 :=
  S20.proved step21

/-- Every continuation from stage 19 meets the corresponding verified bound. -/
theorem step19 : BenchmarkCheckAuxJ0.S19.table.Proved (AuxData.row 0) 19 :=
  S19.proved step20

/-- Every continuation from stage 18 meets the corresponding verified bound. -/
theorem step18 : BenchmarkCheckAuxJ0.S18.table.Proved (AuxData.row 0) 18 :=
  S18.proved step19

/-- Every continuation from stage 17 meets the corresponding verified bound. -/
theorem step17 : BenchmarkCheckAuxJ0.S17.table.Proved (AuxData.row 0) 17 :=
  S17.proved step18

/-- Every continuation from stage 16 meets the corresponding verified bound. -/
theorem step16 : BenchmarkCheckAuxJ0.S16.table.Proved (AuxData.row 0) 16 :=
  S16.proved step17

/-- Every continuation from stage 15 meets the corresponding verified bound. -/
theorem step15 : BenchmarkCheckAuxJ0.S15.table.Proved (AuxData.row 0) 15 :=
  S15.proved step16

/-- Every continuation from stage 14 meets the corresponding verified bound. -/
theorem step14 : BenchmarkCheckAuxJ0.S14.table.Proved (AuxData.row 0) 14 :=
  S14.proved step15

/-- Every continuation from stage 13 meets the corresponding verified bound. -/
theorem step13 : BenchmarkCheckAuxJ0.S13.table.Proved (AuxData.row 0) 13 :=
  S13.proved step14

/-- Every continuation from stage 12 meets the corresponding verified bound. -/
theorem step12 : BenchmarkCheckAuxJ0.S12.table.Proved (AuxData.row 0) 12 :=
  S12.proved step13

/-- Every continuation from stage 11 meets the corresponding verified bound. -/
theorem step11 : BenchmarkCheckAuxJ0.S11.table.Proved (AuxData.row 0) 11 :=
  S11.proved step12

/-- Every continuation from stage 10 meets the corresponding verified bound. -/
theorem step10 : BenchmarkCheckAuxJ0.S10.table.Proved (AuxData.row 0) 10 :=
  S10.proved step11

/-- Every continuation from stage 9 meets the corresponding verified bound. -/
theorem step9 : BenchmarkCheckAuxJ0.S9.table.Proved (AuxData.row 0) 9 :=
  S9.proved step10

/-- Every continuation from stage 8 meets the corresponding verified bound. -/
theorem step8 : BenchmarkCheckAuxJ0.S8.table.Proved (AuxData.row 0) 8 :=
  S8.proved step9

/-- Every continuation from stage 7 meets the corresponding verified bound. -/
theorem step7 : BenchmarkCheckAuxJ0.S7.table.Proved (AuxData.row 0) 7 :=
  S7.proved step8

/-- Every continuation from stage 6 meets the corresponding verified bound. -/
theorem step6 : BenchmarkCheckAuxJ0.S6.table.Proved (AuxData.row 0) 6 :=
  S6.proved step7

/-- Every continuation from stage 5 meets the corresponding verified bound. -/
theorem step5 : BenchmarkCheckAuxJ0.S5.table.Proved (AuxData.row 0) 5 :=
  S5.proved step6

/-- Every continuation from stage 4 meets the corresponding verified bound. -/
theorem step4 : BenchmarkCheckAuxJ0.S4.table.Proved (AuxData.row 0) 4 :=
  S4.proved step5

/-- Every continuation from stage 3 meets the corresponding verified bound. -/
theorem step3 : BenchmarkCheckAuxJ0.S3.table.Proved (AuxData.row 0) 3 :=
  S3.proved step4

/-- Every continuation from stage 2 meets the corresponding verified bound. -/
theorem step2 : BenchmarkCheckAuxJ0.S2.table.Proved (AuxData.row 0) 2 :=
  S2.proved step3

/-- Every continuation from stage 1 meets the corresponding verified bound. -/
theorem step1 : BenchmarkCheckAuxJ0.S1.table.Proved (AuxData.row 0) 1 :=
  S1.proved step2

/-- Every continuation from stage 0 meets the corresponding verified bound. -/
theorem step0 : BenchmarkCheckAuxJ0.S0.table.Proved (AuxData.row 0) 0 :=
  S0.proved step1

end BenchmarkCheckAuxRadixJ0
end Frontier.Benchmark.Generic
