/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.BenchmarkCheckRadixJ1Part0
public import Frontier.Results.BenchmarkCheckRadixJ1Part1
public import Frontier.Results.BenchmarkCheckRadixJ1Part2
public import Frontier.Results.BenchmarkCheckRadixJ1Part3
public import Frontier.Results.BenchmarkCheckRadixJ1Part4
public import Frontier.Results.BenchmarkCheckRadixJ1Part5
public import Frontier.Results.BenchmarkCheckRadixJ1Part6
public import Frontier.Results.BenchmarkCheckRadixJ1Part7
public import Frontier.Results.BenchmarkCheckRadixJ1Part8
public import Frontier.Results.BenchmarkCheckRadixJ1Part9
public import Frontier.Results.BenchmarkCheckRadixJ1Part10
public import Frontier.Results.BenchmarkCheckRadixJ1Part11
public import Frontier.Results.BenchmarkCheckRadixJ1Part12
public import Frontier.Results.BenchmarkCheckRadixJ1Part13
public import Frontier.Results.BenchmarkCheckRadixJ1Part14
public import Frontier.Results.BenchmarkCheckRadixJ1Part15
public import Frontier.Results.BenchmarkCheckRadixJ1Part16
public import Frontier.Results.BenchmarkCheckRadixJ1Part17
public import Frontier.Results.BenchmarkCheckRadixJ1Part18
public import Frontier.Results.BenchmarkCheckRadixJ1Part19
public import Frontier.Results.BenchmarkCheckRadixJ1Part20
public import Frontier.Results.BenchmarkCheckRadixJ1Part21
public import Frontier.Results.BenchmarkCheckRadixJ1Part22
public import Frontier.Results.BenchmarkCheckRadixJ1Part23
public import Frontier.Results.BenchmarkCheckRadixJ1Part24
public import Frontier.Results.BenchmarkCheckRadixJ1Part25
public import Frontier.Results.BenchmarkCheckRadixJ1Part26
public import Frontier.Results.BenchmarkCheckRadixJ1Part27
public import Frontier.Results.BenchmarkCheckRadixJ1Part28
public import Frontier.Results.BenchmarkCheckRadixJ1Part29
public import Frontier.Results.BenchmarkCheckRadixJ1Part30
public import Frontier.Results.BenchmarkCheckRadixJ1Part31

/-!
# Composing verified stages of residue 1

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

namespace BenchmarkCheckRadixJ1

/-- The terminal table imposes no conditions on earlier stages. -/
theorem step38 : BenchmarkCheckQuarticJ1.S38.table.Proved (QuarticData.row 1) 38 :=
  S38.proved

/-- Every continuation from stage 37 meets the corresponding verified bound. -/
theorem step37 : BenchmarkCheckQuarticJ1.S37.table.Proved (QuarticData.row 1) 37 :=
  S37.proved step38

/-- Every continuation from stage 36 meets the corresponding verified bound. -/
theorem step36 : BenchmarkCheckQuarticJ1.S36.table.Proved (QuarticData.row 1) 36 :=
  S36.proved step37

/-- Every continuation from stage 35 meets the corresponding verified bound. -/
theorem step35 : BenchmarkCheckQuarticJ1.S35.table.Proved (QuarticData.row 1) 35 :=
  S35.proved step36

/-- Every continuation from stage 34 meets the corresponding verified bound. -/
theorem step34 : BenchmarkCheckQuarticJ1.S34.table.Proved (QuarticData.row 1) 34 :=
  S34.proved step35

/-- Every continuation from stage 33 meets the corresponding verified bound. -/
theorem step33 : BenchmarkCheckQuarticJ1.S33.table.Proved (QuarticData.row 1) 33 :=
  S33.proved step34

/-- Every continuation from stage 32 meets the corresponding verified bound. -/
theorem step32 : BenchmarkCheckQuarticJ1.S32.table.Proved (QuarticData.row 1) 32 :=
  S32.proved step33

/-- Every continuation from stage 31 meets the corresponding verified bound. -/
theorem step31 : BenchmarkCheckQuarticJ1.S31.table.Proved (QuarticData.row 1) 31 :=
  S31.proved step32

/-- Every continuation from stage 30 meets the corresponding verified bound. -/
theorem step30 : BenchmarkCheckQuarticJ1.S30.table.Proved (QuarticData.row 1) 30 :=
  S30.proved step31

/-- Every continuation from stage 29 meets the corresponding verified bound. -/
theorem step29 : BenchmarkCheckQuarticJ1.S29.table.Proved (QuarticData.row 1) 29 :=
  S29.proved step30

/-- Every continuation from stage 28 meets the corresponding verified bound. -/
theorem step28 : BenchmarkCheckQuarticJ1.S28.table.Proved (QuarticData.row 1) 28 :=
  S28.proved step29

/-- Every continuation from stage 27 meets the corresponding verified bound. -/
theorem step27 : BenchmarkCheckQuarticJ1.S27.table.Proved (QuarticData.row 1) 27 :=
  S27.proved step28

/-- Every continuation from stage 26 meets the corresponding verified bound. -/
theorem step26 : BenchmarkCheckQuarticJ1.S26.table.Proved (QuarticData.row 1) 26 :=
  S26.proved step27

/-- Every continuation from stage 25 meets the corresponding verified bound. -/
theorem step25 : BenchmarkCheckQuarticJ1.S25.table.Proved (QuarticData.row 1) 25 :=
  S25.proved step26

/-- Every continuation from stage 24 meets the corresponding verified bound. -/
theorem step24 : BenchmarkCheckQuarticJ1.S24.table.Proved (QuarticData.row 1) 24 :=
  S24.proved step25

/-- Every continuation from stage 23 meets the corresponding verified bound. -/
theorem step23 : BenchmarkCheckQuarticJ1.S23.table.Proved (QuarticData.row 1) 23 :=
  S23.proved step24

/-- Every continuation from stage 22 meets the corresponding verified bound. -/
theorem step22 : BenchmarkCheckQuarticJ1.S22.table.Proved (QuarticData.row 1) 22 :=
  S22.proved step23

/-- Every continuation from stage 21 meets the corresponding verified bound. -/
theorem step21 : BenchmarkCheckQuarticJ1.S21.table.Proved (QuarticData.row 1) 21 :=
  S21.proved step22

/-- Every continuation from stage 20 meets the corresponding verified bound. -/
theorem step20 : BenchmarkCheckQuarticJ1.S20.table.Proved (QuarticData.row 1) 20 :=
  S20.proved step21

/-- Every continuation from stage 19 meets the corresponding verified bound. -/
theorem step19 : BenchmarkCheckQuarticJ1.S19.table.Proved (QuarticData.row 1) 19 :=
  S19.proved step20

/-- Every continuation from stage 18 meets the corresponding verified bound. -/
theorem step18 : BenchmarkCheckQuarticJ1.S18.table.Proved (QuarticData.row 1) 18 :=
  S18.proved step19

/-- Every continuation from stage 17 meets the corresponding verified bound. -/
theorem step17 : BenchmarkCheckQuarticJ1.S17.table.Proved (QuarticData.row 1) 17 :=
  S17.proved step18

/-- Every continuation from stage 16 meets the corresponding verified bound. -/
theorem step16 : BenchmarkCheckQuarticJ1.S16.table.Proved (QuarticData.row 1) 16 :=
  S16.proved step17

/-- Every continuation from stage 15 meets the corresponding verified bound. -/
theorem step15 : BenchmarkCheckQuarticJ1.S15.table.Proved (QuarticData.row 1) 15 :=
  S15.proved step16

/-- Every continuation from stage 14 meets the corresponding verified bound. -/
theorem step14 : BenchmarkCheckQuarticJ1.S14.table.Proved (QuarticData.row 1) 14 :=
  S14.proved step15

/-- Every continuation from stage 13 meets the corresponding verified bound. -/
theorem step13 : BenchmarkCheckQuarticJ1.S13.table.Proved (QuarticData.row 1) 13 :=
  S13.proved step14

/-- Every continuation from stage 12 meets the corresponding verified bound. -/
theorem step12 : BenchmarkCheckQuarticJ1.S12.table.Proved (QuarticData.row 1) 12 :=
  S12.proved step13

/-- Every continuation from stage 11 meets the corresponding verified bound. -/
theorem step11 : BenchmarkCheckQuarticJ1.S11.table.Proved (QuarticData.row 1) 11 :=
  S11.proved step12

/-- Every continuation from stage 10 meets the corresponding verified bound. -/
theorem step10 : BenchmarkCheckQuarticJ1.S10.table.Proved (QuarticData.row 1) 10 :=
  S10.proved step11

/-- Every continuation from stage 9 meets the corresponding verified bound. -/
theorem step9 : BenchmarkCheckQuarticJ1.S9.table.Proved (QuarticData.row 1) 9 :=
  S9.proved step10

/-- Every continuation from stage 8 meets the corresponding verified bound. -/
theorem step8 : BenchmarkCheckQuarticJ1.S8.table.Proved (QuarticData.row 1) 8 :=
  S8.proved step9

/-- Every continuation from stage 7 meets the corresponding verified bound. -/
theorem step7 : BenchmarkCheckQuarticJ1.S7.table.Proved (QuarticData.row 1) 7 :=
  S7.proved step8

/-- Every continuation from stage 6 meets the corresponding verified bound. -/
theorem step6 : BenchmarkCheckQuarticJ1.S6.table.Proved (QuarticData.row 1) 6 :=
  S6.proved step7

/-- Every continuation from stage 5 meets the corresponding verified bound. -/
theorem step5 : BenchmarkCheckQuarticJ1.S5.table.Proved (QuarticData.row 1) 5 :=
  S5.proved step6

/-- Every continuation from stage 4 meets the corresponding verified bound. -/
theorem step4 : BenchmarkCheckQuarticJ1.S4.table.Proved (QuarticData.row 1) 4 :=
  S4.proved step5

/-- Every continuation from stage 3 meets the corresponding verified bound. -/
theorem step3 : BenchmarkCheckQuarticJ1.S3.table.Proved (QuarticData.row 1) 3 :=
  S3.proved step4

/-- Every continuation from stage 2 meets the corresponding verified bound. -/
theorem step2 : BenchmarkCheckQuarticJ1.S2.table.Proved (QuarticData.row 1) 2 :=
  S2.proved step3

/-- Every continuation from stage 1 meets the corresponding verified bound. -/
theorem step1 : BenchmarkCheckQuarticJ1.S1.table.Proved (QuarticData.row 1) 1 :=
  S1.proved step2

/-- Every continuation from stage 0 meets the corresponding verified bound. -/
theorem step0 : BenchmarkCheckQuarticJ1.S0.table.Proved (QuarticData.row 1) 0 :=
  S0.proved step1

end BenchmarkCheckRadixJ1
end Frontier.Benchmark.Generic
