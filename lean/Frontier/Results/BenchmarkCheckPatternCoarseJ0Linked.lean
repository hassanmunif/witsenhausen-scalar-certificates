/-
Copyright (c) 2026 control_lean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Frontier.Results.BenchmarkCheckPattern
public import Frontier.Results.BenchmarkCheckPatternCoarseJ0Mass
public import Frontier.Results.BenchmarkCheckPatternCoarseJ0Table0
public import Frontier.Results.BenchmarkCheckPatternCoarseJ0Table1
public import Frontier.Results.BenchmarkCheckPatternCoarseJ0Price0
public import Frontier.Results.BenchmarkCheckPatternCoarseJ0Price1
public import Frontier.Results.BenchmarkCheckPatternCoarseJ0Price2
public import Frontier.Results.BenchmarkCheckPatternCoarseJ0Moves0
public import Frontier.Results.BenchmarkCheckPatternCoarseJ0Moves1
public import Frontier.Results.BenchmarkCheckPatternCoarseJ0Moves2

/-!
# Composing verified stages of residue 0

The stages are combined in reverse order.
The kernel checks every comparison.
-/

@[expose] public section

set_option Elab.async false
set_option maxRecDepth 8192
-- Packed hexadecimal literals are single tokens.
set_option linter.style.longLine false

namespace Frontier.Benchmark.Generic
open Frontier.Benchmark.Generic.Check Check.Offset Check.Pattern

namespace BenchmarkCheckPatternCoarseJ0

/-- Nothing is claimed after the last stage. -/
theorem step39 : Proved (AuxData.row 0) 39 here39 0 0 := Proved.none

/-- All prices of stage 38. -/
theorem prices38 : Prices (AuxData.row 0) 38 tab38 0 115 :=
  (show Prices (AuxData.row 0) 38 tab38 0 1 from Prices.first (by decide +kernel) (by decide +kernel))
    |>.append prices38_1

/-- What the moves of stage 38 rely on. -/
theorem known38 : Tree.Known (AuxData.row 0) 38 here39 tab38 114 0 Coarse.H Coarse.O E38 Coarse.bad Coarse.full 3959108 :=
  step39.known Coarse.layout (by decide +kernel) prices38 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Every history at stage 38 meets the bound. -/
theorem rooted38 : Offset.Rooted (AuxData.row 0) 38 0 := step39.root known38 (by decide +kernel) (by decide +kernel)

/-- Every continuation from stage 38 meets the corresponding verified bound. -/
theorem step38 : Proved (AuxData.row 0) 38 here38 26 0 :=
  Rows.proved ((rows38_0 known38 :
    Rows (AuxData.row 0) 38 here38 0 27)) rooted38 (by decide +kernel)

/-- All prices of stage 37. -/
theorem prices37 : Prices (AuxData.row 0) 37 tab37 0 213 :=
  (show Prices (AuxData.row 0) 37 tab37 0 1 from Prices.first (by decide +kernel) (by decide +kernel))
    |>.append prices37_1

/-- What the moves of stage 37 rely on. -/
theorem known37 : Tree.Known (AuxData.row 0) 37 here38 tab37 212 26 Coarse.H Coarse.O E37 Coarse.bad Coarse.full 8176798 :=
  step38.known Coarse.layout (by decide +kernel) prices37 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Every history at stage 37 meets the bound. -/
theorem rooted37 : Offset.Rooted (AuxData.row 0) 37 0 := step38.root known37 (by decide +kernel) (by decide +kernel)

/-- Every continuation from stage 37 meets the corresponding verified bound. -/
theorem step37 : Proved (AuxData.row 0) 37 here37 59 0 :=
  Rows.proved ((rows37_0 known37 :
    Rows (AuxData.row 0) 37 here37 0 60)) rooted37 (by decide +kernel)

/-- All prices of stage 36. -/
theorem prices36 : Prices (AuxData.row 0) 36 tab36 0 402 :=
  (show Prices (AuxData.row 0) 36 tab36 0 1 from Prices.first (by decide +kernel) (by decide +kernel))
    |>.append prices36_1

/-- What the moves of stage 36 rely on. -/
theorem known36 : Tree.Known (AuxData.row 0) 36 here37 tab36 401 59 Coarse.H Coarse.O E36 Coarse.bad Coarse.full 16220554 :=
  step37.known Coarse.layout (by decide +kernel) prices36 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Every history at stage 36 meets the bound. -/
theorem rooted36 : Offset.Rooted (AuxData.row 0) 36 0 := step37.root known36 (by decide +kernel) (by decide +kernel)

/-- Every continuation from stage 36 meets the corresponding verified bound. -/
theorem step36 : Proved (AuxData.row 0) 36 here36 132 0 :=
  Rows.proved ((rows36_0 known36 :
    Rows (AuxData.row 0) 36 here36 0 133)) rooted36 (by decide +kernel)

/-- All prices of stage 35. -/
theorem prices35 : Prices (AuxData.row 0) 35 tab35 0 683 :=
  (show Prices (AuxData.row 0) 35 tab35 0 1 from Prices.first (by decide +kernel) (by decide +kernel))
    |>.append prices35_1

/-- What the moves of stage 35 rely on. -/
theorem known35 : Tree.Known (AuxData.row 0) 35 here36 tab35 682 132 Coarse.H Coarse.O E35 Coarse.bad Coarse.full 30906173 :=
  step36.known Coarse.layout (by decide +kernel) prices35 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Every history at stage 35 meets the bound. -/
theorem rooted35 : Offset.Rooted (AuxData.row 0) 35 933500 := step36.root known35 (by decide +kernel) (by decide +kernel)

/-- Every continuation from stage 35 meets the corresponding verified bound. -/
theorem step35 : Proved (AuxData.row 0) 35 here35 235 933500 :=
  Rows.proved ((rows35_0 known35 :
    Rows (AuxData.row 0) 35 here35 0 236)) rooted35 (by decide +kernel)

/-- All prices of stage 34. -/
theorem prices34 : Prices (AuxData.row 0) 34 tab34 0 1000 :=
  (show Prices (AuxData.row 0) 34 tab34 0 1 from Prices.first (by decide +kernel) (by decide +kernel))
    |>.append prices34_1

/-- What the moves of stage 34 rely on. -/
theorem known34 : Tree.Known (AuxData.row 0) 34 here35 tab34 999 235 Coarse.H Coarse.O E34 Coarse.bad Coarse.full 57495211 :=
  step35.known Coarse.layout (by decide +kernel) prices34 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Every history at stage 34 meets the bound. -/
theorem rooted34 : Offset.Rooted (AuxData.row 0) 34 4773198 := step35.root known34 (by decide +kernel) (by decide +kernel)

/-- Every continuation from stage 34 meets the corresponding verified bound. -/
theorem step34 : Proved (AuxData.row 0) 34 here34 387 4773198 :=
  Rows.proved ((rows34_0 known34 :
    Rows (AuxData.row 0) 34 here34 0 388)) rooted34 (by decide +kernel)

/-- All prices of stage 33. -/
theorem prices33 : Prices (AuxData.row 0) 33 tab33 0 1339 :=
  (show Prices (AuxData.row 0) 33 tab33 0 1 from Prices.first (by decide +kernel) (by decide +kernel))
    |>.append prices33_1

/-- What the moves of stage 33 rely on. -/
theorem known33 : Tree.Known (AuxData.row 0) 33 here34 tab33 1338 387 Coarse.H Coarse.O E33 Coarse.bad Coarse.full 104198786 :=
  step34.known Coarse.layout (by decide +kernel) prices33 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Every history at stage 33 meets the bound. -/
theorem rooted33 : Offset.Rooted (AuxData.row 0) 33 11921863 := step34.root known33 (by decide +kernel) (by decide +kernel)

/-- Every continuation from stage 33 meets the corresponding verified bound. -/
theorem step33 : Proved (AuxData.row 0) 33 here33 544 11921863 :=
  Rows.proved ((rows33_0 known33 :
    Rows (AuxData.row 0) 33 here33 0 545)) rooted33 (by decide +kernel)

/-- All prices of stage 32. -/
theorem prices32 : Prices (AuxData.row 0) 32 tab32 0 1702 :=
  (show Prices (AuxData.row 0) 32 tab32 0 1 from Prices.first (by decide +kernel) (by decide +kernel))
    |>.append prices32_1

/-- What the moves of stage 32 rely on. -/
theorem known32 : Tree.Known (AuxData.row 0) 32 here33 tab32 1701 544 Coarse.H Coarse.O E32 Coarse.bad Coarse.full 179791706 :=
  step33.known Coarse.layout (by decide +kernel) prices32 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Every history at stage 32 meets the bound. -/
theorem rooted32 : Offset.Rooted (AuxData.row 0) 32 25586166 := step33.root known32 (by decide +kernel) (by decide +kernel)

/-- Every continuation from stage 32 meets the corresponding verified bound. -/
theorem step32 : Proved (AuxData.row 0) 32 here32 709 25586166 :=
  Rows.proved ((rows32_0 known32 :
    Rows (AuxData.row 0) 32 here32 0 710)) rooted32 (by decide +kernel)

/-- All prices of stage 31. -/
theorem prices31 : Prices (AuxData.row 0) 31 tab31 0 1842 :=
  (show Prices (AuxData.row 0) 31 tab31 0 1 from Prices.first (by decide +kernel) (by decide +kernel))
    |>.append prices31_1

/-- What the moves of stage 31 rely on. -/
theorem known31 : Tree.Known (AuxData.row 0) 31 here32 tab31 1841 709 Coarse.H Coarse.O E31 Coarse.bad Coarse.full 297822839 :=
  step32.known Coarse.layout (by decide +kernel) prices31 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Every history at stage 31 meets the bound. -/
theorem rooted31 : Offset.Rooted (AuxData.row 0) 31 47498988 := step32.root known31 (by decide +kernel) (by decide +kernel)

/-- Every continuation from stage 31 meets the corresponding verified bound. -/
theorem step31 : Proved (AuxData.row 0) 31 here31 774 47498988 :=
  Rows.proved ((rows31_0 known31 :
    Rows (AuxData.row 0) 31 here31 0 775)) rooted31 (by decide +kernel)

/-- All prices of stage 30. -/
theorem prices30 : Prices (AuxData.row 0) 30 tab30 0 1927 :=
  (show Prices (AuxData.row 0) 30 tab30 0 1 from Prices.first (by decide +kernel) (by decide +kernel))
    |>.append prices30_1

/-- What the moves of stage 30 rely on. -/
theorem known30 : Tree.Known (AuxData.row 0) 30 here31 tab30 1926 774 Coarse.H Coarse.O E30 Coarse.bad Coarse.full 471552376 :=
  step31.known Coarse.layout (by decide +kernel) prices30 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Every history at stage 30 meets the bound. -/
theorem rooted30 : Offset.Rooted (AuxData.row 0) 30 90533367 := step31.root known30 (by decide +kernel) (by decide +kernel)

/-- Every continuation from stage 30 meets the corresponding verified bound. -/
theorem step30 : Proved (AuxData.row 0) 30 here30 807 90533367 :=
  Rows.proved ((rows30_0 known30 :
    Rows (AuxData.row 0) 30 here30 0 808)) rooted30 (by decide +kernel)

/-- All prices of stage 29. -/
theorem prices29 : Prices (AuxData.row 0) 29 tab29 0 1941 :=
  (show Prices (AuxData.row 0) 29 tab29 0 1 from Prices.first (by decide +kernel) (by decide +kernel))
    |>.append prices29_1

/-- What the moves of stage 29 rely on. -/
theorem known29 : Tree.Known (AuxData.row 0) 29 here30 tab29 1940 807 Coarse.H Coarse.O E29 Coarse.bad Coarse.full 724979730 :=
  step30.known Coarse.layout (by decide +kernel) prices29 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Every history at stage 29 meets the bound. -/
theorem rooted29 : Offset.Rooted (AuxData.row 0) 29 155965472 := step30.root known29 (by decide +kernel) (by decide +kernel)

/-- Every continuation from stage 29 meets the corresponding verified bound. -/
theorem step29 : Proved (AuxData.row 0) 29 here29 865 155965472 :=
  Rows.proved ((rows29_0 known29 :
    Rows (AuxData.row 0) 29 here29 0 866)) rooted29 (by decide +kernel)

/-- All prices of stage 28. -/
theorem prices28 : Prices (AuxData.row 0) 28 tab28 0 1932 :=
  (show Prices (AuxData.row 0) 28 tab28 0 1 from Prices.first (by decide +kernel) (by decide +kernel))
    |>.append prices28_1
    |>.append prices28_379

/-- What the moves of stage 28 rely on. -/
theorem known28 : Tree.Known (AuxData.row 0) 28 here29 tab28 1931 865 Coarse.H Coarse.O E28 Coarse.bad Coarse.full 1067703857 :=
  step29.known Coarse.layout (by decide +kernel) prices28 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Every history at stage 28 meets the bound. -/
theorem rooted28 : Offset.Rooted (AuxData.row 0) 28 250584934 := step29.root known28 (by decide +kernel) (by decide +kernel)

/-- Every continuation from stage 28 meets the corresponding verified bound. -/
theorem step28 : Proved (AuxData.row 0) 28 here28 870 250584934 :=
  Rows.proved ((rows28_0 known28 :
    Rows (AuxData.row 0) 28 here28 0 871)) rooted28 (by decide +kernel)

/-- All prices of stage 27. -/
theorem prices27 : Prices (AuxData.row 0) 27 tab27 0 1924 :=
  (show Prices (AuxData.row 0) 27 tab27 0 1 from Prices.first (by decide +kernel) (by decide +kernel))
    |>.append prices27_1

/-- What the moves of stage 27 rely on. -/
theorem known27 : Tree.Known (AuxData.row 0) 27 here28 tab27 1923 870 Coarse.H Coarse.O E27 Coarse.bad Coarse.full 1509066838 :=
  step28.known Coarse.layout (by decide +kernel) prices27 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Every history at stage 27 meets the bound. -/
theorem rooted27 : Offset.Rooted (AuxData.row 0) 27 398400326 := step28.root known27 (by decide +kernel) (by decide +kernel)

/-- Every continuation from stage 27 meets the corresponding verified bound. -/
theorem step27 : Proved (AuxData.row 0) 27 here27 875 398400326 :=
  Rows.proved ((rows27_0 known27
    |>.append (rows27_709 known27) :
    Rows (AuxData.row 0) 27 here27 0 876)) rooted27 (by decide +kernel)

/-- All prices of stage 26. -/
theorem prices26 : Prices (AuxData.row 0) 26 tab26 0 1877 :=
  (show Prices (AuxData.row 0) 26 tab26 0 1 from Prices.first (by decide +kernel) (by decide +kernel))
    |>.append prices26_1

/-- What the moves of stage 26 rely on. -/
theorem known26 : Tree.Known (AuxData.row 0) 26 here27 tab26 1876 875 Coarse.H Coarse.O E26 Coarse.bad Coarse.full 2066897772 :=
  step27.known Coarse.layout (by decide +kernel) prices26 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Every history at stage 26 meets the bound. -/
theorem rooted26 : Offset.Rooted (AuxData.row 0) 26 637396041 := step27.root known26 (by decide +kernel) (by decide +kernel)

/-- Every continuation from stage 26 meets the corresponding verified bound. -/
theorem step26 : Proved (AuxData.row 0) 26 here26 875 637396041 :=
  Rows.proved ((rows26_0 known26 :
    Rows (AuxData.row 0) 26 here26 0 876)) rooted26 (by decide +kernel)

/-- All prices of stage 25. -/
theorem prices25 : Prices (AuxData.row 0) 25 tab25 0 1818 :=
  (show Prices (AuxData.row 0) 25 tab25 0 1 from Prices.first (by decide +kernel) (by decide +kernel))
    |>.append prices25_1

/-- What the moves of stage 25 rely on. -/
theorem known25 : Tree.Known (AuxData.row 0) 25 here26 tab25 1817 875 Coarse.H Coarse.O E25 Coarse.bad Coarse.full 2762138739 :=
  step26.known Coarse.layout (by decide +kernel) prices25 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Every history at stage 25 meets the bound. -/
theorem rooted25 : Offset.Rooted (AuxData.row 0) 25 944068894 := step26.root known25 (by decide +kernel) (by decide +kernel)

/-- Every continuation from stage 25 meets the corresponding verified bound. -/
theorem step25 : Proved (AuxData.row 0) 25 here25 867 944068894 :=
  Rows.proved ((rows25_0 known25 :
    Rows (AuxData.row 0) 25 here25 0 868)) rooted25 (by decide +kernel)

/-- All prices of stage 24. -/
theorem prices24 : Prices (AuxData.row 0) 24 tab24 0 1786 :=
  (show Prices (AuxData.row 0) 24 tab24 0 1 from Prices.first (by decide +kernel) (by decide +kernel))
    |>.append prices24_1

/-- What the moves of stage 24 rely on. -/
theorem known24 : Tree.Known (AuxData.row 0) 24 here25 tab24 1785 867 Coarse.H Coarse.O E24 Coarse.bad Coarse.full 3542969843 :=
  step25.known Coarse.layout (by decide +kernel) prices24 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Every history at stage 24 meets the bound. -/
theorem rooted24 : Offset.Rooted (AuxData.row 0) 24 1354532239 := step25.root known24 (by decide +kernel) (by decide +kernel)

/-- Every continuation from stage 24 meets the corresponding verified bound. -/
theorem step24 : Proved (AuxData.row 0) 24 here24 872 1354532239 :=
  Rows.proved ((rows24_0 known24 :
    Rows (AuxData.row 0) 24 here24 0 873)) rooted24 (by decide +kernel)

/-- All prices of stage 23. -/
theorem prices23 : Prices (AuxData.row 0) 23 tab23 0 1710 :=
  (show Prices (AuxData.row 0) 23 tab23 0 1 from Prices.first (by decide +kernel) (by decide +kernel))
    |>.append prices23_1

/-- What the moves of stage 23 rely on. -/
theorem known23 : Tree.Known (AuxData.row 0) 23 here24 tab23 1709 872 Coarse.H Coarse.O E23 Coarse.bad Coarse.full 4407878137 :=
  step24.known Coarse.layout (by decide +kernel) prices23 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Every history at stage 23 meets the bound. -/
theorem rooted23 : Offset.Rooted (AuxData.row 0) 23 1900172203 := step24.root known23 (by decide +kernel) (by decide +kernel)

/-- Every continuation from stage 23 meets the corresponding verified bound. -/
theorem step23 : Proved (AuxData.row 0) 23 here23 882 1900172203 :=
  Rows.proved ((rows23_0 known23 :
    Rows (AuxData.row 0) 23 here23 0 883)) rooted23 (by decide +kernel)

/-- All prices of stage 22. -/
theorem prices22 : Prices (AuxData.row 0) 22 tab22 0 1702 :=
  (show Prices (AuxData.row 0) 22 tab22 0 1 from Prices.first (by decide +kernel) (by decide +kernel))
    |>.append prices22_1

/-- What the moves of stage 22 rely on. -/
theorem known22 : Tree.Known (AuxData.row 0) 22 here23 tab22 1701 882 Coarse.H Coarse.O E22 Coarse.bad Coarse.full 5345776878 :=
  step23.known Coarse.layout (by decide +kernel) prices22 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Every history at stage 22 meets the bound. -/
theorem rooted22 : Offset.Rooted (AuxData.row 0) 22 2544414819 := step23.root known22 (by decide +kernel) (by decide +kernel)

/-- Every continuation from stage 22 meets the corresponding verified bound. -/
theorem step22 : Proved (AuxData.row 0) 22 here22 889 2544414819 :=
  Rows.proved ((rows22_0 known22 :
    Rows (AuxData.row 0) 22 here22 0 890)) rooted22 (by decide +kernel)

/-- All prices of stage 21. -/
theorem prices21 : Prices (AuxData.row 0) 21 tab21 0 1702 :=
  (show Prices (AuxData.row 0) 21 tab21 0 1 from Prices.first (by decide +kernel) (by decide +kernel))
    |>.append prices21_1

/-- What the moves of stage 21 rely on. -/
theorem known21 : Tree.Known (AuxData.row 0) 21 here22 tab21 1701 889 Coarse.H Coarse.O E21 Coarse.bad Coarse.full 6279136729 :=
  step22.known Coarse.layout (by decide +kernel) prices21 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Every history at stage 21 meets the bound. -/
theorem rooted21 : Offset.Rooted (AuxData.row 0) 21 3330752859 := step22.root known21 (by decide +kernel) (by decide +kernel)

/-- Every continuation from stage 21 meets the corresponding verified bound. -/
theorem step21 : Proved (AuxData.row 0) 21 here21 889 3330752859 :=
  Rows.proved ((rows21_0 known21 :
    Rows (AuxData.row 0) 21 here21 0 890)) rooted21 (by decide +kernel)

/-- All prices of stage 20. -/
theorem prices20 : Prices (AuxData.row 0) 20 tab20 0 1589 :=
  (show Prices (AuxData.row 0) 20 tab20 0 1 from Prices.first (by decide +kernel) (by decide +kernel))
    |>.append prices20_1

/-- What the moves of stage 20 rely on. -/
theorem known20 : Tree.Known (AuxData.row 0) 20 here21 tab20 1588 889 Coarse.H Coarse.O E20 Coarse.bad Coarse.full 7219006896 :=
  step21.known Coarse.layout (by decide +kernel) prices20 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Every history at stage 20 meets the bound. -/
theorem rooted20 : Offset.Rooted (AuxData.row 0) 20 4159576367 := step21.root known20 (by decide +kernel) (by decide +kernel)

/-- Every continuation from stage 20 meets the corresponding verified bound. -/
theorem step20 : Proved (AuxData.row 0) 20 here20 868 4159576367 :=
  Rows.proved ((rows20_0 known20
    |>.append (rows20_357 known20) :
    Rows (AuxData.row 0) 20 here20 0 869)) rooted20 (by decide +kernel)

/-- All prices of stage 19. -/
theorem prices19 : Prices (AuxData.row 0) 19 tab19 0 1514 :=
  (show Prices (AuxData.row 0) 19 tab19 0 1 from Prices.first (by decide +kernel) (by decide +kernel))
    |>.append prices19_1

/-- What the moves of stage 19 rely on. -/
theorem known19 : Tree.Known (AuxData.row 0) 19 here20 tab19 1513 868 Coarse.H Coarse.O E19 Coarse.bad Coarse.full 8047830430 :=
  step20.known Coarse.layout (by decide +kernel) prices19 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Every history at stage 19 meets the bound. -/
theorem rooted19 : Offset.Rooted (AuxData.row 0) 19 5074302702 := step20.root known19 (by decide +kernel) (by decide +kernel)

/-- Every continuation from stage 19 meets the corresponding verified bound. -/
theorem step19 : Proved (AuxData.row 0) 19 here19 833 5074302702 :=
  Rows.proved ((rows19_0 known19 :
    Rows (AuxData.row 0) 19 here19 0 834)) rooted19 (by decide +kernel)

/-- All prices of stage 18. -/
theorem prices18 : Prices (AuxData.row 0) 18 tab18 0 1401 :=
  (show Prices (AuxData.row 0) 18 tab18 0 1 from Prices.first (by decide +kernel) (by decide +kernel))
    |>.append prices18_1

/-- What the moves of stage 18 rely on. -/
theorem known18 : Tree.Known (AuxData.row 0) 18 here19 tab18 1400 833 Coarse.H Coarse.O E18 Coarse.bad Coarse.full 8809024983 :=
  step19.known Coarse.layout (by decide +kernel) prices18 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Every history at stage 18 meets the bound. -/
theorem rooted18 : Offset.Rooted (AuxData.row 0) 18 6022635338 := step19.root known18 (by decide +kernel) (by decide +kernel)

/-- Every continuation from stage 18 meets the corresponding verified bound. -/
theorem step18 : Proved (AuxData.row 0) 18 here18 787 6022635338 :=
  Rows.proved ((rows18_0 known18 :
    Rows (AuxData.row 0) 18 here18 0 788)) rooted18 (by decide +kernel)

/-- All prices of stage 17. -/
theorem prices17 : Prices (AuxData.row 0) 17 tab17 0 1306 :=
  (show Prices (AuxData.row 0) 17 tab17 0 1 from Prices.first (by decide +kernel) (by decide +kernel))
    |>.append prices17_1

/-- What the moves of stage 17 rely on. -/
theorem known17 : Tree.Known (AuxData.row 0) 17 here18 tab17 1305 787 Coarse.H Coarse.O E17 Coarse.bad Coarse.full 9468241447 :=
  step18.known Coarse.layout (by decide +kernel) prices17 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Every history at stage 17 meets the bound. -/
theorem rooted17 : Offset.Rooted (AuxData.row 0) 17 6949680827 := step18.root known17 (by decide +kernel) (by decide +kernel)

/-- Every continuation from stage 17 meets the corresponding verified bound. -/
theorem step17 : Proved (AuxData.row 0) 17 here17 740 6949680827 :=
  Rows.proved ((rows17_0 known17 :
    Rows (AuxData.row 0) 17 here17 0 741)) rooted17 (by decide +kernel)

/-- All prices of stage 16. -/
theorem prices16 : Prices (AuxData.row 0) 16 tab16 0 1177 :=
  (show Prices (AuxData.row 0) 16 tab16 0 1 from Prices.first (by decide +kernel) (by decide +kernel))
    |>.append prices16_1

/-- What the moves of stage 16 rely on. -/
theorem known16 : Tree.Known (AuxData.row 0) 16 here17 tab16 1176 740 Coarse.H Coarse.O E16 Coarse.bad Coarse.full 10003029972 :=
  step17.known Coarse.layout (by decide +kernel) prices16 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Every history at stage 16 meets the bound. -/
theorem rooted16 : Offset.Rooted (AuxData.row 0) 16 7830923691 := step17.root known16 (by decide +kernel) (by decide +kernel)

/-- Every continuation from stage 16 meets the corresponding verified bound. -/
theorem step16 : Proved (AuxData.row 0) 16 here16 660 7830923691 :=
  Rows.proved ((rows16_0 known16 :
    Rows (AuxData.row 0) 16 here16 0 661)) rooted16 (by decide +kernel)

/-- All prices of stage 15. -/
theorem prices15 : Prices (AuxData.row 0) 15 tab15 0 1062 :=
  (show Prices (AuxData.row 0) 15 tab15 0 1 from Prices.first (by decide +kernel) (by decide +kernel))
    |>.append prices15_1

/-- What the moves of stage 15 rely on. -/
theorem known15 : Tree.Known (AuxData.row 0) 15 here16 tab15 1061 660 Coarse.H Coarse.O E15 Coarse.bad Coarse.full 10429830053 :=
  step16.known Coarse.layout (by decide +kernel) prices15 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Every history at stage 15 meets the bound. -/
theorem rooted15 : Offset.Rooted (AuxData.row 0) 15 8624685352 := step16.root known15 (by decide +kernel) (by decide +kernel)

/-- Every continuation from stage 15 meets the corresponding verified bound. -/
theorem step15 : Proved (AuxData.row 0) 15 here15 581 8624685352 :=
  Rows.proved ((rows15_0 known15 :
    Rows (AuxData.row 0) 15 here15 0 582)) rooted15 (by decide +kernel)

/-- All prices of stage 14. -/
theorem prices14 : Prices (AuxData.row 0) 14 tab14 0 943 :=
  (show Prices (AuxData.row 0) 14 tab14 0 1 from Prices.first (by decide +kernel) (by decide +kernel))
    |>.append prices14_1

/-- What the moves of stage 14 rely on. -/
theorem known14 : Tree.Known (AuxData.row 0) 14 here15 tab14 942 581 Coarse.H Coarse.O E14 Coarse.bad Coarse.full 10749435327 :=
  step15.known Coarse.layout (by decide +kernel) prices14 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Every history at stage 14 meets the bound. -/
theorem rooted14 : Offset.Rooted (AuxData.row 0) 14 9318794890 := step15.root known14 (by decide +kernel) (by decide +kernel)

/-- Every continuation from stage 14 meets the corresponding verified bound. -/
theorem step14 : Proved (AuxData.row 0) 14 here14 491 9318794890 :=
  Rows.proved ((rows14_0 known14 :
    Rows (AuxData.row 0) 14 here14 0 492)) rooted14 (by decide +kernel)

/-- All prices of stage 13. -/
theorem prices13 : Prices (AuxData.row 0) 13 tab13 0 837 :=
  (show Prices (AuxData.row 0) 13 tab13 0 1 from Prices.first (by decide +kernel) (by decide +kernel))
    |>.append prices13_1

/-- What the moves of stage 13 rely on. -/
theorem known13 : Tree.Known (AuxData.row 0) 13 here14 tab13 836 491 Coarse.H Coarse.O E13 Coarse.bad Coarse.full 10987300550 :=
  step14.known Coarse.layout (by decide +kernel) prices13 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Every history at stage 13 meets the bound. -/
theorem rooted13 : Offset.Rooted (AuxData.row 0) 13 9887257939 := step14.root known13 (by decide +kernel) (by decide +kernel)

/-- Every continuation from stage 13 meets the corresponding verified bound. -/
theorem step13 : Proved (AuxData.row 0) 13 here13 415 9887257939 :=
  Rows.proved ((rows13_0 known13 :
    Rows (AuxData.row 0) 13 here13 0 416)) rooted13 (by decide +kernel)

/-- All prices of stage 12. -/
theorem prices12 : Prices (AuxData.row 0) 12 tab12 0 728 :=
  (show Prices (AuxData.row 0) 12 tab12 0 1 from Prices.first (by decide +kernel) (by decide +kernel))
    |>.append prices12_1

/-- What the moves of stage 12 rely on. -/
theorem known12 : Tree.Known (AuxData.row 0) 12 here13 tab12 727 415 Coarse.H Coarse.O E12 Coarse.bad Coarse.full 11145747729 :=
  step13.known Coarse.layout (by decide +kernel) prices12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Every history at stage 12 meets the bound. -/
theorem rooted12 : Offset.Rooted (AuxData.row 0) 12 10345362077 := step13.root known12 (by decide +kernel) (by decide +kernel)

/-- Every continuation from stage 12 meets the corresponding verified bound. -/
theorem step12 : Proved (AuxData.row 0) 12 here12 349 10345362077 :=
  Rows.proved ((rows12_0 known12 :
    Rows (AuxData.row 0) 12 here12 0 350)) rooted12 (by decide +kernel)

/-- All prices of stage 11. -/
theorem prices11 : Prices (AuxData.row 0) 11 tab11 0 612 :=
  (show Prices (AuxData.row 0) 11 tab11 0 1 from Prices.first (by decide +kernel) (by decide +kernel))
    |>.append prices11_1

/-- What the moves of stage 11 rely on. -/
theorem known11 : Tree.Known (AuxData.row 0) 11 here12 tab11 611 349 Coarse.H Coarse.O E11 Coarse.bad Coarse.full 11257106820 :=
  step12.known Coarse.layout (by decide +kernel) prices11 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Every history at stage 11 meets the bound. -/
theorem rooted11 : Offset.Rooted (AuxData.row 0) 11 10694835337 := step12.root known11 (by decide +kernel) (by decide +kernel)

/-- Every continuation from stage 11 meets the corresponding verified bound. -/
theorem step11 : Proved (AuxData.row 0) 11 here11 293 10694835337 :=
  Rows.proved ((rows11_0 known11 :
    Rows (AuxData.row 0) 11 here11 0 294)) rooted11 (by decide +kernel)

/-- All prices of stage 10. -/
theorem prices10 : Prices (AuxData.row 0) 10 tab10 0 506 :=
  (show Prices (AuxData.row 0) 10 tab10 0 1 from Prices.first (by decide +kernel) (by decide +kernel))
    |>.append prices10_1

/-- What the moves of stage 10 rely on. -/
theorem known10 : Tree.Known (AuxData.row 0) 10 here11 tab10 505 293 Coarse.H Coarse.O E10 Coarse.bad Coarse.full 11329285739 :=
  step11.known Coarse.layout (by decide +kernel) prices10 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Every history at stage 10 meets the bound. -/
theorem rooted10 : Offset.Rooted (AuxData.row 0) 10 10956415325 := step11.root known10 (by decide +kernel) (by decide +kernel)

/-- Every continuation from stage 10 meets the corresponding verified bound. -/
theorem step10 : Proved (AuxData.row 0) 10 here10 239 10956415325 :=
  Rows.proved ((rows10_0 known10 :
    Rows (AuxData.row 0) 10 here10 0 240)) rooted10 (by decide +kernel)

/-- All prices of stage 9. -/
theorem prices9 : Prices (AuxData.row 0) 9 tab9 0 401 :=
  (show Prices (AuxData.row 0) 9 tab9 0 1 from Prices.first (by decide +kernel) (by decide +kernel))
    |>.append prices9_1

/-- What the moves of stage 9 rely on. -/
theorem known9 : Tree.Known (AuxData.row 0) 9 here10 tab9 400 239 Coarse.H Coarse.O E9 Coarse.bad Coarse.full 11380470214 :=
  step10.known Coarse.layout (by decide +kernel) prices9 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Every history at stage 9 meets the bound. -/
theorem rooted9 : Offset.Rooted (AuxData.row 0) 9 11135753266 := step10.root known9 (by decide +kernel) (by decide +kernel)

/-- Every continuation from stage 9 meets the corresponding verified bound. -/
theorem step9 : Proved (AuxData.row 0) 9 here9 183 11135753266 :=
  Rows.proved ((rows9_0 known9 :
    Rows (AuxData.row 0) 9 here9 0 184)) rooted9 (by decide +kernel)

/-- All prices of stage 8. -/
theorem prices8 : Prices (AuxData.row 0) 8 tab8 0 309 :=
  (show Prices (AuxData.row 0) 8 tab8 0 1 from Prices.first (by decide +kernel) (by decide +kernel))
    |>.append prices8_1

/-- What the moves of stage 8 rely on. -/
theorem known8 : Tree.Known (AuxData.row 0) 8 here9 tab8 308 183 Coarse.H Coarse.O E8 Coarse.bad Coarse.full 11407989214 :=
  step9.known Coarse.layout (by decide +kernel) prices8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Every history at stage 8 meets the bound. -/
theorem rooted8 : Offset.Rooted (AuxData.row 0) 8 11252925396 := step9.root known8 (by decide +kernel) (by decide +kernel)

/-- Every continuation from stage 8 meets the corresponding verified bound. -/
theorem step8 : Proved (AuxData.row 0) 8 here8 128 11252925396 :=
  Rows.proved ((rows8_0 known8 :
    Rows (AuxData.row 0) 8 here8 0 129)) rooted8 (by decide +kernel)

/-- All prices of stage 7. -/
theorem prices7 : Prices (AuxData.row 0) 7 tab7 0 233 :=
  (show Prices (AuxData.row 0) 7 tab7 0 1 from Prices.first (by decide +kernel) (by decide +kernel))
    |>.append prices7_1

/-- What the moves of stage 7 rely on. -/
theorem known7 : Tree.Known (AuxData.row 0) 7 here8 tab7 232 128 Coarse.H Coarse.O E7 Coarse.bad Coarse.full 11420792941 :=
  step8.known Coarse.layout (by decide +kernel) prices7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Every history at stage 7 meets the bound. -/
theorem rooted7 : Offset.Rooted (AuxData.row 0) 7 11327494861 := step8.root known7 (by decide +kernel) (by decide +kernel)

/-- Every continuation from stage 7 meets the corresponding verified bound. -/
theorem step7 : Proved (AuxData.row 0) 7 here7 69 11327494861 :=
  Rows.proved ((rows7_0 known7 :
    Rows (AuxData.row 0) 7 here7 0 70)) rooted7 (by decide +kernel)

/-- All prices of stage 6. -/
theorem prices6 : Prices (AuxData.row 0) 6 tab6 0 149 :=
  (show Prices (AuxData.row 0) 6 tab6 0 1 from Prices.first (by decide +kernel) (by decide +kernel))
    |>.append prices6_1

/-- What the moves of stage 6 rely on. -/
theorem known6 : Tree.Known (AuxData.row 0) 6 here7 tab6 148 69 Coarse.H Coarse.O E6 Coarse.bad Coarse.full 11426917340 :=
  step7.known Coarse.layout (by decide +kernel) prices6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Every history at stage 6 meets the bound. -/
theorem rooted6 : Offset.Rooted (AuxData.row 0) 6 11373275406 := step7.root known6 (by decide +kernel) (by decide +kernel)

/-- Every continuation from stage 6 meets the corresponding verified bound. -/
theorem step6 : Proved (AuxData.row 0) 6 here6 21 11373275406 :=
  Rows.proved ((rows6_0 known6 :
    Rows (AuxData.row 0) 6 here6 0 22)) rooted6 (by decide +kernel)

/-- All prices of stage 5. -/
theorem prices5 : Prices (AuxData.row 0) 5 tab5 0 80 :=
  (show Prices (AuxData.row 0) 5 tab5 0 1 from Prices.first (by decide +kernel) (by decide +kernel))
    |>.append prices5_1

/-- What the moves of stage 5 rely on. -/
theorem known5 : Tree.Known (AuxData.row 0) 5 here6 tab5 79 21 Coarse.H Coarse.O E5 Coarse.bad Coarse.full 11429833863 :=
  step6.known Coarse.layout (by decide +kernel) prices5 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Every history at stage 5 meets the bound. -/
theorem rooted5 : Offset.Rooted (AuxData.row 0) 5 11400250376 := step6.root known5 (by decide +kernel) (by decide +kernel)

/-- Every continuation from stage 5 meets the corresponding verified bound. -/
theorem step5 : Proved (AuxData.row 0) 5 here5 3 11400250376 :=
  Rows.proved ((rows5_0 known5 :
    Rows (AuxData.row 0) 5 here5 0 4)) rooted5 (by decide +kernel)

/-- All prices of stage 4. -/
theorem prices4 : Prices (AuxData.row 0) 4 tab4 0 45 :=
  (show Prices (AuxData.row 0) 4 tab4 0 1 from Prices.first (by decide +kernel) (by decide +kernel))
    |>.append prices4_1

/-- What the moves of stage 4 rely on. -/
theorem known4 : Tree.Known (AuxData.row 0) 4 here5 tab4 44 3 Coarse.H Coarse.O E4 Coarse.bad Coarse.full 11431153616 :=
  step5.known Coarse.layout (by decide +kernel) prices4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Every history at stage 4 meets the bound. -/
theorem rooted4 : Offset.Rooted (AuxData.row 0) 4 11415822515 := step5.root known4 (by decide +kernel) (by decide +kernel)

/-- Every continuation from stage 4 meets the corresponding verified bound. -/
theorem step4 : Proved (AuxData.row 0) 4 here4 2 11415822515 :=
  Rows.proved ((rows4_0 known4 :
    Rows (AuxData.row 0) 4 here4 0 3)) rooted4 (by decide +kernel)

/-- All prices of stage 3. -/
theorem prices3 : Prices (AuxData.row 0) 3 tab3 0 33 :=
  (show Prices (AuxData.row 0) 3 tab3 0 1 from Prices.first (by decide +kernel) (by decide +kernel))
    |>.append prices3_1

/-- What the moves of stage 3 rely on. -/
theorem known3 : Tree.Known (AuxData.row 0) 3 here4 tab3 32 2 Coarse.H Coarse.O E3 Coarse.bad Coarse.full 11432040696 :=
  step4.known Coarse.layout (by decide +kernel) prices3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Every history at stage 3 meets the bound. -/
theorem rooted3 : Offset.Rooted (AuxData.row 0) 3 11424180735 := step4.root known3 (by decide +kernel) (by decide +kernel)

/-- Every continuation from stage 3 meets the corresponding verified bound. -/
theorem step3 : Proved (AuxData.row 0) 3 here3 1 11424180735 :=
  Rows.proved ((rows3_0 known3 :
    Rows (AuxData.row 0) 3 here3 0 2)) rooted3 (by decide +kernel)

/-- All prices of stage 2. -/
theorem prices2 : Prices (AuxData.row 0) 2 tab2 0 30 :=
  (show Prices (AuxData.row 0) 2 tab2 0 1 from Prices.first (by decide +kernel) (by decide +kernel))
    |>.append prices2_1

/-- What the moves of stage 2 rely on. -/
theorem known2 : Tree.Known (AuxData.row 0) 2 here3 tab2 29 1 Coarse.H Coarse.O E2 Coarse.bad Coarse.full 11432355775 :=
  step3.known Coarse.layout (by decide +kernel) prices2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Every history at stage 2 meets the bound. -/
theorem rooted2 : Offset.Rooted (AuxData.row 0) 2 11428464853 := step3.root known2 (by decide +kernel) (by decide +kernel)

/-- Every continuation from stage 2 meets the corresponding verified bound. -/
theorem step2 : Proved (AuxData.row 0) 2 here2 1 11428464853 :=
  Rows.proved ((rows2_0 known2 :
    Rows (AuxData.row 0) 2 here2 0 2)) rooted2 (by decide +kernel)

/-- All prices of stage 1. -/
theorem prices1 : Prices (AuxData.row 0) 1 tab1 0 29 :=
  (show Prices (AuxData.row 0) 1 tab1 0 1 from Prices.first (by decide +kernel) (by decide +kernel))
    |>.append prices1_1

/-- What the moves of stage 1 rely on. -/
theorem known1 : Tree.Known (AuxData.row 0) 1 here2 tab1 28 1 Coarse.H Coarse.O E1 Coarse.bad Coarse.full 11432422755 :=
  step2.known Coarse.layout (by decide +kernel) prices1 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Every history at stage 1 meets the bound. -/
theorem rooted1 : Offset.Rooted (AuxData.row 0) 1 11430582301 := step2.root known1 (by decide +kernel) (by decide +kernel)

/-- Every continuation from stage 1 meets the corresponding verified bound. -/
theorem step1 : Proved (AuxData.row 0) 1 here1 0 11430582301 :=
  Rows.proved ((rows1_0 known1 :
    Rows (AuxData.row 0) 1 here1 0 1)) rooted1 (by decide +kernel)

/-- All prices of stage 0. -/
theorem prices0 : Prices (AuxData.row 0) 0 tab0 0 1 :=
  (show Prices (AuxData.row 0) 0 tab0 0 1 from Prices.first (by decide +kernel) (by decide +kernel))

/-- What the moves of stage 0 rely on. -/
theorem known0 : Tree.Known (AuxData.row 0) 0 here1 tab0 0 0 Coarse.H Coarse.O E0 Coarse.bad Coarse.full 11432422755 :=
  step1.known Coarse.layout (by decide +kernel) prices0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Every history at stage 0 meets the bound. -/
theorem rooted0 : Offset.Rooted (AuxData.row 0) 0 11432422755 := step1.root known0 (by decide +kernel) (by decide +kernel)

end BenchmarkCheckPatternCoarseJ0
end Frontier.Benchmark.Generic
