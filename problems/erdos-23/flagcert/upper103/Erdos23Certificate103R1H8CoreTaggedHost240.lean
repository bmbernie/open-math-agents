import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags240_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (13, [0, 1, 5, 2]),
  (13, [0, 2, 6, 1]),
  (3, [0, 1, 2, 7]),
  (13, [0, 1, 3, 4]),
  (11, [1, 0, 3, 5]),
  (3, [1, 0, 3, 6]),
  (13, [1, 3, 7, 0]),
  (13, [0, 1, 5, 4]),
  (3, [0, 1, 4, 6]),
  (3, [0, 1, 4, 7]),
  (3, [1, 0, 5, 6]),
  (3, [1, 0, 5, 7]),
  (1, [0, 1, 6, 7]),
  (13, [0, 2, 3, 4]),
  (3, [2, 0, 3, 5]),
  (11, [2, 0, 3, 6]),
  (13, [2, 3, 7, 0]),
  (3, [0, 2, 4, 5]),
  (13, [0, 2, 6, 4]),
  (3, [0, 2, 4, 7]),
  (3, [2, 0, 6, 5]),
  (1, [0, 2, 5, 7]),
  (3, [2, 0, 6, 7]),
  (1, [0, 4, 3, 5]),
  (1, [0, 4, 3, 6]),
  (12, [0, 3, 7, 4]),
  (0, [0, 3, 5, 6]),
  (1, [3, 7, 0, 5]),
  (1, [3, 7, 0, 6]),
  (1, [0, 4, 5, 6]),
  (1, [0, 4, 5, 7]),
  (1, [0, 4, 6, 7]),
  (0, [0, 5, 6, 7]),
  (3, [3, 1, 2, 4]),
  (13, [1, 3, 2, 5]),
  (13, [2, 3, 1, 6]),
  (11, [3, 1, 2, 7]),
  (1, [1, 5, 2, 4]),
  (1, [2, 6, 1, 4]),
  (0, [1, 2, 4, 7]),
  (12, [1, 2, 6, 5]),
  (1, [1, 5, 2, 7]),
  (1, [2, 6, 1, 7]),
  (3, [1, 3, 5, 4]),
  (1, [1, 3, 4, 6]),
  (3, [3, 1, 7, 4]),
  (3, [1, 3, 5, 6]),
  (13, [1, 3, 7, 5]),
  (3, [3, 1, 7, 6]),
  (1, [1, 5, 4, 6]),
  (1, [1, 5, 4, 7]),
  (0, [1, 4, 6, 7]),
  (1, [1, 5, 6, 7]),
  (1, [2, 3, 4, 5]),
  (3, [2, 3, 6, 4]),
  (3, [3, 2, 7, 4]),
  (3, [2, 3, 6, 5]),
  (3, [3, 2, 7, 5]),
  (13, [2, 3, 7, 6]),
  (1, [2, 6, 4, 5]),
  (0, [2, 4, 5, 7]),
  (1, [2, 6, 4, 7]),
  (1, [2, 6, 5, 7]),
  (0, [3, 4, 5, 6]),
  (1, [3, 7, 4, 5]),
  (1, [3, 7, 4, 6]),
  (1, [3, 7, 5, 6]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK240_4 : checkFootprintTags host240 4 tags240_4 = true := by decide +kernel
theorem tagLabelsOK240_4 : checkTagLabels models4 tags240_4 = true := by decide +kernel

def tags240_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [1, 2, 0, 3, 5]),
  (94, [2, 1, 0, 3, 6]),
  (94, [3, 0, 1, 2, 7]),
  (77, [0, 1, 5, 2, 4]),
  (77, [0, 2, 6, 1, 4]),
  (11, [0, 1, 2, 4, 7]),
  (86, [1, 2, 0, 6, 5]),
  (13, [0, 1, 5, 2, 7]),
  (13, [0, 2, 6, 1, 7]),
  (77, [1, 0, 4, 3, 5]),
  (13, [0, 1, 3, 4, 6]),
  (86, [0, 3, 1, 7, 4]),
  (11, [1, 0, 3, 5, 6]),
  (77, [1, 3, 7, 0, 5]),
  (13, [1, 3, 7, 0, 6]),
  (13, [0, 1, 5, 4, 6]),
  (13, [0, 1, 5, 4, 7]),
  (3, [0, 1, 4, 6, 7]),
  (3, [1, 0, 5, 6, 7]),
  (13, [0, 2, 3, 4, 5]),
  (77, [2, 0, 4, 3, 6]),
  (86, [0, 3, 2, 7, 4]),
  (11, [2, 0, 3, 6, 5]),
  (13, [2, 3, 7, 0, 5]),
  (77, [2, 3, 7, 0, 6]),
  (13, [0, 2, 6, 4, 5]),
  (3, [0, 2, 4, 5, 7]),
  (13, [0, 2, 6, 4, 7]),
  (3, [2, 0, 6, 5, 7]),
  (1, [0, 4, 3, 5, 6]),
  (12, [0, 3, 7, 4, 5]),
  (12, [0, 3, 7, 4, 6]),
  (1, [3, 7, 0, 5, 6]),
  (1, [0, 4, 5, 6, 7]),
  (13, [1, 3, 2, 5, 4]),
  (13, [2, 3, 1, 6, 4]),
  (11, [3, 1, 2, 7, 4]),
  (86, [1, 2, 3, 6, 5]),
  (77, [3, 1, 5, 2, 7]),
  (77, [3, 2, 6, 1, 7]),
  (12, [1, 2, 6, 5, 4]),
  (1, [1, 5, 2, 4, 7]),
  (1, [2, 6, 1, 4, 7]),
  (12, [1, 2, 6, 5, 7]),
  (3, [1, 3, 5, 4, 6]),
  (13, [1, 3, 7, 5, 4]),
  (3, [3, 1, 7, 4, 6]),
  (13, [1, 3, 7, 5, 6]),
  (1, [1, 5, 4, 6, 7]),
  (3, [2, 3, 6, 4, 5]),
  (3, [3, 2, 7, 4, 5]),
  (13, [2, 3, 7, 6, 4]),
  (13, [2, 3, 7, 6, 5]),
  (1, [2, 6, 4, 5, 7]),
  (1, [3, 7, 4, 5, 6])
]
theorem tagsOK240_5 : checkFootprintTags host240 5 tags240_5 = true := by decide +kernel
theorem tagLabelsOK240_5 : checkTagLabels models5 tags240_5 = true := by decide +kernel

def tags240_6 : List (RootTag 8) := [
  (1197, [0, 1, 3, 2, 5, 4]),
  (1197, [0, 2, 3, 1, 6, 4]),
  (1182, [0, 3, 1, 2, 7, 4]),
  (1182, [1, 2, 0, 3, 6, 5]),
  (1197, [1, 3, 2, 0, 7, 5]),
  (1197, [2, 3, 1, 0, 7, 6]),
  (1187, [0, 1, 2, 6, 5, 4]),
  (77, [0, 1, 5, 2, 4, 7]),
  (77, [0, 2, 6, 1, 4, 7]),
  (86, [1, 2, 0, 6, 5, 7]),
  (77, [1, 0, 4, 3, 5, 6]),
  (1187, [1, 0, 3, 7, 4, 5]),
  (86, [0, 3, 1, 7, 4, 6]),
  (77, [1, 3, 7, 0, 5, 6]),
  (13, [0, 1, 5, 4, 6, 7]),
  (77, [2, 0, 4, 3, 6, 5]),
  (86, [0, 3, 2, 7, 4, 5]),
  (1187, [2, 0, 3, 7, 4, 6]),
  (77, [2, 3, 7, 0, 6, 5]),
  (13, [0, 2, 6, 4, 5, 7]),
  (12, [0, 3, 7, 4, 5, 6]),
  (86, [1, 2, 3, 6, 5, 4]),
  (77, [3, 1, 5, 2, 7, 4]),
  (77, [3, 2, 6, 1, 7, 4]),
  (1187, [3, 1, 2, 6, 5, 7]),
  (12, [1, 2, 6, 5, 4, 7]),
  (13, [1, 3, 7, 5, 4, 6]),
  (13, [2, 3, 7, 6, 4, 5])
]
theorem tagsOK240_6 : checkFootprintTags host240 6 tags240_6 = true := by decide +kernel
theorem tagLabelsOK240_6 : checkTagLabels models6 tags240_6 = true := by decide +kernel

theorem valueTagged240_0 : bTagged0 host240 tags240_4 tags240_5 tags240_6 = -2725749849600000000000000 := by decide +kernel
theorem valueTagged240_1 : bTagged1 host240 tags240_4 tags240_5 tags240_6 = 0 := by decide +kernel
theorem valueTagged240_2 : bTagged2 host240 tags240_4 tags240_5 tags240_6 = -39028339584000000000000 := by decide +kernel
theorem valueTagged240_3 : bTagged3 host240 tags240_4 tags240_5 tags240_6 = 0 := by decide +kernel
theorem valueTagged240_4 : bTagged4 host240 tags240_4 tags240_5 tags240_6 = 0 := by decide +kernel
theorem valueTagged240_5 : bTagged5 host240 tags240_4 tags240_5 tags240_6 = 0 := by decide +kernel
theorem valueTagged240_6 : bTagged6 host240 tags240_4 tags240_5 tags240_6 = 20791798043921169638630400 := by decide +kernel
theorem valueTagged240_7 : bTagged7 host240 tags240_4 tags240_5 tags240_6 = 9831093872245369715289600 := by decide +kernel
theorem valueTagged240_8 : bTagged8 host240 tags240_4 tags240_5 tags240_6 = 0 := by decide +kernel
theorem valueTagged240_9 : bTagged9 host240 tags240_4 tags240_5 tags240_6 = -16308848147955215464627200 := by decide +kernel
theorem valueTagged240_10 : bTagged10 host240 tags240_4 tags240_5 tags240_6 = 0 := by decide +kernel
theorem valueTagged240_11 : bTagged11 host240 tags240_4 tags240_5 tags240_6 = -16646983370563774382208000 := by decide +kernel
theorem valueTagged240_12 : bTagged12 host240 tags240_4 tags240_5 tags240_6 = 0 := by decide +kernel
theorem valueTagged240_13 : bTagged13 host240 tags240_4 tags240_5 tags240_6 = 0 := by decide +kernel
theorem valueTagged240_14 : bTagged14 host240 tags240_4 tags240_5 tags240_6 = 0 := by decide +kernel
theorem valueTagged240_15 : bTagged15 host240 tags240_4 tags240_5 tags240_6 = -2172263941891358385523200 := by decide +kernel
theorem valueTagged240_16 : bTagged16 host240 tags240_4 tags240_5 tags240_6 = 0 := by decide +kernel
theorem valueTagged240_17 : bTagged17 host240 tags240_4 tags240_5 tags240_6 = -551313292079503287886080 := by decide +kernel
theorem valueTagged240_18 : bTagged18 host240 tags240_4 tags240_5 tags240_6 = -124693056603366243494400 := by decide +kernel
theorem valueTagged240_19 : bTagged19 host240 tags240_4 tags240_5 tags240_6 = -543986667618362506671360 := by decide +kernel
end Erdos23Certificate103R1H8Core
