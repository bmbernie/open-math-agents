import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags217_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (11, [0, 1, 2, 5]),
  (13, [0, 1, 6, 2]),
  (3, [0, 1, 2, 7]),
  (13, [0, 1, 3, 4]),
  (13, [0, 1, 3, 5]),
  (11, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (11, [0, 1, 4, 5]),
  (13, [0, 1, 6, 4]),
  (3, [0, 1, 4, 7]),
  (13, [0, 1, 6, 5]),
  (3, [0, 1, 5, 7]),
  (3, [1, 0, 6, 7]),
  (13, [0, 2, 3, 4]),
  (13, [0, 2, 3, 5]),
  (3, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (11, [0, 2, 4, 5]),
  (3, [0, 2, 4, 6]),
  (3, [0, 2, 4, 7]),
  (3, [0, 2, 5, 6]),
  (3, [0, 2, 5, 7]),
  (1, [0, 2, 6, 7]),
  (3, [0, 4, 5, 3]),
  (1, [0, 4, 3, 6]),
  (1, [0, 4, 3, 7]),
  (1, [0, 5, 3, 6]),
  (1, [0, 5, 3, 7]),
  (0, [0, 3, 6, 7]),
  (3, [0, 4, 5, 6]),
  (3, [0, 4, 5, 7]),
  (1, [0, 4, 6, 7]),
  (1, [0, 5, 6, 7]),
  (3, [3, 1, 2, 4]),
  (3, [3, 1, 2, 5]),
  (13, [1, 3, 2, 6]),
  (3, [3, 1, 2, 7]),
  (0, [1, 2, 4, 5]),
  (1, [1, 6, 2, 4]),
  (0, [1, 2, 4, 7]),
  (1, [1, 6, 2, 5]),
  (0, [1, 2, 5, 7]),
  (1, [1, 6, 2, 7]),
  (1, [1, 3, 4, 5]),
  (3, [1, 3, 6, 4]),
  (1, [1, 3, 4, 7]),
  (3, [1, 3, 6, 5]),
  (1, [1, 3, 5, 7]),
  (3, [1, 3, 6, 7]),
  (1, [1, 6, 4, 5]),
  (0, [1, 4, 5, 7]),
  (1, [1, 6, 4, 7]),
  (1, [1, 6, 5, 7]),
  (1, [2, 3, 4, 5]),
  (1, [2, 3, 4, 6]),
  (1, [2, 3, 4, 7]),
  (1, [2, 3, 5, 6]),
  (1, [2, 3, 5, 7]),
  (1, [2, 3, 6, 7]),
  (0, [2, 4, 5, 6]),
  (0, [2, 4, 5, 7]),
  (0, [2, 4, 6, 7]),
  (0, [2, 5, 6, 7]),
  (0, [3, 4, 5, 6]),
  (0, [3, 4, 5, 7]),
  (0, [3, 4, 6, 7]),
  (0, [3, 5, 6, 7]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK217_4 : checkFootprintTags host217 4 tags217_4 = true := by decide +kernel
theorem tagLabelsOK217_4 : checkTagLabels models4 tags217_4 = true := by decide +kernel

def tags217_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [0, 3, 1, 2, 5]),
  (94, [1, 2, 0, 3, 6]),
  (30, [0, 3, 1, 2, 7]),
  (75, [0, 1, 2, 4, 5]),
  (77, [0, 1, 6, 2, 4]),
  (11, [0, 1, 2, 4, 7]),
  (77, [0, 1, 6, 2, 5]),
  (11, [0, 1, 2, 5, 7]),
  (13, [0, 1, 6, 2, 7]),
  (77, [0, 1, 3, 4, 5]),
  (77, [1, 0, 4, 3, 6]),
  (13, [0, 1, 3, 4, 7]),
  (77, [1, 0, 5, 3, 6]),
  (13, [0, 1, 3, 5, 7]),
  (11, [1, 0, 3, 6, 7]),
  (77, [0, 1, 6, 4, 5]),
  (11, [0, 1, 4, 5, 7]),
  (13, [0, 1, 6, 4, 7]),
  (13, [0, 1, 6, 5, 7]),
  (77, [0, 2, 3, 4, 5]),
  (13, [0, 2, 3, 4, 6]),
  (13, [0, 2, 3, 4, 7]),
  (13, [0, 2, 3, 5, 6]),
  (13, [0, 2, 3, 5, 7]),
  (3, [2, 0, 3, 6, 7]),
  (11, [0, 2, 4, 5, 6]),
  (11, [0, 2, 4, 5, 7]),
  (3, [0, 2, 4, 6, 7]),
  (3, [0, 2, 5, 6, 7]),
  (3, [0, 4, 5, 3, 6]),
  (3, [0, 4, 5, 3, 7]),
  (1, [0, 4, 3, 6, 7]),
  (1, [0, 5, 3, 6, 7]),
  (3, [0, 4, 5, 6, 7]),
  (3, [3, 1, 2, 4, 5]),
  (13, [1, 3, 2, 6, 4]),
  (3, [3, 1, 2, 4, 7]),
  (13, [1, 3, 2, 6, 5]),
  (3, [3, 1, 2, 5, 7]),
  (13, [1, 3, 2, 6, 7]),
  (1, [1, 6, 2, 4, 5]),
  (0, [1, 2, 4, 5, 7]),
  (1, [1, 6, 2, 4, 7]),
  (1, [1, 6, 2, 5, 7]),
  (3, [1, 3, 6, 4, 5]),
  (1, [1, 3, 4, 5, 7]),
  (3, [1, 3, 6, 4, 7]),
  (3, [1, 3, 6, 5, 7]),
  (1, [1, 6, 4, 5, 7]),
  (1, [2, 3, 4, 5, 6]),
  (1, [2, 3, 4, 5, 7]),
  (1, [2, 3, 4, 6, 7]),
  (1, [2, 3, 5, 6, 7]),
  (0, [2, 4, 5, 6, 7]),
  (0, [3, 4, 5, 6, 7])
]
theorem tagsOK217_5 : checkFootprintTags host217 5 tags217_5 = true := by decide +kernel
theorem tagLabelsOK217_5 : checkTagLabels models5 tags217_5 = true := by decide +kernel

def tags217_6 : List (RootTag 8) := [
  (1118, [0, 3, 1, 2, 4, 5]),
  (1197, [0, 1, 3, 2, 6, 4]),
  (94, [0, 3, 1, 2, 4, 7]),
  (1197, [0, 1, 3, 2, 6, 5]),
  (94, [0, 3, 1, 2, 5, 7]),
  (94, [1, 2, 0, 3, 6, 7]),
  (1101, [0, 1, 6, 2, 4, 5]),
  (75, [0, 1, 2, 4, 5, 7]),
  (77, [0, 1, 6, 2, 4, 7]),
  (77, [0, 1, 6, 2, 5, 7]),
  (1109, [0, 1, 3, 6, 4, 5]),
  (77, [0, 1, 3, 4, 5, 7]),
  (77, [1, 0, 4, 3, 6, 7]),
  (77, [1, 0, 5, 3, 6, 7]),
  (77, [0, 1, 6, 4, 5, 7]),
  (77, [0, 2, 3, 4, 5, 6]),
  (77, [0, 2, 3, 4, 5, 7]),
  (13, [0, 2, 3, 4, 6, 7]),
  (13, [0, 2, 3, 5, 6, 7]),
  (11, [0, 2, 4, 5, 6, 7]),
  (3, [0, 4, 5, 3, 6, 7]),
  (13, [1, 3, 2, 6, 4, 5]),
  (3, [3, 1, 2, 4, 5, 7]),
  (13, [1, 3, 2, 6, 4, 7]),
  (13, [1, 3, 2, 6, 5, 7]),
  (1, [1, 6, 2, 4, 5, 7]),
  (3, [1, 3, 6, 4, 5, 7]),
  (1, [2, 3, 4, 5, 6, 7])
]
theorem tagsOK217_6 : checkFootprintTags host217 6 tags217_6 = true := by decide +kernel
theorem tagLabelsOK217_6 : checkTagLabels models6 tags217_6 = true := by decide +kernel

theorem valueTagged217_0 : bTagged0 host217 tags217_4 tags217_5 tags217_6 = -7059463172928000000000000 := by decide +kernel
theorem valueTagged217_1 : bTagged1 host217 tags217_4 tags217_5 tags217_6 = -380641542144000000000000 := by decide +kernel
theorem valueTagged217_2 : bTagged2 host217 tags217_4 tags217_5 tags217_6 = 703656359712000000000000 := by decide +kernel
theorem valueTagged217_3 : bTagged3 host217 tags217_4 tags217_5 tags217_6 = 0 := by decide +kernel
theorem valueTagged217_4 : bTagged4 host217 tags217_4 tags217_5 tags217_6 = 0 := by decide +kernel
theorem valueTagged217_5 : bTagged5 host217 tags217_4 tags217_5 tags217_6 = 1317740727877999382284800 := by decide +kernel
theorem valueTagged217_6 : bTagged6 host217 tags217_4 tags217_5 tags217_6 = 4089848369952860972496000 := by decide +kernel
theorem valueTagged217_7 : bTagged7 host217 tags217_4 tags217_5 tags217_6 = 176576545729728348048000 := by decide +kernel
theorem valueTagged217_8 : bTagged8 host217 tags217_4 tags217_5 tags217_6 = -3584109461613465549542400 := by decide +kernel
theorem valueTagged217_9 : bTagged9 host217 tags217_4 tags217_5 tags217_6 = 0 := by decide +kernel
theorem valueTagged217_10 : bTagged10 host217 tags217_4 tags217_5 tags217_6 = 0 := by decide +kernel
theorem valueTagged217_11 : bTagged11 host217 tags217_4 tags217_5 tags217_6 = 3343666574607751216051200 := by decide +kernel
theorem valueTagged217_12 : bTagged12 host217 tags217_4 tags217_5 tags217_6 = 0 := by decide +kernel
theorem valueTagged217_13 : bTagged13 host217 tags217_4 tags217_5 tags217_6 = 0 := by decide +kernel
theorem valueTagged217_14 : bTagged14 host217 tags217_4 tags217_5 tags217_6 = 1420251384197137718776800 := by decide +kernel
theorem valueTagged217_15 : bTagged15 host217 tags217_4 tags217_5 tags217_6 = 0 := by decide +kernel
theorem valueTagged217_16 : bTagged16 host217 tags217_4 tags217_5 tags217_6 = 0 := by decide +kernel
theorem valueTagged217_17 : bTagged17 host217 tags217_4 tags217_5 tags217_6 = -1002486465932022042739200 := by decide +kernel
theorem valueTagged217_18 : bTagged18 host217 tags217_4 tags217_5 tags217_6 = -1102674103699228997428800 := by decide +kernel
theorem valueTagged217_19 : bTagged19 host217 tags217_4 tags217_5 tags217_6 = 2019383494105673368056000 := by decide +kernel
end Erdos23Certificate103R1H8Core
