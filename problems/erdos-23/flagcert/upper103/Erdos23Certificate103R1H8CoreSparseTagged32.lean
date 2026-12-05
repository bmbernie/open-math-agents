import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags32_4 : List (RootTag 8) := [
  (11, [0, 1, 2, 3]),
  (11, [0, 1, 2, 4]),
  (3, [0, 1, 2, 5]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (11, [0, 1, 3, 4]),
  (3, [0, 1, 3, 5]),
  (3, [0, 1, 3, 6]),
  (3, [0, 1, 3, 7]),
  (3, [0, 1, 4, 5]),
  (3, [0, 1, 4, 6]),
  (3, [0, 1, 4, 7]),
  (1, [0, 1, 5, 6]),
  (1, [0, 1, 5, 7]),
  (1, [0, 1, 6, 7]),
  (11, [0, 2, 3, 4]),
  (3, [0, 2, 3, 5]),
  (3, [0, 2, 3, 6]),
  (3, [0, 2, 3, 7]),
  (3, [0, 2, 4, 5]),
  (3, [0, 2, 4, 6]),
  (3, [0, 2, 4, 7]),
  (1, [0, 2, 5, 6]),
  (1, [0, 2, 5, 7]),
  (1, [0, 2, 6, 7]),
  (3, [0, 3, 4, 5]),
  (3, [0, 3, 4, 6]),
  (3, [0, 3, 4, 7]),
  (1, [0, 3, 5, 6]),
  (1, [0, 3, 5, 7]),
  (1, [0, 3, 6, 7]),
  (1, [0, 4, 5, 6]),
  (1, [0, 4, 5, 7]),
  (1, [0, 4, 6, 7]),
  (0, [0, 5, 6, 7]),
  (0, [1, 2, 3, 4]),
  (0, [1, 2, 3, 5]),
  (0, [1, 2, 3, 6]),
  (0, [1, 2, 3, 7]),
  (0, [1, 2, 4, 5]),
  (0, [1, 2, 4, 6]),
  (0, [1, 2, 4, 7]),
  (0, [1, 2, 5, 6]),
  (0, [1, 2, 5, 7]),
  (0, [1, 2, 6, 7]),
  (0, [1, 3, 4, 5]),
  (0, [1, 3, 4, 6]),
  (0, [1, 3, 4, 7]),
  (0, [1, 3, 5, 6]),
  (0, [1, 3, 5, 7]),
  (0, [1, 3, 6, 7]),
  (0, [1, 4, 5, 6]),
  (0, [1, 4, 5, 7]),
  (0, [1, 4, 6, 7]),
  (0, [1, 5, 6, 7]),
  (0, [2, 3, 4, 5]),
  (0, [2, 3, 4, 6]),
  (0, [2, 3, 4, 7]),
  (0, [2, 3, 5, 6]),
  (0, [2, 3, 5, 7]),
  (0, [2, 3, 6, 7]),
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
theorem tagsOK32_4 : checkFootprintTags host32 4 tags32_4 = true := by decide +kernel
theorem tagLabelsOK32_4 : checkTagLabels models4 tags32_4 = true := by decide +kernel

def tags32_5 : List (RootTag 8) := [
  (75, [0, 1, 2, 3, 4]),
  (11, [0, 1, 2, 3, 5]),
  (11, [0, 1, 2, 3, 6]),
  (11, [0, 1, 2, 3, 7]),
  (11, [0, 1, 2, 4, 5]),
  (11, [0, 1, 2, 4, 6]),
  (11, [0, 1, 2, 4, 7]),
  (3, [0, 1, 2, 5, 6]),
  (3, [0, 1, 2, 5, 7]),
  (3, [0, 1, 2, 6, 7]),
  (11, [0, 1, 3, 4, 5]),
  (11, [0, 1, 3, 4, 6]),
  (11, [0, 1, 3, 4, 7]),
  (3, [0, 1, 3, 5, 6]),
  (3, [0, 1, 3, 5, 7]),
  (3, [0, 1, 3, 6, 7]),
  (3, [0, 1, 4, 5, 6]),
  (3, [0, 1, 4, 5, 7]),
  (3, [0, 1, 4, 6, 7]),
  (1, [0, 1, 5, 6, 7]),
  (11, [0, 2, 3, 4, 5]),
  (11, [0, 2, 3, 4, 6]),
  (11, [0, 2, 3, 4, 7]),
  (3, [0, 2, 3, 5, 6]),
  (3, [0, 2, 3, 5, 7]),
  (3, [0, 2, 3, 6, 7]),
  (3, [0, 2, 4, 5, 6]),
  (3, [0, 2, 4, 5, 7]),
  (3, [0, 2, 4, 6, 7]),
  (1, [0, 2, 5, 6, 7]),
  (3, [0, 3, 4, 5, 6]),
  (3, [0, 3, 4, 5, 7]),
  (3, [0, 3, 4, 6, 7]),
  (1, [0, 3, 5, 6, 7]),
  (1, [0, 4, 5, 6, 7]),
  (0, [1, 2, 3, 4, 5]),
  (0, [1, 2, 3, 4, 6]),
  (0, [1, 2, 3, 4, 7]),
  (0, [1, 2, 3, 5, 6]),
  (0, [1, 2, 3, 5, 7]),
  (0, [1, 2, 3, 6, 7]),
  (0, [1, 2, 4, 5, 6]),
  (0, [1, 2, 4, 5, 7]),
  (0, [1, 2, 4, 6, 7]),
  (0, [1, 2, 5, 6, 7]),
  (0, [1, 3, 4, 5, 6]),
  (0, [1, 3, 4, 5, 7]),
  (0, [1, 3, 4, 6, 7]),
  (0, [1, 3, 5, 6, 7]),
  (0, [1, 4, 5, 6, 7]),
  (0, [2, 3, 4, 5, 6]),
  (0, [2, 3, 4, 5, 7]),
  (0, [2, 3, 4, 6, 7]),
  (0, [2, 3, 5, 6, 7]),
  (0, [2, 4, 5, 6, 7]),
  (0, [3, 4, 5, 6, 7])
]
theorem tagsOK32_5 : checkFootprintTags host32 5 tags32_5 = true := by decide +kernel
theorem tagLabelsOK32_5 : checkTagLabels models5 tags32_5 = true := by decide +kernel

def tags32_6 : List (RootTag 8) := [
  (75, [0, 1, 2, 3, 4, 5]),
  (75, [0, 1, 2, 3, 4, 6]),
  (75, [0, 1, 2, 3, 4, 7]),
  (11, [0, 1, 2, 3, 5, 6]),
  (11, [0, 1, 2, 3, 5, 7]),
  (11, [0, 1, 2, 3, 6, 7]),
  (11, [0, 1, 2, 4, 5, 6]),
  (11, [0, 1, 2, 4, 5, 7]),
  (11, [0, 1, 2, 4, 6, 7]),
  (3, [0, 1, 2, 5, 6, 7]),
  (11, [0, 1, 3, 4, 5, 6]),
  (11, [0, 1, 3, 4, 5, 7]),
  (11, [0, 1, 3, 4, 6, 7]),
  (3, [0, 1, 3, 5, 6, 7]),
  (3, [0, 1, 4, 5, 6, 7]),
  (11, [0, 2, 3, 4, 5, 6]),
  (11, [0, 2, 3, 4, 5, 7]),
  (11, [0, 2, 3, 4, 6, 7]),
  (3, [0, 2, 3, 5, 6, 7]),
  (3, [0, 2, 4, 5, 6, 7]),
  (3, [0, 3, 4, 5, 6, 7]),
  (0, [1, 2, 3, 4, 5, 6]),
  (0, [1, 2, 3, 4, 5, 7]),
  (0, [1, 2, 3, 4, 6, 7]),
  (0, [1, 2, 3, 5, 6, 7]),
  (0, [1, 2, 4, 5, 6, 7]),
  (0, [1, 3, 4, 5, 6, 7]),
  (0, [2, 3, 4, 5, 6, 7])
]
theorem tagsOK32_6 : checkFootprintTags host32 6 tags32_6 = true := by decide +kernel
theorem tagLabelsOK32_6 : checkTagLabels models6 tags32_6 = true := by decide +kernel

theorem valueTagged32_0 : bTagged0 host32 tags32_4 tags32_5 tags32_6 = -20611482830899200000000000 := by decide +kernel
theorem valueTagged32_2 : bTagged2 host32 tags32_4 tags32_5 tags32_6 = 881797210272000000000000 := by decide +kernel
theorem valueTagged32_3 : bTagged3 host32 tags32_4 tags32_5 tags32_6 = 0 := by decide +kernel
theorem valueTagged32_5 : bTagged5 host32 tags32_4 tags32_5 tags32_6 = 13186910763753042980678400 := by decide +kernel
theorem valueTagged32_6 : bTagged6 host32 tags32_4 tags32_5 tags32_6 = 0 := by decide +kernel
theorem valueTagged32_7 : bTagged7 host32 tags32_4 tags32_5 tags32_6 = 0 := by decide +kernel
theorem valueTagged32_8 : bTagged8 host32 tags32_4 tags32_5 tags32_6 = 0 := by decide +kernel
theorem valueTagged32_9 : bTagged9 host32 tags32_4 tags32_5 tags32_6 = 0 := by decide +kernel
theorem valueTagged32_10 : bTagged10 host32 tags32_4 tags32_5 tags32_6 = 0 := by decide +kernel
theorem valueTagged32_11 : bTagged11 host32 tags32_4 tags32_5 tags32_6 = 0 := by decide +kernel
theorem valueTagged32_12 : bTagged12 host32 tags32_4 tags32_5 tags32_6 = 0 := by decide +kernel
theorem valueTagged32_13 : bTagged13 host32 tags32_4 tags32_5 tags32_6 = 0 := by decide +kernel
theorem valueTagged32_14 : bTagged14 host32 tags32_4 tags32_5 tags32_6 = 0 := by decide +kernel
theorem valueTagged32_15 : bTagged15 host32 tags32_4 tags32_5 tags32_6 = 0 := by decide +kernel
theorem valueTagged32_16 : bTagged16 host32 tags32_4 tags32_5 tags32_6 = 0 := by decide +kernel
theorem valueTagged32_17 : bTagged17 host32 tags32_4 tags32_5 tags32_6 = 2827669688332110633369600 := by decide +kernel
theorem valueTagged32_18 : bTagged18 host32 tags32_4 tags32_5 tags32_6 = 5580444721147197905289600 := by decide +kernel
theorem valueTagged32_19 : bTagged19 host32 tags32_4 tags32_5 tags32_6 = 6753635066887342973418240 := by decide +kernel
end Erdos23Certificate103R1H8Core
