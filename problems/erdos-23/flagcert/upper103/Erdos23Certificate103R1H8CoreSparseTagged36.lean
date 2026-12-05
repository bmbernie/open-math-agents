import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags36_4 : List (RootTag 8) := [
  (11, [0, 1, 2, 3]),
  (11, [0, 1, 2, 4]),
  (11, [0, 1, 2, 5]),
  (11, [0, 1, 2, 6]),
  (13, [0, 1, 7, 2]),
  (11, [0, 1, 3, 4]),
  (11, [0, 1, 3, 5]),
  (11, [0, 1, 3, 6]),
  (13, [0, 1, 7, 3]),
  (11, [0, 1, 4, 5]),
  (11, [0, 1, 4, 6]),
  (13, [0, 1, 7, 4]),
  (11, [0, 1, 5, 6]),
  (13, [0, 1, 7, 5]),
  (13, [0, 1, 7, 6]),
  (11, [0, 2, 3, 4]),
  (11, [0, 2, 3, 5]),
  (11, [0, 2, 3, 6]),
  (3, [0, 2, 3, 7]),
  (11, [0, 2, 4, 5]),
  (11, [0, 2, 4, 6]),
  (3, [0, 2, 4, 7]),
  (11, [0, 2, 5, 6]),
  (3, [0, 2, 5, 7]),
  (3, [0, 2, 6, 7]),
  (11, [0, 3, 4, 5]),
  (11, [0, 3, 4, 6]),
  (3, [0, 3, 4, 7]),
  (11, [0, 3, 5, 6]),
  (3, [0, 3, 5, 7]),
  (3, [0, 3, 6, 7]),
  (11, [0, 4, 5, 6]),
  (3, [0, 4, 5, 7]),
  (3, [0, 4, 6, 7]),
  (3, [0, 5, 6, 7]),
  (0, [1, 2, 3, 4]),
  (0, [1, 2, 3, 5]),
  (0, [1, 2, 3, 6]),
  (1, [1, 7, 2, 3]),
  (0, [1, 2, 4, 5]),
  (0, [1, 2, 4, 6]),
  (1, [1, 7, 2, 4]),
  (0, [1, 2, 5, 6]),
  (1, [1, 7, 2, 5]),
  (1, [1, 7, 2, 6]),
  (0, [1, 3, 4, 5]),
  (0, [1, 3, 4, 6]),
  (1, [1, 7, 3, 4]),
  (0, [1, 3, 5, 6]),
  (1, [1, 7, 3, 5]),
  (1, [1, 7, 3, 6]),
  (0, [1, 4, 5, 6]),
  (1, [1, 7, 4, 5]),
  (1, [1, 7, 4, 6]),
  (1, [1, 7, 5, 6]),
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
theorem tagsOK36_4 : checkFootprintTags host36 4 tags36_4 = true := by decide +kernel
theorem tagLabelsOK36_4 : checkTagLabels models4 tags36_4 = true := by decide +kernel

def tags36_5 : List (RootTag 8) := [
  (75, [0, 1, 2, 3, 4]),
  (75, [0, 1, 2, 3, 5]),
  (75, [0, 1, 2, 3, 6]),
  (77, [0, 1, 7, 2, 3]),
  (75, [0, 1, 2, 4, 5]),
  (75, [0, 1, 2, 4, 6]),
  (77, [0, 1, 7, 2, 4]),
  (75, [0, 1, 2, 5, 6]),
  (77, [0, 1, 7, 2, 5]),
  (77, [0, 1, 7, 2, 6]),
  (75, [0, 1, 3, 4, 5]),
  (75, [0, 1, 3, 4, 6]),
  (77, [0, 1, 7, 3, 4]),
  (75, [0, 1, 3, 5, 6]),
  (77, [0, 1, 7, 3, 5]),
  (77, [0, 1, 7, 3, 6]),
  (75, [0, 1, 4, 5, 6]),
  (77, [0, 1, 7, 4, 5]),
  (77, [0, 1, 7, 4, 6]),
  (77, [0, 1, 7, 5, 6]),
  (75, [0, 2, 3, 4, 5]),
  (75, [0, 2, 3, 4, 6]),
  (11, [0, 2, 3, 4, 7]),
  (75, [0, 2, 3, 5, 6]),
  (11, [0, 2, 3, 5, 7]),
  (11, [0, 2, 3, 6, 7]),
  (75, [0, 2, 4, 5, 6]),
  (11, [0, 2, 4, 5, 7]),
  (11, [0, 2, 4, 6, 7]),
  (11, [0, 2, 5, 6, 7]),
  (75, [0, 3, 4, 5, 6]),
  (11, [0, 3, 4, 5, 7]),
  (11, [0, 3, 4, 6, 7]),
  (11, [0, 3, 5, 6, 7]),
  (11, [0, 4, 5, 6, 7]),
  (0, [1, 2, 3, 4, 5]),
  (0, [1, 2, 3, 4, 6]),
  (1, [1, 7, 2, 3, 4]),
  (0, [1, 2, 3, 5, 6]),
  (1, [1, 7, 2, 3, 5]),
  (1, [1, 7, 2, 3, 6]),
  (0, [1, 2, 4, 5, 6]),
  (1, [1, 7, 2, 4, 5]),
  (1, [1, 7, 2, 4, 6]),
  (1, [1, 7, 2, 5, 6]),
  (0, [1, 3, 4, 5, 6]),
  (1, [1, 7, 3, 4, 5]),
  (1, [1, 7, 3, 4, 6]),
  (1, [1, 7, 3, 5, 6]),
  (1, [1, 7, 4, 5, 6]),
  (0, [2, 3, 4, 5, 6]),
  (0, [2, 3, 4, 5, 7]),
  (0, [2, 3, 4, 6, 7]),
  (0, [2, 3, 5, 6, 7]),
  (0, [2, 4, 5, 6, 7]),
  (0, [3, 4, 5, 6, 7])
]
theorem tagsOK36_5 : checkFootprintTags host36 5 tags36_5 = true := by decide +kernel
theorem tagLabelsOK36_5 : checkTagLabels models5 tags36_5 = true := by decide +kernel

def tags36_6 : List (RootTag 8) := [
  (1099, [0, 1, 2, 3, 4, 5]),
  (1099, [0, 1, 2, 3, 4, 6]),
  (1101, [0, 1, 7, 2, 3, 4]),
  (1099, [0, 1, 2, 3, 5, 6]),
  (1101, [0, 1, 7, 2, 3, 5]),
  (1101, [0, 1, 7, 2, 3, 6]),
  (1099, [0, 1, 2, 4, 5, 6]),
  (1101, [0, 1, 7, 2, 4, 5]),
  (1101, [0, 1, 7, 2, 4, 6]),
  (1101, [0, 1, 7, 2, 5, 6]),
  (1099, [0, 1, 3, 4, 5, 6]),
  (1101, [0, 1, 7, 3, 4, 5]),
  (1101, [0, 1, 7, 3, 4, 6]),
  (1101, [0, 1, 7, 3, 5, 6]),
  (1101, [0, 1, 7, 4, 5, 6]),
  (1099, [0, 2, 3, 4, 5, 6]),
  (75, [0, 2, 3, 4, 5, 7]),
  (75, [0, 2, 3, 4, 6, 7]),
  (75, [0, 2, 3, 5, 6, 7]),
  (75, [0, 2, 4, 5, 6, 7]),
  (75, [0, 3, 4, 5, 6, 7]),
  (0, [1, 2, 3, 4, 5, 6]),
  (1, [1, 7, 2, 3, 4, 5]),
  (1, [1, 7, 2, 3, 4, 6]),
  (1, [1, 7, 2, 3, 5, 6]),
  (1, [1, 7, 2, 4, 5, 6]),
  (1, [1, 7, 3, 4, 5, 6]),
  (0, [2, 3, 4, 5, 6, 7])
]
theorem tagsOK36_6 : checkFootprintTags host36 6 tags36_6 = true := by decide +kernel
theorem tagLabelsOK36_6 : checkTagLabels models6 tags36_6 = true := by decide +kernel

theorem valueTagged36_0 : bTagged0 host36 tags36_4 tags36_5 tags36_6 = 8392127700096000000000000 := by decide +kernel
theorem valueTagged36_2 : bTagged2 host36 tags36_4 tags36_5 tags36_6 = 8031183346080000000000000 := by decide +kernel
theorem valueTagged36_3 : bTagged3 host36 tags36_4 tags36_5 tags36_6 = 0 := by decide +kernel
theorem valueTagged36_5 : bTagged5 host36 tags36_4 tags36_5 tags36_6 = 792295400033942250384000 := by decide +kernel
theorem valueTagged36_6 : bTagged6 host36 tags36_4 tags36_5 tags36_6 = 0 := by decide +kernel
theorem valueTagged36_7 : bTagged7 host36 tags36_4 tags36_5 tags36_6 = -10706609649505414567680000 := by decide +kernel
theorem valueTagged36_8 : bTagged8 host36 tags36_4 tags36_5 tags36_6 = 0 := by decide +kernel
theorem valueTagged36_9 : bTagged9 host36 tags36_4 tags36_5 tags36_6 = 0 := by decide +kernel
theorem valueTagged36_10 : bTagged10 host36 tags36_4 tags36_5 tags36_6 = 0 := by decide +kernel
theorem valueTagged36_11 : bTagged11 host36 tags36_4 tags36_5 tags36_6 = 0 := by decide +kernel
theorem valueTagged36_12 : bTagged12 host36 tags36_4 tags36_5 tags36_6 = 0 := by decide +kernel
theorem valueTagged36_13 : bTagged13 host36 tags36_4 tags36_5 tags36_6 = 0 := by decide +kernel
theorem valueTagged36_14 : bTagged14 host36 tags36_4 tags36_5 tags36_6 = -7092738272716319650176000 := by decide +kernel
theorem valueTagged36_15 : bTagged15 host36 tags36_4 tags36_5 tags36_6 = 0 := by decide +kernel
theorem valueTagged36_16 : bTagged16 host36 tags36_4 tags36_5 tags36_6 = 399162990816000000000000 := by decide +kernel
theorem valueTagged36_17 : bTagged17 host36 tags36_4 tags36_5 tags36_6 = 4809916133125689314265600 := by decide +kernel
theorem valueTagged36_18 : bTagged18 host36 tags36_4 tags36_5 tags36_6 = 0 := by decide +kernel
theorem valueTagged36_19 : bTagged19 host36 tags36_4 tags36_5 tags36_6 = -506808939474697851379200 := by decide +kernel
end Erdos23Certificate103R1H8Core
