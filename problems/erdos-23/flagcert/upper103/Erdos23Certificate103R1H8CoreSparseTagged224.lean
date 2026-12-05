import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags224_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (11, [0, 1, 2, 5]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (13, [0, 1, 3, 4]),
  (13, [0, 1, 3, 5]),
  (13, [1, 3, 6, 0]),
  (13, [1, 3, 7, 0]),
  (11, [0, 1, 4, 5]),
  (3, [0, 1, 4, 6]),
  (3, [0, 1, 4, 7]),
  (3, [0, 1, 5, 6]),
  (3, [0, 1, 5, 7]),
  (1, [0, 1, 6, 7]),
  (13, [0, 2, 3, 4]),
  (13, [0, 2, 3, 5]),
  (13, [2, 3, 6, 0]),
  (13, [2, 3, 7, 0]),
  (11, [0, 2, 4, 5]),
  (3, [0, 2, 4, 6]),
  (3, [0, 2, 4, 7]),
  (3, [0, 2, 5, 6]),
  (3, [0, 2, 5, 7]),
  (1, [0, 2, 6, 7]),
  (3, [0, 4, 5, 3]),
  (12, [0, 3, 6, 4]),
  (12, [0, 3, 7, 4]),
  (12, [0, 3, 6, 5]),
  (12, [0, 3, 7, 5]),
  (3, [3, 6, 7, 0]),
  (3, [0, 4, 5, 6]),
  (3, [0, 4, 5, 7]),
  (1, [0, 4, 6, 7]),
  (1, [0, 5, 6, 7]),
  (3, [3, 1, 2, 4]),
  (3, [3, 1, 2, 5]),
  (11, [3, 1, 2, 6]),
  (11, [3, 1, 2, 7]),
  (0, [1, 2, 4, 5]),
  (0, [1, 2, 4, 6]),
  (0, [1, 2, 4, 7]),
  (0, [1, 2, 5, 6]),
  (0, [1, 2, 5, 7]),
  (0, [1, 2, 6, 7]),
  (1, [1, 3, 4, 5]),
  (3, [3, 1, 6, 4]),
  (3, [3, 1, 7, 4]),
  (3, [3, 1, 6, 5]),
  (3, [3, 1, 7, 5]),
  (11, [3, 1, 6, 7]),
  (0, [1, 4, 5, 6]),
  (0, [1, 4, 5, 7]),
  (0, [1, 4, 6, 7]),
  (0, [1, 5, 6, 7]),
  (1, [2, 3, 4, 5]),
  (3, [3, 2, 6, 4]),
  (3, [3, 2, 7, 4]),
  (3, [3, 2, 6, 5]),
  (3, [3, 2, 7, 5]),
  (11, [3, 2, 6, 7]),
  (0, [2, 4, 5, 6]),
  (0, [2, 4, 5, 7]),
  (0, [2, 4, 6, 7]),
  (0, [2, 5, 6, 7]),
  (1, [3, 6, 4, 5]),
  (1, [3, 7, 4, 5]),
  (3, [3, 6, 7, 4]),
  (3, [3, 6, 7, 5]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK224_4 : checkFootprintTags host224 4 tags224_4 = true := by decide +kernel
theorem tagLabelsOK224_4 : checkTagLabels models4 tags224_4 = true := by decide +kernel

def tags224_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [0, 3, 1, 2, 5]),
  (94, [3, 0, 1, 2, 6]),
  (94, [3, 0, 1, 2, 7]),
  (75, [0, 1, 2, 4, 5]),
  (11, [0, 1, 2, 4, 6]),
  (11, [0, 1, 2, 4, 7]),
  (11, [0, 1, 2, 5, 6]),
  (11, [0, 1, 2, 5, 7]),
  (3, [0, 1, 2, 6, 7]),
  (77, [0, 1, 3, 4, 5]),
  (86, [0, 3, 1, 6, 4]),
  (86, [0, 3, 1, 7, 4]),
  (86, [0, 3, 1, 6, 5]),
  (86, [0, 3, 1, 7, 5]),
  (77, [3, 1, 0, 6, 7]),
  (11, [0, 1, 4, 5, 6]),
  (11, [0, 1, 4, 5, 7]),
  (3, [0, 1, 4, 6, 7]),
  (3, [0, 1, 5, 6, 7]),
  (77, [0, 2, 3, 4, 5]),
  (86, [0, 3, 2, 6, 4]),
  (86, [0, 3, 2, 7, 4]),
  (86, [0, 3, 2, 6, 5]),
  (86, [0, 3, 2, 7, 5]),
  (77, [3, 2, 0, 6, 7]),
  (11, [0, 2, 4, 5, 6]),
  (11, [0, 2, 4, 5, 7]),
  (3, [0, 2, 4, 6, 7]),
  (3, [0, 2, 5, 6, 7]),
  (76, [0, 3, 6, 4, 5]),
  (76, [0, 3, 7, 4, 5]),
  (76, [3, 0, 4, 6, 7]),
  (76, [3, 0, 5, 6, 7]),
  (3, [0, 4, 5, 6, 7]),
  (3, [3, 1, 2, 4, 5]),
  (11, [3, 1, 2, 6, 4]),
  (11, [3, 1, 2, 7, 4]),
  (11, [3, 1, 2, 6, 5]),
  (11, [3, 1, 2, 7, 5]),
  (75, [3, 1, 2, 6, 7]),
  (0, [1, 2, 4, 5, 6]),
  (0, [1, 2, 4, 5, 7]),
  (0, [1, 2, 4, 6, 7]),
  (0, [1, 2, 5, 6, 7]),
  (3, [3, 1, 6, 4, 5]),
  (3, [3, 1, 7, 4, 5]),
  (11, [3, 1, 6, 7, 4]),
  (11, [3, 1, 6, 7, 5]),
  (0, [1, 4, 5, 6, 7]),
  (3, [3, 2, 6, 4, 5]),
  (3, [3, 2, 7, 4, 5]),
  (11, [3, 2, 6, 7, 4]),
  (11, [3, 2, 6, 7, 5]),
  (0, [2, 4, 5, 6, 7]),
  (3, [3, 6, 7, 4, 5])
]
theorem tagsOK224_5 : checkFootprintTags host224 5 tags224_5 = true := by decide +kernel
theorem tagLabelsOK224_5 : checkTagLabels models5 tags224_5 = true := by decide +kernel

def tags224_6 : List (RootTag 8) := [
  (1118, [0, 3, 1, 2, 4, 5]),
  (1182, [0, 3, 1, 2, 6, 4]),
  (1182, [0, 3, 1, 2, 7, 4]),
  (1182, [0, 3, 1, 2, 6, 5]),
  (1182, [0, 3, 1, 2, 7, 5]),
  (1118, [3, 0, 1, 2, 6, 7]),
  (75, [0, 1, 2, 4, 5, 6]),
  (75, [0, 1, 2, 4, 5, 7]),
  (11, [0, 1, 2, 4, 6, 7]),
  (11, [0, 1, 2, 5, 6, 7]),
  (1110, [0, 3, 1, 6, 4, 5]),
  (1110, [0, 3, 1, 7, 4, 5]),
  (1110, [3, 0, 1, 4, 6, 7]),
  (1110, [3, 0, 1, 5, 6, 7]),
  (11, [0, 1, 4, 5, 6, 7]),
  (1110, [0, 3, 2, 6, 4, 5]),
  (1110, [0, 3, 2, 7, 4, 5]),
  (1110, [3, 0, 2, 4, 6, 7]),
  (1110, [3, 0, 2, 5, 6, 7]),
  (11, [0, 2, 4, 5, 6, 7]),
  (1108, [0, 3, 6, 7, 4, 5]),
  (11, [3, 1, 2, 6, 4, 5]),
  (11, [3, 1, 2, 7, 4, 5]),
  (75, [3, 1, 2, 6, 7, 4]),
  (75, [3, 1, 2, 6, 7, 5]),
  (0, [1, 2, 4, 5, 6, 7]),
  (11, [3, 1, 6, 7, 4, 5]),
  (11, [3, 2, 6, 7, 4, 5])
]
theorem tagsOK224_6 : checkFootprintTags host224 6 tags224_6 = true := by decide +kernel
theorem tagLabelsOK224_6 : checkTagLabels models6 tags224_6 = true := by decide +kernel

theorem valueTagged224_0 : bTagged0 host224 tags224_4 tags224_5 tags224_6 = -4073022255052800000000000 := by decide +kernel
theorem valueTagged224_2 : bTagged2 host224 tags224_4 tags224_5 tags224_6 = 568945264704000000000000 := by decide +kernel
theorem valueTagged224_3 : bTagged3 host224 tags224_4 tags224_5 tags224_6 = 0 := by decide +kernel
theorem valueTagged224_5 : bTagged5 host224 tags224_4 tags224_5 tags224_6 = -9626538919980017770214400 := by decide +kernel
theorem valueTagged224_6 : bTagged6 host224 tags224_4 tags224_5 tags224_6 = 0 := by decide +kernel
theorem valueTagged224_7 : bTagged7 host224 tags224_4 tags224_5 tags224_6 = 0 := by decide +kernel
theorem valueTagged224_8 : bTagged8 host224 tags224_4 tags224_5 tags224_6 = 10283995109488743796377600 := by decide +kernel
theorem valueTagged224_9 : bTagged9 host224 tags224_4 tags224_5 tags224_6 = -2724517884395796966374400 := by decide +kernel
theorem valueTagged224_10 : bTagged10 host224 tags224_4 tags224_5 tags224_6 = 0 := by decide +kernel
theorem valueTagged224_11 : bTagged11 host224 tags224_4 tags224_5 tags224_6 = 0 := by decide +kernel
theorem valueTagged224_12 : bTagged12 host224 tags224_4 tags224_5 tags224_6 = 0 := by decide +kernel
theorem valueTagged224_13 : bTagged13 host224 tags224_4 tags224_5 tags224_6 = 0 := by decide +kernel
theorem valueTagged224_14 : bTagged14 host224 tags224_4 tags224_5 tags224_6 = 0 := by decide +kernel
theorem valueTagged224_15 : bTagged15 host224 tags224_4 tags224_5 tags224_6 = 0 := by decide +kernel
theorem valueTagged224_16 : bTagged16 host224 tags224_4 tags224_5 tags224_6 = 5112578984214030228633600 := by decide +kernel
theorem valueTagged224_17 : bTagged17 host224 tags224_4 tags224_5 tags224_6 = -274919153854724914187520 := by decide +kernel
theorem valueTagged224_18 : bTagged18 host224 tags224_4 tags224_5 tags224_6 = 378185768054986722151680 := by decide +kernel
theorem valueTagged224_19 : bTagged19 host224 tags224_4 tags224_5 tags224_6 = 2746617674951138814950400 := by decide +kernel
end Erdos23Certificate103R1H8Core
