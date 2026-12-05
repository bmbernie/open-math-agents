import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags259_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (13, [0, 1, 5, 2]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (13, [0, 1, 3, 4]),
  (11, [1, 0, 3, 5]),
  (3, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (30, [0, 5, 1, 4]),
  (3, [0, 1, 4, 6]),
  (3, [0, 1, 4, 7]),
  (3, [1, 0, 5, 6]),
  (3, [1, 0, 5, 7]),
  (1, [0, 1, 6, 7]),
  (13, [0, 2, 3, 4]),
  (3, [2, 0, 3, 5]),
  (3, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (13, [0, 4, 5, 2]),
  (3, [0, 2, 4, 6]),
  (3, [0, 2, 4, 7]),
  (1, [0, 2, 5, 6]),
  (1, [0, 2, 5, 7]),
  (1, [0, 2, 6, 7]),
  (3, [4, 0, 5, 3]),
  (1, [0, 4, 3, 6]),
  (1, [0, 4, 3, 7]),
  (0, [0, 3, 5, 6]),
  (0, [0, 3, 5, 7]),
  (0, [0, 3, 6, 7]),
  (3, [4, 0, 5, 6]),
  (3, [4, 0, 5, 7]),
  (1, [0, 4, 6, 7]),
  (0, [0, 5, 6, 7]),
  (3, [3, 1, 2, 4]),
  (13, [1, 3, 2, 5]),
  (3, [3, 1, 2, 6]),
  (3, [3, 1, 2, 7]),
  (3, [5, 1, 4, 2]),
  (0, [1, 2, 4, 6]),
  (0, [1, 2, 4, 7]),
  (1, [1, 5, 2, 6]),
  (1, [1, 5, 2, 7]),
  (0, [1, 2, 6, 7]),
  (13, [1, 5, 4, 3]),
  (1, [1, 3, 4, 6]),
  (1, [1, 3, 4, 7]),
  (3, [1, 3, 5, 6]),
  (3, [1, 3, 5, 7]),
  (1, [1, 3, 6, 7]),
  (3, [5, 1, 4, 6]),
  (3, [5, 1, 4, 7]),
  (0, [1, 4, 6, 7]),
  (1, [1, 5, 6, 7]),
  (12, [2, 4, 5, 3]),
  (1, [2, 3, 4, 6]),
  (1, [2, 3, 4, 7]),
  (1, [2, 3, 5, 6]),
  (1, [2, 3, 5, 7]),
  (1, [2, 3, 6, 7]),
  (1, [4, 5, 2, 6]),
  (1, [4, 5, 2, 7]),
  (0, [2, 4, 6, 7]),
  (0, [2, 5, 6, 7]),
  (1, [4, 5, 3, 6]),
  (1, [4, 5, 3, 7]),
  (0, [3, 4, 6, 7]),
  (0, [3, 5, 6, 7]),
  (1, [4, 5, 6, 7])
]
theorem tagsOK259_4 : checkFootprintTags host259 4 tags259_4 = true := by decide +kernel
theorem tagLabelsOK259_4 : checkTagLabels models4 tags259_4 = true := by decide +kernel

def tags259_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [1, 2, 0, 3, 5]),
  (30, [0, 3, 1, 2, 6]),
  (30, [0, 3, 1, 2, 7]),
  (94, [0, 5, 1, 4, 2]),
  (11, [0, 1, 2, 4, 6]),
  (11, [0, 1, 2, 4, 7]),
  (13, [0, 1, 5, 2, 6]),
  (13, [0, 1, 5, 2, 7]),
  (3, [0, 1, 2, 6, 7]),
  (94, [1, 4, 0, 5, 3]),
  (13, [0, 1, 3, 4, 6]),
  (13, [0, 1, 3, 4, 7]),
  (11, [1, 0, 3, 5, 6]),
  (11, [1, 0, 3, 5, 7]),
  (3, [1, 0, 3, 6, 7]),
  (30, [0, 5, 1, 4, 6]),
  (30, [0, 5, 1, 4, 7]),
  (3, [0, 1, 4, 6, 7]),
  (3, [1, 0, 5, 6, 7]),
  (86, [2, 4, 0, 5, 3]),
  (13, [0, 2, 3, 4, 6]),
  (13, [0, 2, 3, 4, 7]),
  (3, [2, 0, 3, 5, 6]),
  (3, [2, 0, 3, 5, 7]),
  (3, [2, 0, 3, 6, 7]),
  (13, [0, 4, 5, 2, 6]),
  (13, [0, 4, 5, 2, 7]),
  (3, [0, 2, 4, 6, 7]),
  (1, [0, 2, 5, 6, 7]),
  (3, [4, 0, 5, 3, 6]),
  (3, [4, 0, 5, 3, 7]),
  (1, [0, 4, 3, 6, 7]),
  (0, [0, 3, 5, 6, 7]),
  (3, [4, 0, 5, 6, 7]),
  (86, [3, 5, 1, 4, 2]),
  (3, [3, 1, 2, 4, 6]),
  (3, [3, 1, 2, 4, 7]),
  (13, [1, 3, 2, 5, 6]),
  (13, [1, 3, 2, 5, 7]),
  (3, [3, 1, 2, 6, 7]),
  (3, [5, 1, 4, 2, 6]),
  (3, [5, 1, 4, 2, 7]),
  (0, [1, 2, 4, 6, 7]),
  (1, [1, 5, 2, 6, 7]),
  (13, [1, 5, 4, 3, 6]),
  (13, [1, 5, 4, 3, 7]),
  (1, [1, 3, 4, 6, 7]),
  (3, [1, 3, 5, 6, 7]),
  (3, [5, 1, 4, 6, 7]),
  (12, [2, 4, 5, 3, 6]),
  (12, [2, 4, 5, 3, 7]),
  (1, [2, 3, 4, 6, 7]),
  (1, [2, 3, 5, 6, 7]),
  (1, [4, 5, 2, 6, 7]),
  (1, [4, 5, 3, 6, 7])
]
theorem tagsOK259_5 : checkFootprintTags host259 5 tags259_5 = true := by decide +kernel
theorem tagLabelsOK259_5 : checkTagLabels models5 tags259_5 = true := by decide +kernel

def tags259_6 : List (RootTag 8) := [
  (3448, [0, 3, 5, 1, 4, 2]),
  (94, [0, 3, 1, 2, 4, 6]),
  (94, [0, 3, 1, 2, 4, 7]),
  (94, [1, 2, 0, 3, 5, 6]),
  (94, [1, 2, 0, 3, 5, 7]),
  (30, [0, 3, 1, 2, 6, 7]),
  (94, [0, 5, 1, 4, 2, 6]),
  (94, [0, 5, 1, 4, 2, 7]),
  (11, [0, 1, 2, 4, 6, 7]),
  (13, [0, 1, 5, 2, 6, 7]),
  (94, [1, 4, 0, 5, 3, 6]),
  (94, [1, 4, 0, 5, 3, 7]),
  (13, [0, 1, 3, 4, 6, 7]),
  (11, [1, 0, 3, 5, 6, 7]),
  (30, [0, 5, 1, 4, 6, 7]),
  (86, [2, 4, 0, 5, 3, 6]),
  (86, [2, 4, 0, 5, 3, 7]),
  (13, [0, 2, 3, 4, 6, 7]),
  (3, [2, 0, 3, 5, 6, 7]),
  (13, [0, 4, 5, 2, 6, 7]),
  (3, [4, 0, 5, 3, 6, 7]),
  (86, [3, 5, 1, 4, 2, 6]),
  (86, [3, 5, 1, 4, 2, 7]),
  (3, [3, 1, 2, 4, 6, 7]),
  (13, [1, 3, 2, 5, 6, 7]),
  (3, [5, 1, 4, 2, 6, 7]),
  (13, [1, 5, 4, 3, 6, 7]),
  (12, [2, 4, 5, 3, 6, 7])
]
theorem tagsOK259_6 : checkFootprintTags host259 6 tags259_6 = true := by decide +kernel
theorem tagLabelsOK259_6 : checkTagLabels models6 tags259_6 = true := by decide +kernel

theorem valueTagged259_0 : bTagged0 host259 tags259_4 tags259_5 tags259_6 = -6114185908992000000000000 := by decide +kernel
theorem valueTagged259_1 : bTagged1 host259 tags259_4 tags259_5 tags259_6 = 743681163264000000000000 := by decide +kernel
theorem valueTagged259_2 : bTagged2 host259 tags259_4 tags259_5 tags259_6 = -49535969472000000000000 := by decide +kernel
theorem valueTagged259_3 : bTagged3 host259 tags259_4 tags259_5 tags259_6 = 0 := by decide +kernel
theorem valueTagged259_4 : bTagged4 host259 tags259_4 tags259_5 tags259_6 = 0 := by decide +kernel
theorem valueTagged259_5 : bTagged5 host259 tags259_4 tags259_5 tags259_6 = -3159690577860650866483200 := by decide +kernel
theorem valueTagged259_6 : bTagged6 host259 tags259_4 tags259_5 tags259_6 = 21884525273794097568499200 := by decide +kernel
theorem valueTagged259_7 : bTagged7 host259 tags259_4 tags259_5 tags259_6 = -40990942564856955996940800 := by decide +kernel
theorem valueTagged259_8 : bTagged8 host259 tags259_4 tags259_5 tags259_6 = 0 := by decide +kernel
theorem valueTagged259_9 : bTagged9 host259 tags259_4 tags259_5 tags259_6 = 0 := by decide +kernel
theorem valueTagged259_10 : bTagged10 host259 tags259_4 tags259_5 tags259_6 = 0 := by decide +kernel
theorem valueTagged259_11 : bTagged11 host259 tags259_4 tags259_5 tags259_6 = 0 := by decide +kernel
theorem valueTagged259_12 : bTagged12 host259 tags259_4 tags259_5 tags259_6 = 0 := by decide +kernel
theorem valueTagged259_13 : bTagged13 host259 tags259_4 tags259_5 tags259_6 = 0 := by decide +kernel
theorem valueTagged259_14 : bTagged14 host259 tags259_4 tags259_5 tags259_6 = -970317382150884956947200 := by decide +kernel
theorem valueTagged259_15 : bTagged15 host259 tags259_4 tags259_5 tags259_6 = 26540025305321301035011200 := by decide +kernel
theorem valueTagged259_16 : bTagged16 host259 tags259_4 tags259_5 tags259_6 = 0 := by decide +kernel
theorem valueTagged259_17 : bTagged17 host259 tags259_4 tags259_5 tags259_6 = 1015093550269595940126720 := by decide +kernel
theorem valueTagged259_18 : bTagged18 host259 tags259_4 tags259_5 tags259_6 = 57793773704070480755520 := by decide +kernel
theorem valueTagged259_19 : bTagged19 host259 tags259_4 tags259_5 tags259_6 = 985409247141208629354240 := by decide +kernel
end Erdos23Certificate103R1H8Core
