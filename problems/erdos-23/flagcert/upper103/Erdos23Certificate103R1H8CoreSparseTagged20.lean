import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags20_4 : List (RootTag 8) := [
  (12, [0, 2, 3, 1]),
  (3, [0, 1, 4, 2]),
  (3, [0, 1, 5, 2]),
  (12, [0, 2, 6, 1]),
  (1, [0, 1, 2, 7]),
  (3, [0, 1, 4, 3]),
  (3, [0, 1, 5, 3]),
  (1, [0, 1, 3, 6]),
  (1, [0, 1, 3, 7]),
  (11, [0, 1, 4, 5]),
  (3, [0, 1, 4, 6]),
  (3, [0, 1, 4, 7]),
  (3, [0, 1, 5, 6]),
  (3, [0, 1, 5, 7]),
  (1, [0, 1, 6, 7]),
  (12, [0, 2, 3, 4]),
  (12, [0, 2, 3, 5]),
  (3, [2, 3, 6, 0]),
  (1, [2, 3, 0, 7]),
  (3, [0, 4, 5, 2]),
  (12, [0, 2, 6, 4]),
  (1, [0, 4, 2, 7]),
  (12, [0, 2, 6, 5]),
  (1, [0, 5, 2, 7]),
  (1, [2, 6, 0, 7]),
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
  (1, [2, 3, 1, 4]),
  (1, [2, 3, 1, 5]),
  (3, [2, 3, 6, 1]),
  (1, [2, 3, 1, 7]),
  (0, [1, 2, 4, 5]),
  (1, [2, 6, 1, 4]),
  (0, [1, 2, 4, 7]),
  (1, [2, 6, 1, 5]),
  (0, [1, 2, 5, 7]),
  (1, [2, 6, 1, 7]),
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
  (1, [2, 3, 4, 5]),
  (3, [2, 3, 6, 4]),
  (1, [2, 3, 4, 7]),
  (3, [2, 3, 6, 5]),
  (1, [2, 3, 5, 7]),
  (3, [2, 3, 6, 7]),
  (1, [2, 6, 4, 5]),
  (0, [2, 4, 5, 7]),
  (1, [2, 6, 4, 7]),
  (1, [2, 6, 5, 7]),
  (0, [3, 4, 5, 6]),
  (0, [3, 4, 5, 7]),
  (0, [3, 4, 6, 7]),
  (0, [3, 5, 6, 7]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK20_4 : checkFootprintTags host20 4 tags20_4 = true := by decide +kernel
theorem tagLabelsOK20_4 : checkTagLabels models4 tags20_4 = true := by decide +kernel

def tags20_5 : List (RootTag 8) := [
  (76, [0, 2, 3, 1, 4]),
  (76, [0, 2, 3, 1, 5]),
  (76, [2, 0, 1, 3, 6]),
  (12, [0, 2, 3, 1, 7]),
  (11, [0, 1, 4, 5, 2]),
  (76, [0, 2, 6, 1, 4]),
  (3, [0, 1, 4, 2, 7]),
  (76, [0, 2, 6, 1, 5]),
  (3, [0, 1, 5, 2, 7]),
  (12, [0, 2, 6, 1, 7]),
  (11, [0, 1, 4, 5, 3]),
  (3, [0, 1, 4, 3, 6]),
  (3, [0, 1, 4, 3, 7]),
  (3, [0, 1, 5, 3, 6]),
  (3, [0, 1, 5, 3, 7]),
  (1, [0, 1, 3, 6, 7]),
  (11, [0, 1, 4, 5, 6]),
  (11, [0, 1, 4, 5, 7]),
  (3, [0, 1, 4, 6, 7]),
  (3, [0, 1, 5, 6, 7]),
  (76, [0, 2, 3, 4, 5]),
  (76, [2, 0, 4, 3, 6]),
  (12, [0, 2, 3, 4, 7]),
  (76, [2, 0, 5, 3, 6]),
  (12, [0, 2, 3, 5, 7]),
  (3, [2, 3, 6, 0, 7]),
  (76, [0, 2, 6, 4, 5]),
  (3, [0, 4, 5, 2, 7]),
  (12, [0, 2, 6, 4, 7]),
  (12, [0, 2, 6, 5, 7]),
  (3, [0, 4, 5, 3, 6]),
  (3, [0, 4, 5, 3, 7]),
  (1, [0, 4, 3, 6, 7]),
  (1, [0, 5, 3, 6, 7]),
  (3, [0, 4, 5, 6, 7]),
  (1, [2, 3, 1, 4, 5]),
  (3, [2, 3, 6, 1, 4]),
  (1, [2, 3, 1, 4, 7]),
  (3, [2, 3, 6, 1, 5]),
  (1, [2, 3, 1, 5, 7]),
  (3, [2, 3, 6, 1, 7]),
  (1, [2, 6, 1, 4, 5]),
  (0, [1, 2, 4, 5, 7]),
  (1, [2, 6, 1, 4, 7]),
  (1, [2, 6, 1, 5, 7]),
  (0, [1, 3, 4, 5, 6]),
  (0, [1, 3, 4, 5, 7]),
  (0, [1, 3, 4, 6, 7]),
  (0, [1, 3, 5, 6, 7]),
  (0, [1, 4, 5, 6, 7]),
  (3, [2, 3, 6, 4, 5]),
  (1, [2, 3, 4, 5, 7]),
  (3, [2, 3, 6, 4, 7]),
  (3, [2, 3, 6, 5, 7]),
  (1, [2, 6, 4, 5, 7]),
  (0, [3, 4, 5, 6, 7])
]
theorem tagsOK20_5 : checkFootprintTags host20 5 tags20_5 = true := by decide +kernel
theorem tagLabelsOK20_5 : checkTagLabels models5 tags20_5 = true := by decide +kernel

def tags20_6 : List (RootTag 8) := [
  (1100, [0, 2, 3, 1, 4, 5]),
  (1108, [0, 2, 3, 6, 1, 4]),
  (76, [0, 2, 3, 1, 4, 7]),
  (1108, [0, 2, 3, 6, 1, 5]),
  (76, [0, 2, 3, 1, 5, 7]),
  (76, [2, 0, 1, 3, 6, 7]),
  (1100, [0, 2, 6, 1, 4, 5]),
  (11, [0, 1, 4, 5, 2, 7]),
  (76, [0, 2, 6, 1, 4, 7]),
  (76, [0, 2, 6, 1, 5, 7]),
  (11, [0, 1, 4, 5, 3, 6]),
  (11, [0, 1, 4, 5, 3, 7]),
  (3, [0, 1, 4, 3, 6, 7]),
  (3, [0, 1, 5, 3, 6, 7]),
  (11, [0, 1, 4, 5, 6, 7]),
  (1108, [0, 2, 3, 6, 4, 5]),
  (76, [0, 2, 3, 4, 5, 7]),
  (76, [2, 0, 4, 3, 6, 7]),
  (76, [2, 0, 5, 3, 6, 7]),
  (76, [0, 2, 6, 4, 5, 7]),
  (3, [0, 4, 5, 3, 6, 7]),
  (3, [2, 3, 6, 1, 4, 5]),
  (1, [2, 3, 1, 4, 5, 7]),
  (3, [2, 3, 6, 1, 4, 7]),
  (3, [2, 3, 6, 1, 5, 7]),
  (1, [2, 6, 1, 4, 5, 7]),
  (0, [1, 3, 4, 5, 6, 7]),
  (3, [2, 3, 6, 4, 5, 7])
]
theorem tagsOK20_6 : checkFootprintTags host20 6 tags20_6 = true := by decide +kernel
theorem tagLabelsOK20_6 : checkTagLabels models6 tags20_6 = true := by decide +kernel

theorem valueTagged20_0 : bTagged0 host20 tags20_4 tags20_5 tags20_6 = -26079682785177600000000000 := by decide +kernel
theorem valueTagged20_2 : bTagged2 host20 tags20_4 tags20_5 tags20_6 = 2706224451264000000000000 := by decide +kernel
theorem valueTagged20_3 : bTagged3 host20 tags20_4 tags20_5 tags20_6 = 0 := by decide +kernel
theorem valueTagged20_5 : bTagged5 host20 tags20_4 tags20_5 tags20_6 = 13550815095517405641052800 := by decide +kernel
theorem valueTagged20_6 : bTagged6 host20 tags20_4 tags20_5 tags20_6 = 5412485463879084757689600 := by decide +kernel
theorem valueTagged20_7 : bTagged7 host20 tags20_4 tags20_5 tags20_6 = 0 := by decide +kernel
theorem valueTagged20_8 : bTagged8 host20 tags20_4 tags20_5 tags20_6 = -7357025511580897403913600 := by decide +kernel
theorem valueTagged20_9 : bTagged9 host20 tags20_4 tags20_5 tags20_6 = 0 := by decide +kernel
theorem valueTagged20_10 : bTagged10 host20 tags20_4 tags20_5 tags20_6 = 0 := by decide +kernel
theorem valueTagged20_11 : bTagged11 host20 tags20_4 tags20_5 tags20_6 = 0 := by decide +kernel
theorem valueTagged20_12 : bTagged12 host20 tags20_4 tags20_5 tags20_6 = 0 := by decide +kernel
theorem valueTagged20_13 : bTagged13 host20 tags20_4 tags20_5 tags20_6 = 0 := by decide +kernel
theorem valueTagged20_14 : bTagged14 host20 tags20_4 tags20_5 tags20_6 = -1699247395915145948534400 := by decide +kernel
theorem valueTagged20_15 : bTagged15 host20 tags20_4 tags20_5 tags20_6 = 8336700568527326970969600 := by decide +kernel
theorem valueTagged20_16 : bTagged16 host20 tags20_4 tags20_5 tags20_6 = 0 := by decide +kernel
theorem valueTagged20_17 : bTagged17 host20 tags20_4 tags20_5 tags20_6 = 836518949464916062371840 := by decide +kernel
theorem valueTagged20_18 : bTagged18 host20 tags20_4 tags20_5 tags20_6 = 2146461554979767083507200 := by decide +kernel
theorem valueTagged20_19 : bTagged19 host20 tags20_4 tags20_5 tags20_6 = 1788453066704698280007360 := by decide +kernel
end Erdos23Certificate103R1H8Core
