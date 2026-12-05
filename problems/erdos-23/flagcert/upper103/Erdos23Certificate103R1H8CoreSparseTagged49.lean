import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags49_4 : List (RootTag 8) := [
  (11, [0, 1, 2, 3]),
  (11, [0, 1, 2, 4]),
  (13, [0, 1, 5, 2]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (11, [0, 1, 3, 4]),
  (13, [0, 1, 5, 3]),
  (3, [0, 1, 3, 6]),
  (3, [0, 1, 3, 7]),
  (13, [0, 1, 5, 4]),
  (3, [0, 1, 4, 6]),
  (3, [0, 1, 4, 7]),
  (13, [1, 5, 6, 0]),
  (3, [1, 0, 5, 7]),
  (1, [0, 1, 6, 7]),
  (11, [0, 2, 3, 4]),
  (3, [0, 2, 3, 5]),
  (3, [0, 2, 3, 6]),
  (3, [0, 2, 3, 7]),
  (3, [0, 2, 4, 5]),
  (3, [0, 2, 4, 6]),
  (3, [0, 2, 4, 7]),
  (12, [0, 5, 6, 2]),
  (1, [0, 2, 5, 7]),
  (1, [0, 2, 6, 7]),
  (3, [0, 3, 4, 5]),
  (3, [0, 3, 4, 6]),
  (3, [0, 3, 4, 7]),
  (12, [0, 5, 6, 3]),
  (1, [0, 3, 5, 7]),
  (1, [0, 3, 6, 7]),
  (12, [0, 5, 6, 4]),
  (1, [0, 4, 5, 7]),
  (1, [0, 4, 6, 7]),
  (1, [5, 6, 0, 7]),
  (0, [1, 2, 3, 4]),
  (1, [1, 5, 2, 3]),
  (0, [1, 2, 3, 6]),
  (0, [1, 2, 3, 7]),
  (1, [1, 5, 2, 4]),
  (0, [1, 2, 4, 6]),
  (0, [1, 2, 4, 7]),
  (3, [5, 1, 6, 2]),
  (1, [1, 5, 2, 7]),
  (0, [1, 2, 6, 7]),
  (1, [1, 5, 3, 4]),
  (0, [1, 3, 4, 6]),
  (0, [1, 3, 4, 7]),
  (3, [5, 1, 6, 3]),
  (1, [1, 5, 3, 7]),
  (0, [1, 3, 6, 7]),
  (3, [5, 1, 6, 4]),
  (1, [1, 5, 4, 7]),
  (0, [1, 4, 6, 7]),
  (3, [5, 1, 6, 7]),
  (0, [2, 3, 4, 5]),
  (0, [2, 3, 4, 6]),
  (0, [2, 3, 4, 7]),
  (1, [5, 6, 2, 3]),
  (0, [2, 3, 5, 7]),
  (0, [2, 3, 6, 7]),
  (1, [5, 6, 2, 4]),
  (0, [2, 4, 5, 7]),
  (0, [2, 4, 6, 7]),
  (1, [5, 6, 2, 7]),
  (1, [5, 6, 3, 4]),
  (0, [3, 4, 5, 7]),
  (0, [3, 4, 6, 7]),
  (1, [5, 6, 3, 7]),
  (1, [5, 6, 4, 7])
]
theorem tagsOK49_4 : checkFootprintTags host49 4 tags49_4 = true := by decide +kernel
theorem tagLabelsOK49_4 : checkTagLabels models4 tags49_4 = true := by decide +kernel

def tags49_5 : List (RootTag 8) := [
  (75, [0, 1, 2, 3, 4]),
  (77, [0, 1, 5, 2, 3]),
  (11, [0, 1, 2, 3, 6]),
  (11, [0, 1, 2, 3, 7]),
  (77, [0, 1, 5, 2, 4]),
  (11, [0, 1, 2, 4, 6]),
  (11, [0, 1, 2, 4, 7]),
  (86, [0, 5, 1, 6, 2]),
  (13, [0, 1, 5, 2, 7]),
  (3, [0, 1, 2, 6, 7]),
  (77, [0, 1, 5, 3, 4]),
  (11, [0, 1, 3, 4, 6]),
  (11, [0, 1, 3, 4, 7]),
  (86, [0, 5, 1, 6, 3]),
  (13, [0, 1, 5, 3, 7]),
  (3, [0, 1, 3, 6, 7]),
  (86, [0, 5, 1, 6, 4]),
  (13, [0, 1, 5, 4, 7]),
  (3, [0, 1, 4, 6, 7]),
  (13, [1, 5, 6, 0, 7]),
  (11, [0, 2, 3, 4, 5]),
  (11, [0, 2, 3, 4, 6]),
  (11, [0, 2, 3, 4, 7]),
  (76, [0, 5, 6, 2, 3]),
  (3, [0, 2, 3, 5, 7]),
  (3, [0, 2, 3, 6, 7]),
  (76, [0, 5, 6, 2, 4]),
  (3, [0, 2, 4, 5, 7]),
  (3, [0, 2, 4, 6, 7]),
  (12, [0, 5, 6, 2, 7]),
  (76, [0, 5, 6, 3, 4]),
  (3, [0, 3, 4, 5, 7]),
  (3, [0, 3, 4, 6, 7]),
  (12, [0, 5, 6, 3, 7]),
  (12, [0, 5, 6, 4, 7]),
  (1, [1, 5, 2, 3, 4]),
  (0, [1, 2, 3, 4, 6]),
  (0, [1, 2, 3, 4, 7]),
  (3, [5, 1, 6, 2, 3]),
  (1, [1, 5, 2, 3, 7]),
  (0, [1, 2, 3, 6, 7]),
  (3, [5, 1, 6, 2, 4]),
  (1, [1, 5, 2, 4, 7]),
  (0, [1, 2, 4, 6, 7]),
  (3, [5, 1, 6, 2, 7]),
  (3, [5, 1, 6, 3, 4]),
  (1, [1, 5, 3, 4, 7]),
  (0, [1, 3, 4, 6, 7]),
  (3, [5, 1, 6, 3, 7]),
  (3, [5, 1, 6, 4, 7]),
  (1, [5, 6, 2, 3, 4]),
  (0, [2, 3, 4, 5, 7]),
  (0, [2, 3, 4, 6, 7]),
  (1, [5, 6, 2, 3, 7]),
  (1, [5, 6, 2, 4, 7]),
  (1, [5, 6, 3, 4, 7])
]
theorem tagsOK49_5 : checkFootprintTags host49 5 tags49_5 = true := by decide +kernel
theorem tagLabelsOK49_5 : checkTagLabels models5 tags49_5 = true := by decide +kernel

def tags49_6 : List (RootTag 8) := [
  (1101, [0, 1, 5, 2, 3, 4]),
  (75, [0, 1, 2, 3, 4, 6]),
  (75, [0, 1, 2, 3, 4, 7]),
  (1110, [0, 5, 1, 6, 2, 3]),
  (77, [0, 1, 5, 2, 3, 7]),
  (11, [0, 1, 2, 3, 6, 7]),
  (1110, [0, 5, 1, 6, 2, 4]),
  (77, [0, 1, 5, 2, 4, 7]),
  (11, [0, 1, 2, 4, 6, 7]),
  (86, [0, 5, 1, 6, 2, 7]),
  (1110, [0, 5, 1, 6, 3, 4]),
  (77, [0, 1, 5, 3, 4, 7]),
  (11, [0, 1, 3, 4, 6, 7]),
  (86, [0, 5, 1, 6, 3, 7]),
  (86, [0, 5, 1, 6, 4, 7]),
  (1100, [0, 5, 6, 2, 3, 4]),
  (11, [0, 2, 3, 4, 5, 7]),
  (11, [0, 2, 3, 4, 6, 7]),
  (76, [0, 5, 6, 2, 3, 7]),
  (76, [0, 5, 6, 2, 4, 7]),
  (76, [0, 5, 6, 3, 4, 7]),
  (3, [5, 1, 6, 2, 3, 4]),
  (1, [1, 5, 2, 3, 4, 7]),
  (0, [1, 2, 3, 4, 6, 7]),
  (3, [5, 1, 6, 2, 3, 7]),
  (3, [5, 1, 6, 2, 4, 7]),
  (3, [5, 1, 6, 3, 4, 7]),
  (1, [5, 6, 2, 3, 4, 7])
]
theorem tagsOK49_6 : checkFootprintTags host49 6 tags49_6 = true := by decide +kernel
theorem tagLabelsOK49_6 : checkTagLabels models6 tags49_6 = true := by decide +kernel

theorem valueTagged49_0 : bTagged0 host49 tags49_4 tags49_5 tags49_6 = -14128849841932800000000000 := by decide +kernel
theorem valueTagged49_2 : bTagged2 host49 tags49_4 tags49_5 tags49_6 = 925580110464000000000000 := by decide +kernel
theorem valueTagged49_3 : bTagged3 host49 tags49_4 tags49_5 tags49_6 = 0 := by decide +kernel
theorem valueTagged49_5 : bTagged5 host49 tags49_4 tags49_5 tags49_6 = 806283123238989793353600 := by decide +kernel
theorem valueTagged49_6 : bTagged6 host49 tags49_4 tags49_5 tags49_6 = 8352129498940140510268800 := by decide +kernel
theorem valueTagged49_7 : bTagged7 host49 tags49_4 tags49_5 tags49_6 = 8122559242281316546608000 := by decide +kernel
theorem valueTagged49_8 : bTagged8 host49 tags49_4 tags49_5 tags49_6 = 0 := by decide +kernel
theorem valueTagged49_9 : bTagged9 host49 tags49_4 tags49_5 tags49_6 = 0 := by decide +kernel
theorem valueTagged49_10 : bTagged10 host49 tags49_4 tags49_5 tags49_6 = 0 := by decide +kernel
theorem valueTagged49_11 : bTagged11 host49 tags49_4 tags49_5 tags49_6 = 0 := by decide +kernel
theorem valueTagged49_12 : bTagged12 host49 tags49_4 tags49_5 tags49_6 = 0 := by decide +kernel
theorem valueTagged49_13 : bTagged13 host49 tags49_4 tags49_5 tags49_6 = 0 := by decide +kernel
theorem valueTagged49_14 : bTagged14 host49 tags49_4 tags49_5 tags49_6 = -2403419582782609517872800 := by decide +kernel
theorem valueTagged49_15 : bTagged15 host49 tags49_4 tags49_5 tags49_6 = -4328606574673162626441600 := by decide +kernel
theorem valueTagged49_16 : bTagged16 host49 tags49_4 tags49_5 tags49_6 = -2430722673977480347564800 := by decide +kernel
theorem valueTagged49_17 : bTagged17 host49 tags49_4 tags49_5 tags49_6 = -361897886722795215769920 := by decide +kernel
theorem valueTagged49_18 : bTagged18 host49 tags49_4 tags49_5 tags49_6 = 3433256316265772550970080 := by decide +kernel
theorem valueTagged49_19 : bTagged19 host49 tags49_4 tags49_5 tags49_6 = 2719235244418440190837440 := by decide +kernel
end Erdos23Certificate103R1H8Core
