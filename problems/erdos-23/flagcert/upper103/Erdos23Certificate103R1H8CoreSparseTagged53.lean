import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags53_4 : List (RootTag 8) := [
  (11, [0, 1, 2, 3]),
  (13, [0, 1, 4, 2]),
  (13, [0, 1, 5, 2]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (13, [0, 1, 4, 3]),
  (13, [0, 1, 5, 3]),
  (3, [0, 1, 3, 6]),
  (3, [0, 1, 3, 7]),
  (11, [1, 0, 4, 5]),
  (3, [1, 0, 4, 6]),
  (3, [1, 0, 4, 7]),
  (3, [1, 0, 5, 6]),
  (3, [1, 0, 5, 7]),
  (1, [0, 1, 6, 7]),
  (3, [0, 2, 3, 4]),
  (3, [0, 2, 3, 5]),
  (3, [0, 2, 3, 6]),
  (3, [0, 2, 3, 7]),
  (1, [0, 2, 4, 5]),
  (1, [0, 2, 4, 6]),
  (1, [0, 2, 4, 7]),
  (1, [0, 2, 5, 6]),
  (1, [0, 2, 5, 7]),
  (1, [0, 2, 6, 7]),
  (1, [0, 3, 4, 5]),
  (1, [0, 3, 4, 6]),
  (1, [0, 3, 4, 7]),
  (1, [0, 3, 5, 6]),
  (1, [0, 3, 5, 7]),
  (1, [0, 3, 6, 7]),
  (0, [0, 4, 5, 6]),
  (0, [0, 4, 5, 7]),
  (0, [0, 4, 6, 7]),
  (0, [0, 5, 6, 7]),
  (1, [1, 4, 2, 3]),
  (1, [1, 5, 2, 3]),
  (0, [1, 2, 3, 6]),
  (0, [1, 2, 3, 7]),
  (3, [1, 4, 5, 2]),
  (1, [1, 4, 2, 6]),
  (1, [1, 4, 2, 7]),
  (1, [1, 5, 2, 6]),
  (1, [1, 5, 2, 7]),
  (0, [1, 2, 6, 7]),
  (3, [1, 4, 5, 3]),
  (1, [1, 4, 3, 6]),
  (1, [1, 4, 3, 7]),
  (1, [1, 5, 3, 6]),
  (1, [1, 5, 3, 7]),
  (0, [1, 3, 6, 7]),
  (3, [1, 4, 5, 6]),
  (3, [1, 4, 5, 7]),
  (1, [1, 4, 6, 7]),
  (1, [1, 5, 6, 7]),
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
theorem tagsOK53_4 : checkFootprintTags host53 4 tags53_4 = true := by decide +kernel
theorem tagLabelsOK53_4 : checkTagLabels models4 tags53_4 = true := by decide +kernel

def tags53_5 : List (RootTag 8) := [
  (77, [0, 1, 4, 2, 3]),
  (77, [0, 1, 5, 2, 3]),
  (11, [0, 1, 2, 3, 6]),
  (11, [0, 1, 2, 3, 7]),
  (77, [1, 0, 2, 4, 5]),
  (13, [0, 1, 4, 2, 6]),
  (13, [0, 1, 4, 2, 7]),
  (13, [0, 1, 5, 2, 6]),
  (13, [0, 1, 5, 2, 7]),
  (3, [0, 1, 2, 6, 7]),
  (77, [1, 0, 3, 4, 5]),
  (13, [0, 1, 4, 3, 6]),
  (13, [0, 1, 4, 3, 7]),
  (13, [0, 1, 5, 3, 6]),
  (13, [0, 1, 5, 3, 7]),
  (3, [0, 1, 3, 6, 7]),
  (11, [1, 0, 4, 5, 6]),
  (11, [1, 0, 4, 5, 7]),
  (3, [1, 0, 4, 6, 7]),
  (3, [1, 0, 5, 6, 7]),
  (3, [0, 2, 3, 4, 5]),
  (3, [0, 2, 3, 4, 6]),
  (3, [0, 2, 3, 4, 7]),
  (3, [0, 2, 3, 5, 6]),
  (3, [0, 2, 3, 5, 7]),
  (3, [0, 2, 3, 6, 7]),
  (1, [0, 2, 4, 5, 6]),
  (1, [0, 2, 4, 5, 7]),
  (1, [0, 2, 4, 6, 7]),
  (1, [0, 2, 5, 6, 7]),
  (1, [0, 3, 4, 5, 6]),
  (1, [0, 3, 4, 5, 7]),
  (1, [0, 3, 4, 6, 7]),
  (1, [0, 3, 5, 6, 7]),
  (0, [0, 4, 5, 6, 7]),
  (3, [1, 4, 5, 2, 3]),
  (1, [1, 4, 2, 3, 6]),
  (1, [1, 4, 2, 3, 7]),
  (1, [1, 5, 2, 3, 6]),
  (1, [1, 5, 2, 3, 7]),
  (0, [1, 2, 3, 6, 7]),
  (3, [1, 4, 5, 2, 6]),
  (3, [1, 4, 5, 2, 7]),
  (1, [1, 4, 2, 6, 7]),
  (1, [1, 5, 2, 6, 7]),
  (3, [1, 4, 5, 3, 6]),
  (3, [1, 4, 5, 3, 7]),
  (1, [1, 4, 3, 6, 7]),
  (1, [1, 5, 3, 6, 7]),
  (3, [1, 4, 5, 6, 7]),
  (0, [2, 3, 4, 5, 6]),
  (0, [2, 3, 4, 5, 7]),
  (0, [2, 3, 4, 6, 7]),
  (0, [2, 3, 5, 6, 7]),
  (0, [2, 4, 5, 6, 7]),
  (0, [3, 4, 5, 6, 7])
]
theorem tagsOK53_5 : checkFootprintTags host53 5 tags53_5 = true := by decide +kernel
theorem tagLabelsOK53_5 : checkTagLabels models5 tags53_5 = true := by decide +kernel

def tags53_6 : List (RootTag 8) := [
  (1109, [0, 1, 4, 5, 2, 3]),
  (77, [0, 1, 4, 2, 3, 6]),
  (77, [0, 1, 4, 2, 3, 7]),
  (77, [0, 1, 5, 2, 3, 6]),
  (77, [0, 1, 5, 2, 3, 7]),
  (11, [0, 1, 2, 3, 6, 7]),
  (77, [1, 0, 2, 4, 5, 6]),
  (77, [1, 0, 2, 4, 5, 7]),
  (13, [0, 1, 4, 2, 6, 7]),
  (13, [0, 1, 5, 2, 6, 7]),
  (77, [1, 0, 3, 4, 5, 6]),
  (77, [1, 0, 3, 4, 5, 7]),
  (13, [0, 1, 4, 3, 6, 7]),
  (13, [0, 1, 5, 3, 6, 7]),
  (11, [1, 0, 4, 5, 6, 7]),
  (3, [0, 2, 3, 4, 5, 6]),
  (3, [0, 2, 3, 4, 5, 7]),
  (3, [0, 2, 3, 4, 6, 7]),
  (3, [0, 2, 3, 5, 6, 7]),
  (1, [0, 2, 4, 5, 6, 7]),
  (1, [0, 3, 4, 5, 6, 7]),
  (3, [1, 4, 5, 2, 3, 6]),
  (3, [1, 4, 5, 2, 3, 7]),
  (1, [1, 4, 2, 3, 6, 7]),
  (1, [1, 5, 2, 3, 6, 7]),
  (3, [1, 4, 5, 2, 6, 7]),
  (3, [1, 4, 5, 3, 6, 7]),
  (0, [2, 3, 4, 5, 6, 7])
]
theorem tagsOK53_6 : checkFootprintTags host53 6 tags53_6 = true := by decide +kernel
theorem tagLabelsOK53_6 : checkTagLabels models6 tags53_6 = true := by decide +kernel

theorem valueTagged53_0 : bTagged0 host53 tags53_4 tags53_5 tags53_6 = -24420006002534400000000000 := by decide +kernel
theorem valueTagged53_2 : bTagged2 host53 tags53_4 tags53_5 tags53_6 = 0 := by decide +kernel
theorem valueTagged53_3 : bTagged3 host53 tags53_4 tags53_5 tags53_6 = 0 := by decide +kernel
theorem valueTagged53_5 : bTagged5 host53 tags53_4 tags53_5 tags53_6 = 4620927159003751244505600 := by decide +kernel
theorem valueTagged53_6 : bTagged6 host53 tags53_4 tags53_5 tags53_6 = 2759986813197168872985600 := by decide +kernel
theorem valueTagged53_7 : bTagged7 host53 tags53_4 tags53_5 tags53_6 = 0 := by decide +kernel
theorem valueTagged53_8 : bTagged8 host53 tags53_4 tags53_5 tags53_6 = -476020057490293645728000 := by decide +kernel
theorem valueTagged53_9 : bTagged9 host53 tags53_4 tags53_5 tags53_6 = 0 := by decide +kernel
theorem valueTagged53_10 : bTagged10 host53 tags53_4 tags53_5 tags53_6 = 0 := by decide +kernel
theorem valueTagged53_11 : bTagged11 host53 tags53_4 tags53_5 tags53_6 = 0 := by decide +kernel
theorem valueTagged53_12 : bTagged12 host53 tags53_4 tags53_5 tags53_6 = 0 := by decide +kernel
theorem valueTagged53_13 : bTagged13 host53 tags53_4 tags53_5 tags53_6 = 0 := by decide +kernel
theorem valueTagged53_14 : bTagged14 host53 tags53_4 tags53_5 tags53_6 = 7442406271053597750182400 := by decide +kernel
theorem valueTagged53_15 : bTagged15 host53 tags53_4 tags53_5 tags53_6 = 0 := by decide +kernel
theorem valueTagged53_16 : bTagged16 host53 tags53_4 tags53_5 tags53_6 = 0 := by decide +kernel
theorem valueTagged53_17 : bTagged17 host53 tags53_4 tags53_5 tags53_6 = 141434391078112120942080 := by decide +kernel
theorem valueTagged53_18 : bTagged18 host53 tags53_4 tags53_5 tags53_6 = 722351268894208550918400 := by decide +kernel
theorem valueTagged53_19 : bTagged19 host53 tags53_4 tags53_5 tags53_6 = 6870134350876959432192000 := by decide +kernel
end Erdos23Certificate103R1H8Core
