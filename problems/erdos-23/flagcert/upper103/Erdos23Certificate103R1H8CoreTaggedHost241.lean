import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags241_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (13, [0, 1, 5, 2]),
  (13, [0, 2, 6, 1]),
  (3, [0, 1, 2, 7]),
  (13, [0, 1, 3, 4]),
  (11, [1, 0, 3, 5]),
  (3, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (13, [0, 1, 5, 4]),
  (3, [0, 1, 4, 6]),
  (13, [0, 4, 7, 1]),
  (3, [1, 0, 5, 6]),
  (3, [1, 0, 5, 7]),
  (1, [0, 1, 6, 7]),
  (13, [0, 2, 3, 4]),
  (3, [2, 0, 3, 5]),
  (11, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (3, [0, 2, 4, 5]),
  (13, [0, 2, 6, 4]),
  (13, [0, 4, 7, 2]),
  (3, [2, 0, 6, 5]),
  (1, [0, 2, 5, 7]),
  (3, [2, 0, 6, 7]),
  (1, [0, 4, 3, 5]),
  (1, [0, 4, 3, 6]),
  (3, [4, 0, 7, 3]),
  (0, [0, 3, 5, 6]),
  (0, [0, 3, 5, 7]),
  (0, [0, 3, 6, 7]),
  (1, [0, 4, 5, 6]),
  (3, [4, 0, 7, 5]),
  (3, [4, 0, 7, 6]),
  (0, [0, 5, 6, 7]),
  (3, [3, 1, 2, 4]),
  (13, [1, 3, 2, 5]),
  (13, [2, 3, 1, 6]),
  (3, [3, 1, 2, 7]),
  (1, [1, 5, 2, 4]),
  (1, [2, 6, 1, 4]),
  (1, [4, 7, 1, 2]),
  (12, [1, 2, 6, 5]),
  (1, [1, 5, 2, 7]),
  (1, [2, 6, 1, 7]),
  (3, [1, 3, 5, 4]),
  (1, [1, 3, 4, 6]),
  (12, [1, 4, 7, 3]),
  (3, [1, 3, 5, 6]),
  (3, [1, 3, 5, 7]),
  (1, [1, 3, 6, 7]),
  (1, [1, 5, 4, 6]),
  (12, [1, 4, 7, 5]),
  (1, [4, 7, 1, 6]),
  (1, [1, 5, 6, 7]),
  (1, [2, 3, 4, 5]),
  (3, [2, 3, 6, 4]),
  (12, [2, 4, 7, 3]),
  (3, [2, 3, 6, 5]),
  (1, [2, 3, 5, 7]),
  (3, [2, 3, 6, 7]),
  (1, [2, 6, 4, 5]),
  (1, [4, 7, 2, 5]),
  (12, [2, 4, 7, 6]),
  (1, [2, 6, 5, 7]),
  (0, [3, 4, 5, 6]),
  (1, [4, 7, 3, 5]),
  (1, [4, 7, 3, 6]),
  (0, [3, 5, 6, 7]),
  (1, [4, 7, 5, 6])
]
theorem tagsOK241_4 : checkFootprintTags host241 4 tags241_4 = true := by decide +kernel
theorem tagLabelsOK241_4 : checkTagLabels models4 tags241_4 = true := by decide +kernel

def tags241_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [1, 2, 0, 3, 5]),
  (94, [2, 1, 0, 3, 6]),
  (30, [0, 3, 1, 2, 7]),
  (77, [0, 1, 5, 2, 4]),
  (77, [0, 2, 6, 1, 4]),
  (77, [0, 4, 7, 1, 2]),
  (86, [1, 2, 0, 6, 5]),
  (13, [0, 1, 5, 2, 7]),
  (13, [0, 2, 6, 1, 7]),
  (77, [1, 0, 4, 3, 5]),
  (13, [0, 1, 3, 4, 6]),
  (86, [1, 4, 0, 7, 3]),
  (11, [1, 0, 3, 5, 6]),
  (11, [1, 0, 3, 5, 7]),
  (3, [1, 0, 3, 6, 7]),
  (13, [0, 1, 5, 4, 6]),
  (86, [1, 4, 0, 7, 5]),
  (13, [0, 4, 7, 1, 6]),
  (3, [1, 0, 5, 6, 7]),
  (13, [0, 2, 3, 4, 5]),
  (77, [2, 0, 4, 3, 6]),
  (86, [2, 4, 0, 7, 3]),
  (11, [2, 0, 3, 6, 5]),
  (3, [2, 0, 3, 5, 7]),
  (11, [2, 0, 3, 6, 7]),
  (13, [0, 2, 6, 4, 5]),
  (13, [0, 4, 7, 2, 5]),
  (86, [2, 4, 0, 7, 6]),
  (3, [2, 0, 6, 5, 7]),
  (1, [0, 4, 3, 5, 6]),
  (3, [4, 0, 7, 3, 5]),
  (3, [4, 0, 7, 3, 6]),
  (0, [0, 3, 5, 6, 7]),
  (3, [4, 0, 7, 5, 6]),
  (13, [1, 3, 2, 5, 4]),
  (13, [2, 3, 1, 6, 4]),
  (76, [3, 4, 7, 1, 2]),
  (86, [1, 2, 3, 6, 5]),
  (13, [1, 3, 2, 5, 7]),
  (13, [2, 3, 1, 6, 7]),
  (12, [1, 2, 6, 5, 4]),
  (12, [1, 4, 7, 5, 2]),
  (12, [2, 4, 7, 6, 1]),
  (12, [1, 2, 6, 5, 7]),
  (3, [1, 3, 5, 4, 6]),
  (76, [1, 4, 7, 3, 5]),
  (12, [1, 4, 7, 3, 6]),
  (3, [1, 3, 5, 6, 7]),
  (12, [1, 4, 7, 5, 6]),
  (3, [2, 3, 6, 4, 5]),
  (12, [2, 4, 7, 3, 5]),
  (76, [2, 4, 7, 3, 6]),
  (3, [2, 3, 6, 5, 7]),
  (12, [2, 4, 7, 6, 5]),
  (1, [4, 7, 3, 5, 6])
]
theorem tagsOK241_5 : checkFootprintTags host241 5 tags241_5 = true := by decide +kernel
theorem tagLabelsOK241_5 : checkTagLabels models5 tags241_5 = true := by decide +kernel

def tags241_6 : List (RootTag 8) := [
  (1197, [0, 1, 3, 2, 5, 4]),
  (1197, [0, 2, 3, 1, 6, 4]),
  (3298, [0, 3, 4, 7, 1, 2]),
  (1182, [1, 2, 0, 3, 6, 5]),
  (94, [1, 2, 0, 3, 5, 7]),
  (94, [2, 1, 0, 3, 6, 7]),
  (1187, [0, 1, 2, 6, 5, 4]),
  (1187, [0, 1, 4, 7, 5, 2]),
  (1187, [0, 2, 4, 7, 6, 1]),
  (86, [1, 2, 0, 6, 5, 7]),
  (77, [1, 0, 4, 3, 5, 6]),
  (1110, [1, 4, 0, 7, 3, 5]),
  (86, [1, 4, 0, 7, 3, 6]),
  (11, [1, 0, 3, 5, 6, 7]),
  (86, [1, 4, 0, 7, 5, 6]),
  (77, [2, 0, 4, 3, 6, 5]),
  (86, [2, 4, 0, 7, 3, 5]),
  (1110, [2, 4, 0, 7, 3, 6]),
  (11, [2, 0, 3, 6, 5, 7]),
  (86, [2, 4, 0, 7, 6, 5]),
  (3, [4, 0, 7, 3, 5, 6]),
  (86, [1, 2, 3, 6, 5, 4]),
  (1185, [1, 3, 4, 7, 2, 5]),
  (1185, [2, 3, 4, 7, 1, 6]),
  (86, [1, 2, 3, 6, 5, 7]),
  (1184, [1, 2, 4, 7, 6, 5]),
  (76, [1, 4, 7, 3, 5, 6]),
  (76, [2, 4, 7, 3, 6, 5])
]
theorem tagsOK241_6 : checkFootprintTags host241 6 tags241_6 = true := by decide +kernel
theorem tagLabelsOK241_6 : checkTagLabels models6 tags241_6 = true := by decide +kernel

theorem valueTagged241_0 : bTagged0 host241 tags241_4 tags241_5 tags241_6 = -6865492570560000000000000 := by decide +kernel
theorem valueTagged241_1 : bTagged1 host241 tags241_4 tags241_5 tags241_6 = 327835779072000000000000 := by decide +kernel
theorem valueTagged241_2 : bTagged2 host241 tags241_4 tags241_5 tags241_6 = -335581603008000000000000 := by decide +kernel
theorem valueTagged241_3 : bTagged3 host241 tags241_4 tags241_5 tags241_6 = 0 := by decide +kernel
theorem valueTagged241_4 : bTagged4 host241 tags241_4 tags241_5 tags241_6 = 0 := by decide +kernel
theorem valueTagged241_5 : bTagged5 host241 tags241_4 tags241_5 tags241_6 = -1318117636659646624665600 := by decide +kernel
theorem valueTagged241_6 : bTagged6 host241 tags241_4 tags241_5 tags241_6 = -7893567464836797435340800 := by decide +kernel
theorem valueTagged241_7 : bTagged7 host241 tags241_4 tags241_5 tags241_6 = 6285521083787103395721600 := by decide +kernel
theorem valueTagged241_8 : bTagged8 host241 tags241_4 tags241_5 tags241_6 = 0 := by decide +kernel
theorem valueTagged241_9 : bTagged9 host241 tags241_4 tags241_5 tags241_6 = 12302002027457060067158400 := by decide +kernel
theorem valueTagged241_10 : bTagged10 host241 tags241_4 tags241_5 tags241_6 = 0 := by decide +kernel
theorem valueTagged241_11 : bTagged11 host241 tags241_4 tags241_5 tags241_6 = -4251546284669082977068800 := by decide +kernel
theorem valueTagged241_12 : bTagged12 host241 tags241_4 tags241_5 tags241_6 = -1149171152561279553024000 := by decide +kernel
theorem valueTagged241_13 : bTagged13 host241 tags241_4 tags241_5 tags241_6 = 0 := by decide +kernel
theorem valueTagged241_14 : bTagged14 host241 tags241_4 tags241_5 tags241_6 = 0 := by decide +kernel
theorem valueTagged241_15 : bTagged15 host241 tags241_4 tags241_5 tags241_6 = 0 := by decide +kernel
theorem valueTagged241_16 : bTagged16 host241 tags241_4 tags241_5 tags241_6 = 1998779200248669184761600 := by decide +kernel
theorem valueTagged241_17 : bTagged17 host241 tags241_4 tags241_5 tags241_6 = -176457048825784126916160 := by decide +kernel
theorem valueTagged241_18 : bTagged18 host241 tags241_4 tags241_5 tags241_6 = 963212315548351210188480 := by decide +kernel
theorem valueTagged241_19 : bTagged19 host241 tags241_4 tags241_5 tags241_6 = 54253638514564265827200 := by decide +kernel
end Erdos23Certificate103R1H8Core
