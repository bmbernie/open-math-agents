import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags127_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (3, [0, 1, 2, 5]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (13, [0, 1, 3, 4]),
  (3, [1, 0, 3, 5]),
  (3, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (13, [0, 4, 5, 1]),
  (13, [0, 4, 6, 1]),
  (3, [0, 1, 4, 7]),
  (1, [0, 1, 5, 6]),
  (12, [0, 5, 7, 1]),
  (12, [0, 6, 7, 1]),
  (13, [0, 2, 3, 4]),
  (3, [2, 0, 3, 5]),
  (3, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (13, [0, 4, 5, 2]),
  (13, [0, 4, 6, 2]),
  (3, [0, 2, 4, 7]),
  (1, [0, 2, 5, 6]),
  (12, [0, 5, 7, 2]),
  (12, [0, 6, 7, 2]),
  (3, [4, 0, 5, 3]),
  (3, [4, 0, 6, 3]),
  (1, [0, 4, 3, 7]),
  (0, [0, 3, 5, 6]),
  (1, [5, 7, 0, 3]),
  (1, [6, 7, 0, 3]),
  (11, [4, 0, 5, 6]),
  (13, [4, 5, 7, 0]),
  (13, [4, 6, 7, 0]),
  (3, [7, 5, 6, 0]),
  (3, [3, 1, 2, 4]),
  (3, [3, 1, 2, 5]),
  (3, [3, 1, 2, 6]),
  (3, [3, 1, 2, 7]),
  (1, [4, 5, 1, 2]),
  (1, [4, 6, 1, 2]),
  (0, [1, 2, 4, 7]),
  (0, [1, 2, 5, 6]),
  (1, [5, 7, 1, 2]),
  (1, [6, 7, 1, 2]),
  (12, [1, 4, 5, 3]),
  (12, [1, 4, 6, 3]),
  (1, [1, 3, 4, 7]),
  (1, [1, 3, 5, 6]),
  (12, [1, 5, 7, 3]),
  (12, [1, 6, 7, 3]),
  (3, [4, 5, 6, 1]),
  (3, [5, 4, 7, 1]),
  (3, [6, 4, 7, 1]),
  (3, [7, 5, 6, 1]),
  (12, [2, 4, 5, 3]),
  (12, [2, 4, 6, 3]),
  (1, [2, 3, 4, 7]),
  (1, [2, 3, 5, 6]),
  (12, [2, 5, 7, 3]),
  (12, [2, 6, 7, 3]),
  (3, [4, 5, 6, 2]),
  (3, [5, 4, 7, 2]),
  (3, [6, 4, 7, 2]),
  (3, [7, 5, 6, 2]),
  (3, [4, 5, 6, 3]),
  (3, [5, 4, 7, 3]),
  (3, [6, 4, 7, 3]),
  (3, [7, 5, 6, 3]),
  (30, [4, 7, 5, 6])
]
theorem tagsOK127_4 : checkFootprintTags host127 4 tags127_4 = true := by decide +kernel
theorem tagLabelsOK127_4 : checkTagLabels models4 tags127_4 = true := by decide +kernel

def tags127_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (30, [0, 3, 1, 2, 5]),
  (30, [0, 3, 1, 2, 6]),
  (30, [0, 3, 1, 2, 7]),
  (77, [0, 4, 5, 1, 2]),
  (77, [0, 4, 6, 1, 2]),
  (11, [0, 1, 2, 4, 7]),
  (3, [0, 1, 2, 5, 6]),
  (76, [0, 5, 7, 1, 2]),
  (76, [0, 6, 7, 1, 2]),
  (86, [1, 4, 0, 5, 3]),
  (86, [1, 4, 0, 6, 3]),
  (13, [0, 1, 3, 4, 7]),
  (3, [1, 0, 3, 5, 6]),
  (76, [1, 5, 7, 0, 3]),
  (76, [1, 6, 7, 0, 3]),
  (77, [4, 0, 1, 5, 6]),
  (86, [0, 5, 4, 7, 1]),
  (86, [0, 6, 4, 7, 1]),
  (76, [7, 0, 1, 5, 6]),
  (86, [2, 4, 0, 5, 3]),
  (86, [2, 4, 0, 6, 3]),
  (13, [0, 2, 3, 4, 7]),
  (3, [2, 0, 3, 5, 6]),
  (76, [2, 5, 7, 0, 3]),
  (76, [2, 6, 7, 0, 3]),
  (77, [4, 0, 2, 5, 6]),
  (86, [0, 5, 4, 7, 2]),
  (86, [0, 6, 4, 7, 2]),
  (76, [7, 0, 2, 5, 6]),
  (11, [4, 0, 5, 6, 3]),
  (13, [4, 5, 7, 0, 3]),
  (13, [4, 6, 7, 0, 3]),
  (3, [7, 5, 6, 0, 3]),
  (94, [4, 7, 5, 6, 0]),
  (76, [3, 4, 5, 1, 2]),
  (76, [3, 4, 6, 1, 2]),
  (3, [3, 1, 2, 4, 7]),
  (3, [3, 1, 2, 5, 6]),
  (76, [3, 5, 7, 1, 2]),
  (76, [3, 6, 7, 1, 2]),
  (3, [4, 5, 6, 1, 2]),
  (3, [5, 4, 7, 1, 2]),
  (3, [6, 4, 7, 1, 2]),
  (3, [7, 5, 6, 1, 2]),
  (76, [4, 1, 3, 5, 6]),
  (76, [5, 1, 3, 4, 7]),
  (76, [6, 1, 3, 4, 7]),
  (76, [7, 1, 3, 5, 6]),
  (30, [4, 7, 5, 6, 1]),
  (76, [4, 2, 3, 5, 6]),
  (76, [5, 2, 3, 4, 7]),
  (76, [6, 2, 3, 4, 7]),
  (76, [7, 2, 3, 5, 6]),
  (30, [4, 7, 5, 6, 2]),
  (30, [4, 7, 5, 6, 3])
]
theorem tagsOK127_5 : checkFootprintTags host127 5 tags127_5 = true := by decide +kernel
theorem tagLabelsOK127_5 : checkTagLabels models5 tags127_5 = true := by decide +kernel

def tags127_6 : List (RootTag 8) := [
  (3298, [0, 3, 4, 5, 1, 2]),
  (3298, [0, 3, 4, 6, 1, 2]),
  (94, [0, 3, 1, 2, 4, 7]),
  (30, [0, 3, 1, 2, 5, 6]),
  (3296, [0, 3, 5, 7, 1, 2]),
  (3296, [0, 3, 6, 7, 1, 2]),
  (1109, [0, 4, 5, 6, 1, 2]),
  (1110, [0, 5, 4, 7, 1, 2]),
  (1110, [0, 6, 4, 7, 1, 2]),
  (1108, [0, 7, 5, 6, 1, 2]),
  (1110, [4, 1, 0, 3, 5, 6]),
  (1196, [1, 5, 4, 0, 7, 3]),
  (1196, [1, 6, 4, 0, 7, 3]),
  (1108, [1, 7, 5, 6, 0, 3]),
  (3298, [4, 7, 0, 1, 5, 6]),
  (1110, [4, 2, 0, 3, 5, 6]),
  (1196, [2, 5, 4, 0, 7, 3]),
  (1196, [2, 6, 4, 0, 7, 3]),
  (1108, [2, 7, 5, 6, 0, 3]),
  (3298, [4, 7, 0, 2, 5, 6]),
  (94, [4, 7, 5, 6, 0, 3]),
  (1108, [3, 4, 5, 6, 1, 2]),
  (1108, [3, 5, 4, 7, 1, 2]),
  (1108, [3, 6, 4, 7, 1, 2]),
  (1108, [3, 7, 5, 6, 1, 2]),
  (30, [4, 7, 5, 6, 1, 2]),
  (3296, [4, 7, 1, 3, 5, 6]),
  (3296, [4, 7, 2, 3, 5, 6])
]
theorem tagsOK127_6 : checkFootprintTags host127 6 tags127_6 = true := by decide +kernel
theorem tagLabelsOK127_6 : checkTagLabels models6 tags127_6 = true := by decide +kernel

theorem valueTagged127_0 : bTagged0 host127 tags127_4 tags127_5 tags127_6 = -5305820735692800000000000 := by decide +kernel
theorem valueTagged127_1 : bTagged1 host127 tags127_4 tags127_5 tags127_6 = 0 := by decide +kernel
theorem valueTagged127_2 : bTagged2 host127 tags127_4 tags127_5 tags127_6 = -779593651200000000000000 := by decide +kernel
theorem valueTagged127_3 : bTagged3 host127 tags127_4 tags127_5 tags127_6 = 0 := by decide +kernel
theorem valueTagged127_4 : bTagged4 host127 tags127_4 tags127_5 tags127_6 = 0 := by decide +kernel
theorem valueTagged127_5 : bTagged5 host127 tags127_4 tags127_5 tags127_6 = 0 := by decide +kernel
theorem valueTagged127_6 : bTagged6 host127 tags127_4 tags127_5 tags127_6 = 0 := by decide +kernel
theorem valueTagged127_7 : bTagged7 host127 tags127_4 tags127_5 tags127_6 = 1043637886570354687756800 := by decide +kernel
theorem valueTagged127_8 : bTagged8 host127 tags127_4 tags127_5 tags127_6 = -15598497465443026920153600 := by decide +kernel
theorem valueTagged127_9 : bTagged9 host127 tags127_4 tags127_5 tags127_6 = 0 := by decide +kernel
theorem valueTagged127_10 : bTagged10 host127 tags127_4 tags127_5 tags127_6 = -47516464688253144192000 := by decide +kernel
theorem valueTagged127_11 : bTagged11 host127 tags127_4 tags127_5 tags127_6 = 0 := by decide +kernel
theorem valueTagged127_12 : bTagged12 host127 tags127_4 tags127_5 tags127_6 = 24501344686482316707072000 := by decide +kernel
theorem valueTagged127_13 : bTagged13 host127 tags127_4 tags127_5 tags127_6 = 0 := by decide +kernel
theorem valueTagged127_14 : bTagged14 host127 tags127_4 tags127_5 tags127_6 = 0 := by decide +kernel
theorem valueTagged127_15 : bTagged15 host127 tags127_4 tags127_5 tags127_6 = -933578577480020868403200 := by decide +kernel
theorem valueTagged127_16 : bTagged16 host127 tags127_4 tags127_5 tags127_6 = -4990795328871922698547200 := by decide +kernel
theorem valueTagged127_17 : bTagged17 host127 tags127_4 tags127_5 tags127_6 = 104567768377394940829440 := by decide +kernel
theorem valueTagged127_18 : bTagged18 host127 tags127_4 tags127_5 tags127_6 = 1403825472833340238496640 := by decide +kernel
theorem valueTagged127_19 : bTagged19 host127 tags127_4 tags127_5 tags127_6 = 544156611585982690375680 := by decide +kernel
end Erdos23Certificate103R1H8Core
