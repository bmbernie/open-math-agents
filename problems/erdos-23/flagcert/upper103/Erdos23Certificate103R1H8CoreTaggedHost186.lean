import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags186_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (30, [0, 5, 1, 2]),
  (13, [0, 2, 6, 1]),
  (11, [0, 1, 2, 7]),
  (13, [1, 3, 4, 0]),
  (11, [1, 0, 3, 5]),
  (13, [1, 3, 6, 0]),
  (13, [0, 1, 3, 7]),
  (3, [1, 0, 5, 4]),
  (1, [0, 1, 4, 6]),
  (3, [0, 1, 7, 4]),
  (3, [1, 0, 5, 6]),
  (13, [0, 1, 5, 7]),
  (3, [0, 1, 7, 6]),
  (13, [2, 4, 3, 0]),
  (3, [2, 0, 5, 3]),
  (13, [2, 6, 3, 0]),
  (3, [0, 2, 7, 3]),
  (11, [2, 0, 4, 5]),
  (11, [2, 0, 4, 6]),
  (13, [0, 2, 4, 7]),
  (11, [2, 0, 5, 6]),
  (13, [0, 2, 5, 7]),
  (13, [0, 2, 6, 7]),
  (1, [3, 4, 0, 5]),
  (3, [3, 4, 6, 0]),
  (12, [0, 3, 4, 7]),
  (1, [3, 6, 0, 5]),
  (1, [0, 7, 3, 5]),
  (12, [0, 3, 6, 7]),
  (0, [0, 4, 5, 6]),
  (1, [0, 7, 4, 5]),
  (1, [0, 7, 4, 6]),
  (1, [0, 7, 5, 6]),
  (13, [3, 4, 2, 1]),
  (13, [1, 5, 2, 3]),
  (13, [3, 6, 2, 1]),
  (1, [1, 3, 2, 7]),
  (13, [2, 5, 1, 4]),
  (3, [2, 4, 6, 1]),
  (1, [2, 4, 1, 7]),
  (13, [2, 5, 1, 6]),
  (3, [5, 1, 2, 7]),
  (1, [2, 6, 1, 7]),
  (13, [1, 3, 4, 5]),
  (11, [3, 1, 4, 6]),
  (3, [3, 1, 4, 7]),
  (13, [1, 3, 6, 5]),
  (3, [1, 3, 5, 7]),
  (3, [3, 1, 6, 7]),
  (1, [1, 5, 4, 6]),
  (1, [1, 5, 4, 7]),
  (0, [1, 4, 6, 7]),
  (1, [1, 5, 6, 7]),
  (13, [2, 4, 3, 5]),
  (30, [2, 3, 4, 6]),
  (3, [4, 2, 3, 7]),
  (13, [2, 6, 3, 5]),
  (1, [2, 5, 3, 7]),
  (3, [6, 2, 3, 7]),
  (11, [2, 4, 5, 6]),
  (3, [2, 4, 5, 7]),
  (3, [2, 4, 6, 7]),
  (3, [2, 5, 6, 7]),
  (3, [3, 4, 6, 5]),
  (1, [3, 4, 5, 7]),
  (3, [3, 4, 6, 7]),
  (1, [3, 6, 5, 7]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK186_4 : checkFootprintTags host186 4 tags186_4 = true := by decide +kernel
theorem tagLabelsOK186_4 : checkTagLabels models4 tags186_4 = true := by decide +kernel

def tags186_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (94, [1, 2, 0, 5, 3]),
  (236, [0, 3, 6, 2, 1]),
  (77, [0, 1, 3, 2, 7]),
  (94, [2, 1, 0, 5, 4]),
  (77, [2, 0, 1, 4, 6]),
  (77, [0, 2, 4, 1, 7]),
  (94, [2, 1, 0, 5, 6]),
  (94, [0, 5, 1, 2, 7]),
  (77, [0, 2, 6, 1, 7]),
  (77, [1, 3, 4, 0, 5]),
  (77, [3, 1, 0, 4, 6]),
  (86, [0, 3, 1, 4, 7]),
  (77, [1, 3, 6, 0, 5]),
  (77, [1, 0, 7, 3, 5]),
  (86, [0, 3, 1, 6, 7]),
  (3, [1, 0, 5, 4, 6]),
  (13, [0, 1, 5, 7, 4]),
  (3, [0, 1, 7, 4, 6]),
  (13, [0, 1, 5, 7, 6]),
  (77, [2, 4, 3, 0, 5]),
  (94, [2, 3, 4, 6, 0]),
  (86, [0, 4, 2, 3, 7]),
  (77, [2, 6, 3, 0, 5]),
  (13, [0, 2, 5, 7, 3]),
  (86, [0, 6, 2, 3, 7]),
  (75, [2, 0, 4, 5, 6]),
  (77, [2, 0, 7, 4, 5]),
  (77, [2, 0, 7, 4, 6]),
  (77, [2, 0, 7, 5, 6]),
  (3, [3, 4, 6, 0, 5]),
  (12, [0, 3, 4, 7, 5]),
  (76, [3, 0, 7, 4, 6]),
  (12, [0, 3, 6, 7, 5]),
  (1, [0, 7, 4, 5, 6]),
  (236, [1, 2, 4, 3, 5]),
  (94, [3, 2, 4, 6, 1]),
  (13, [3, 4, 2, 1, 7]),
  (236, [1, 2, 6, 3, 5]),
  (13, [1, 5, 2, 3, 7]),
  (13, [3, 6, 2, 1, 7]),
  (77, [2, 5, 1, 4, 6]),
  (13, [2, 5, 1, 4, 7]),
  (3, [2, 4, 6, 1, 7]),
  (13, [2, 5, 1, 6, 7]),
  (77, [3, 1, 5, 4, 6]),
  (13, [1, 3, 4, 5, 7]),
  (11, [3, 1, 4, 6, 7]),
  (13, [1, 3, 6, 5, 7]),
  (1, [1, 5, 4, 6, 7]),
  (94, [2, 3, 4, 6, 5]),
  (13, [2, 4, 3, 5, 7]),
  (30, [2, 3, 4, 6, 7]),
  (13, [2, 6, 3, 5, 7]),
  (11, [2, 4, 5, 6, 7]),
  (3, [3, 4, 6, 5, 7])
]
theorem tagsOK186_5 : checkFootprintTags host186 5 tags186_5 = true := by decide +kernel
theorem tagLabelsOK186_5 : checkTagLabels models5 tags186_5 = true := by decide +kernel

def tags186_6 : List (RootTag 8) := [
  (3308, [1, 2, 4, 3, 0, 5]),
  (3308, [2, 3, 1, 0, 4, 6]),
  (1260, [0, 3, 4, 2, 1, 7]),
  (3308, [1, 2, 6, 3, 0, 5]),
  (1197, [0, 1, 5, 2, 3, 7]),
  (1260, [0, 3, 6, 2, 1, 7]),
  (1118, [2, 1, 0, 5, 4, 6]),
  (1197, [0, 2, 5, 1, 4, 7]),
  (1109, [0, 2, 4, 6, 1, 7]),
  (1197, [0, 2, 5, 1, 6, 7]),
  (1109, [1, 3, 4, 6, 0, 5]),
  (1187, [1, 0, 3, 4, 7, 5]),
  (1110, [3, 0, 1, 7, 4, 6]),
  (1187, [1, 0, 3, 6, 7, 5]),
  (13, [0, 1, 5, 7, 4, 6]),
  (1118, [2, 3, 4, 6, 0, 5]),
  (1187, [2, 0, 4, 3, 7, 5]),
  (3298, [2, 3, 0, 7, 4, 6]),
  (1187, [2, 0, 6, 3, 7, 5]),
  (1101, [2, 0, 7, 4, 5, 6]),
  (76, [3, 0, 7, 4, 6, 5]),
  (3308, [2, 3, 1, 5, 4, 6]),
  (236, [1, 2, 4, 3, 5, 7]),
  (94, [3, 2, 4, 6, 1, 7]),
  (236, [1, 2, 6, 3, 5, 7]),
  (77, [2, 5, 1, 4, 6, 7]),
  (77, [3, 1, 5, 4, 6, 7]),
  (94, [2, 3, 4, 6, 5, 7])
]
theorem tagsOK186_6 : checkFootprintTags host186 6 tags186_6 = true := by decide +kernel
theorem tagLabelsOK186_6 : checkTagLabels models6 tags186_6 = true := by decide +kernel

theorem valueTagged186_0 : bTagged0 host186 tags186_4 tags186_5 tags186_6 = 1302632330688000000000000 := by decide +kernel
theorem valueTagged186_1 : bTagged1 host186 tags186_4 tags186_5 tags186_6 = 0 := by decide +kernel
theorem valueTagged186_2 : bTagged2 host186 tags186_4 tags186_5 tags186_6 = -231035090400000000000000 := by decide +kernel
theorem valueTagged186_3 : bTagged3 host186 tags186_4 tags186_5 tags186_6 = 0 := by decide +kernel
theorem valueTagged186_4 : bTagged4 host186 tags186_4 tags186_5 tags186_6 = 0 := by decide +kernel
theorem valueTagged186_5 : bTagged5 host186 tags186_4 tags186_5 tags186_6 = 0 := by decide +kernel
theorem valueTagged186_6 : bTagged6 host186 tags186_4 tags186_5 tags186_6 = -6487362408371281696252800 := by decide +kernel
theorem valueTagged186_7 : bTagged7 host186 tags186_4 tags186_5 tags186_6 = 6668714453349729794428800 := by decide +kernel
theorem valueTagged186_8 : bTagged8 host186 tags186_4 tags186_5 tags186_6 = -2176298125610246265844800 := by decide +kernel
theorem valueTagged186_9 : bTagged9 host186 tags186_4 tags186_5 tags186_6 = -9038469034015023620505600 := by decide +kernel
theorem valueTagged186_10 : bTagged10 host186 tags186_4 tags186_5 tags186_6 = 0 := by decide +kernel
theorem valueTagged186_11 : bTagged11 host186 tags186_4 tags186_5 tags186_6 = 5669265171849802226968320 := by decide +kernel
theorem valueTagged186_12 : bTagged12 host186 tags186_4 tags186_5 tags186_6 = 1232746548112695188390400 := by decide +kernel
theorem valueTagged186_13 : bTagged13 host186 tags186_4 tags186_5 tags186_6 = 4525448204055448986624000 := by decide +kernel
theorem valueTagged186_14 : bTagged14 host186 tags186_4 tags186_5 tags186_6 = 0 := by decide +kernel
theorem valueTagged186_15 : bTagged15 host186 tags186_4 tags186_5 tags186_6 = 0 := by decide +kernel
theorem valueTagged186_16 : bTagged16 host186 tags186_4 tags186_5 tags186_6 = 222723773069574854764800 := by decide +kernel
theorem valueTagged186_17 : bTagged17 host186 tags186_4 tags186_5 tags186_6 = -1019460539827371027673920 := by decide +kernel
theorem valueTagged186_18 : bTagged18 host186 tags186_4 tags186_5 tags186_6 = 13147659295632383921280 := by decide +kernel
theorem valueTagged186_19 : bTagged19 host186 tags186_4 tags186_5 tags186_6 = -740307676494071391153600 := by decide +kernel
end Erdos23Certificate103R1H8Core
