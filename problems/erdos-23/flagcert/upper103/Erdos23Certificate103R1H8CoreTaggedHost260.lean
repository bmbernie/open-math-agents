import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags260_4 : List (RootTag 8) := [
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
  (12, [0, 6, 7, 1]),
  (13, [0, 2, 3, 4]),
  (3, [2, 0, 3, 5]),
  (3, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (13, [0, 4, 5, 2]),
  (3, [0, 2, 4, 6]),
  (3, [0, 2, 4, 7]),
  (1, [0, 2, 5, 6]),
  (1, [0, 2, 5, 7]),
  (12, [0, 6, 7, 2]),
  (3, [4, 0, 5, 3]),
  (1, [0, 4, 3, 6]),
  (1, [0, 4, 3, 7]),
  (0, [0, 3, 5, 6]),
  (0, [0, 3, 5, 7]),
  (1, [6, 7, 0, 3]),
  (3, [4, 0, 5, 6]),
  (3, [4, 0, 5, 7]),
  (12, [0, 6, 7, 4]),
  (1, [6, 7, 0, 5]),
  (3, [3, 1, 2, 4]),
  (13, [1, 3, 2, 5]),
  (3, [3, 1, 2, 6]),
  (3, [3, 1, 2, 7]),
  (3, [5, 1, 4, 2]),
  (0, [1, 2, 4, 6]),
  (0, [1, 2, 4, 7]),
  (1, [1, 5, 2, 6]),
  (1, [1, 5, 2, 7]),
  (1, [6, 7, 1, 2]),
  (13, [1, 5, 4, 3]),
  (1, [1, 3, 4, 6]),
  (1, [1, 3, 4, 7]),
  (3, [1, 3, 5, 6]),
  (3, [1, 3, 5, 7]),
  (12, [1, 6, 7, 3]),
  (3, [5, 1, 4, 6]),
  (3, [5, 1, 4, 7]),
  (1, [6, 7, 1, 4]),
  (12, [1, 6, 7, 5]),
  (12, [2, 4, 5, 3]),
  (1, [2, 3, 4, 6]),
  (1, [2, 3, 4, 7]),
  (1, [2, 3, 5, 6]),
  (1, [2, 3, 5, 7]),
  (12, [2, 6, 7, 3]),
  (1, [4, 5, 2, 6]),
  (1, [4, 5, 2, 7]),
  (1, [6, 7, 2, 4]),
  (1, [6, 7, 2, 5]),
  (1, [4, 5, 3, 6]),
  (1, [4, 5, 3, 7]),
  (1, [6, 7, 3, 4]),
  (1, [6, 7, 3, 5]),
  (12, [4, 6, 7, 5])
]
theorem tagsOK260_4 : checkFootprintTags host260 4 tags260_4 = true := by decide +kernel
theorem tagLabelsOK260_4 : checkTagLabels models4 tags260_4 = true := by decide +kernel

def tags260_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [1, 2, 0, 3, 5]),
  (30, [0, 3, 1, 2, 6]),
  (30, [0, 3, 1, 2, 7]),
  (94, [0, 5, 1, 4, 2]),
  (11, [0, 1, 2, 4, 6]),
  (11, [0, 1, 2, 4, 7]),
  (13, [0, 1, 5, 2, 6]),
  (13, [0, 1, 5, 2, 7]),
  (76, [0, 6, 7, 1, 2]),
  (94, [1, 4, 0, 5, 3]),
  (13, [0, 1, 3, 4, 6]),
  (13, [0, 1, 3, 4, 7]),
  (11, [1, 0, 3, 5, 6]),
  (11, [1, 0, 3, 5, 7]),
  (76, [1, 6, 7, 0, 3]),
  (30, [0, 5, 1, 4, 6]),
  (30, [0, 5, 1, 4, 7]),
  (76, [0, 6, 7, 1, 4]),
  (76, [1, 6, 7, 0, 5]),
  (86, [2, 4, 0, 5, 3]),
  (13, [0, 2, 3, 4, 6]),
  (13, [0, 2, 3, 4, 7]),
  (3, [2, 0, 3, 5, 6]),
  (3, [2, 0, 3, 5, 7]),
  (76, [2, 6, 7, 0, 3]),
  (13, [0, 4, 5, 2, 6]),
  (13, [0, 4, 5, 2, 7]),
  (76, [0, 6, 7, 2, 4]),
  (12, [0, 6, 7, 2, 5]),
  (3, [4, 0, 5, 3, 6]),
  (3, [4, 0, 5, 3, 7]),
  (12, [0, 6, 7, 4, 3]),
  (1, [6, 7, 0, 3, 5]),
  (76, [4, 6, 7, 0, 5]),
  (86, [3, 5, 1, 4, 2]),
  (3, [3, 1, 2, 4, 6]),
  (3, [3, 1, 2, 4, 7]),
  (13, [1, 3, 2, 5, 6]),
  (13, [1, 3, 2, 5, 7]),
  (76, [3, 6, 7, 1, 2]),
  (3, [5, 1, 4, 2, 6]),
  (3, [5, 1, 4, 2, 7]),
  (1, [6, 7, 1, 2, 4]),
  (12, [1, 6, 7, 5, 2]),
  (13, [1, 5, 4, 3, 6]),
  (13, [1, 5, 4, 3, 7]),
  (12, [1, 6, 7, 3, 4]),
  (76, [1, 6, 7, 3, 5]),
  (76, [5, 6, 7, 1, 4]),
  (12, [2, 4, 5, 3, 6]),
  (12, [2, 4, 5, 3, 7]),
  (12, [2, 6, 7, 3, 4]),
  (12, [2, 6, 7, 3, 5]),
  (12, [4, 6, 7, 5, 2]),
  (12, [4, 6, 7, 5, 3])
]
theorem tagsOK260_5 : checkFootprintTags host260 5 tags260_5 = true := by decide +kernel
theorem tagLabelsOK260_5 : checkTagLabels models5 tags260_5 = true := by decide +kernel

def tags260_6 : List (RootTag 8) := [
  (3448, [0, 3, 5, 1, 4, 2]),
  (94, [0, 3, 1, 2, 4, 6]),
  (94, [0, 3, 1, 2, 4, 7]),
  (94, [1, 2, 0, 3, 5, 6]),
  (94, [1, 2, 0, 3, 5, 7]),
  (3296, [0, 3, 6, 7, 1, 2]),
  (94, [0, 5, 1, 4, 2, 6]),
  (94, [0, 5, 1, 4, 2, 7]),
  (1100, [0, 6, 7, 1, 2, 4]),
  (1185, [0, 1, 6, 7, 5, 2]),
  (94, [1, 4, 0, 5, 3, 6]),
  (94, [1, 4, 0, 5, 3, 7]),
  (1185, [0, 1, 6, 7, 3, 4]),
  (1100, [1, 6, 7, 0, 3, 5]),
  (3296, [0, 5, 6, 7, 1, 4]),
  (86, [2, 4, 0, 5, 3, 6]),
  (86, [2, 4, 0, 5, 3, 7]),
  (1185, [0, 2, 6, 7, 3, 4]),
  (76, [2, 6, 7, 0, 3, 5]),
  (1185, [0, 4, 6, 7, 5, 2]),
  (76, [4, 6, 7, 0, 5, 3]),
  (86, [3, 5, 1, 4, 2, 6]),
  (86, [3, 5, 1, 4, 2, 7]),
  (76, [3, 6, 7, 1, 2, 4]),
  (1185, [1, 3, 6, 7, 2, 5]),
  (76, [5, 6, 7, 1, 4, 2]),
  (1185, [1, 5, 6, 7, 4, 3]),
  (1184, [2, 4, 6, 7, 5, 3])
]
theorem tagsOK260_6 : checkFootprintTags host260 6 tags260_6 = true := by decide +kernel
theorem tagLabelsOK260_6 : checkTagLabels models6 tags260_6 = true := by decide +kernel

theorem valueTagged260_0 : bTagged0 host260 tags260_4 tags260_5 tags260_6 = -5791417336166400000000000 := by decide +kernel
theorem valueTagged260_1 : bTagged1 host260 tags260_4 tags260_5 tags260_6 = 0 := by decide +kernel
theorem valueTagged260_2 : bTagged2 host260 tags260_4 tags260_5 tags260_6 = -756590731200000000000000 := by decide +kernel
theorem valueTagged260_3 : bTagged3 host260 tags260_4 tags260_5 tags260_6 = 0 := by decide +kernel
theorem valueTagged260_4 : bTagged4 host260 tags260_4 tags260_5 tags260_6 = 0 := by decide +kernel
theorem valueTagged260_5 : bTagged5 host260 tags260_4 tags260_5 tags260_6 = 0 := by decide +kernel
theorem valueTagged260_6 : bTagged6 host260 tags260_4 tags260_5 tags260_6 = -97352265529158957273600 := by decide +kernel
theorem valueTagged260_7 : bTagged7 host260 tags260_4 tags260_5 tags260_6 = -29654226403023335826931200 := by decide +kernel
theorem valueTagged260_8 : bTagged8 host260 tags260_4 tags260_5 tags260_6 = 0 := by decide +kernel
theorem valueTagged260_9 : bTagged9 host260 tags260_4 tags260_5 tags260_6 = -32524639269052466428761600 := by decide +kernel
theorem valueTagged260_10 : bTagged10 host260 tags260_4 tags260_5 tags260_6 = 0 := by decide +kernel
theorem valueTagged260_11 : bTagged11 host260 tags260_4 tags260_5 tags260_6 = 0 := by decide +kernel
theorem valueTagged260_12 : bTagged12 host260 tags260_4 tags260_5 tags260_6 = -6686805052077228149299200 := by decide +kernel
theorem valueTagged260_13 : bTagged13 host260 tags260_4 tags260_5 tags260_6 = 0 := by decide +kernel
theorem valueTagged260_14 : bTagged14 host260 tags260_4 tags260_5 tags260_6 = 6802063931833115043052800 := by decide +kernel
theorem valueTagged260_15 : bTagged15 host260 tags260_4 tags260_5 tags260_6 = 98624732093310369254400 := by decide +kernel
theorem valueTagged260_16 : bTagged16 host260 tags260_4 tags260_5 tags260_6 = 6850814880086800017561600 := by decide +kernel
theorem valueTagged260_17 : bTagged17 host260 tags260_4 tags260_5 tags260_6 = 0 := by decide +kernel
theorem valueTagged260_18 : bTagged18 host260 tags260_4 tags260_5 tags260_6 = -388421235154357051001280 := by decide +kernel
theorem valueTagged260_19 : bTagged19 host260 tags260_4 tags260_5 tags260_6 = 5692915782349075480320 := by decide +kernel
end Erdos23Certificate103R1H8Core
