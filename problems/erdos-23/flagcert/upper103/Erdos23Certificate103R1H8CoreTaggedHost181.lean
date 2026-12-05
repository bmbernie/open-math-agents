import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags181_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (30, [0, 5, 1, 2]),
  (11, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (13, [1, 3, 4, 0]),
  (11, [1, 0, 3, 5]),
  (30, [0, 3, 1, 6]),
  (3, [1, 0, 3, 7]),
  (3, [1, 0, 5, 4]),
  (3, [0, 1, 6, 4]),
  (1, [0, 1, 4, 7]),
  (13, [0, 1, 5, 6]),
  (13, [1, 5, 7, 0]),
  (13, [0, 6, 7, 1]),
  (13, [2, 4, 3, 0]),
  (3, [2, 0, 5, 3]),
  (13, [0, 6, 3, 2]),
  (1, [0, 2, 3, 7]),
  (11, [2, 0, 4, 5]),
  (13, [0, 2, 4, 6]),
  (3, [2, 0, 4, 7]),
  (13, [0, 2, 5, 6]),
  (13, [2, 5, 7, 0]),
  (13, [0, 6, 7, 2]),
  (1, [3, 4, 0, 5]),
  (13, [3, 6, 0, 4]),
  (1, [3, 4, 0, 7]),
  (3, [6, 0, 3, 5]),
  (1, [5, 7, 0, 3]),
  (11, [6, 0, 3, 7]),
  (1, [0, 6, 4, 5]),
  (1, [5, 7, 0, 4]),
  (3, [6, 0, 7, 4]),
  (13, [6, 7, 5, 0]),
  (13, [3, 4, 2, 1]),
  (13, [1, 5, 2, 3]),
  (3, [3, 1, 6, 2]),
  (1, [1, 3, 2, 7]),
  (13, [2, 5, 1, 4]),
  (1, [2, 4, 1, 6]),
  (1, [2, 4, 1, 7]),
  (3, [5, 1, 2, 6]),
  (11, [5, 1, 2, 7]),
  (1, [6, 7, 1, 2]),
  (13, [1, 3, 4, 5]),
  (11, [3, 1, 4, 6]),
  (3, [3, 1, 4, 7]),
  (13, [1, 3, 6, 5]),
  (13, [1, 5, 7, 3]),
  (13, [3, 6, 7, 1]),
  (1, [1, 5, 4, 6]),
  (3, [5, 1, 7, 4]),
  (1, [6, 7, 1, 4]),
  (13, [5, 7, 6, 1]),
  (13, [2, 4, 3, 5]),
  (13, [3, 4, 2, 6]),
  (3, [4, 2, 3, 7]),
  (12, [2, 3, 6, 5]),
  (3, [5, 2, 7, 3]),
  (3, [6, 3, 7, 2]),
  (3, [2, 4, 5, 6]),
  (13, [2, 5, 7, 4]),
  (12, [2, 6, 7, 4]),
  (13, [5, 7, 6, 2]),
  (3, [3, 4, 6, 5]),
  (12, [3, 5, 7, 4]),
  (13, [3, 6, 7, 4]),
  (13, [6, 7, 5, 3]),
  (3, [7, 5, 6, 4])
]
theorem tagsOK181_4 : checkFootprintTags host181 4 tags181_4 = true := by decide +kernel
theorem tagLabelsOK181_4 : checkTagLabels models4 tags181_4 = true := by decide +kernel

def tags181_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (94, [1, 2, 0, 5, 3]),
  (94, [0, 3, 1, 6, 2]),
  (13, [0, 1, 3, 2, 7]),
  (94, [2, 1, 0, 5, 4]),
  (77, [0, 2, 4, 1, 6]),
  (13, [0, 2, 4, 1, 7]),
  (94, [0, 5, 1, 2, 6]),
  (94, [5, 0, 1, 2, 7]),
  (77, [0, 6, 7, 1, 2]),
  (77, [1, 3, 4, 0, 5]),
  (94, [3, 0, 1, 6, 4]),
  (13, [1, 3, 4, 0, 7]),
  (94, [1, 6, 0, 3, 5]),
  (77, [1, 5, 7, 0, 3]),
  (94, [6, 1, 0, 3, 7]),
  (13, [0, 1, 5, 6, 4]),
  (13, [1, 5, 7, 0, 4]),
  (13, [0, 6, 7, 1, 4]),
  (236, [0, 5, 7, 6, 1]),
  (77, [2, 4, 3, 0, 5]),
  (236, [0, 3, 4, 2, 6]),
  (13, [2, 4, 3, 0, 7]),
  (86, [2, 6, 0, 3, 5]),
  (13, [2, 5, 7, 0, 3]),
  (77, [6, 0, 2, 3, 7]),
  (77, [2, 0, 6, 4, 5]),
  (77, [2, 5, 7, 0, 4]),
  (86, [2, 6, 0, 7, 4]),
  (236, [0, 5, 7, 6, 2]),
  (13, [3, 6, 0, 4, 5]),
  (12, [3, 5, 7, 4, 0]),
  (77, [6, 3, 4, 0, 7]),
  (77, [6, 7, 5, 0, 3]),
  (13, [6, 7, 5, 0, 4]),
  (236, [1, 2, 4, 3, 5]),
  (77, [3, 4, 2, 1, 6]),
  (13, [3, 4, 2, 1, 7]),
  (86, [3, 5, 1, 2, 6]),
  (77, [5, 1, 3, 2, 7]),
  (13, [3, 6, 7, 1, 2]),
  (13, [2, 5, 1, 4, 6]),
  (77, [5, 2, 4, 1, 7]),
  (12, [2, 6, 7, 4, 1]),
  (77, [5, 7, 6, 1, 2]),
  (77, [3, 1, 5, 4, 6]),
  (86, [3, 5, 1, 7, 4]),
  (77, [3, 6, 7, 1, 4]),
  (236, [1, 6, 7, 5, 3]),
  (13, [5, 7, 6, 1, 4]),
  (86, [2, 3, 4, 6, 5]),
  (86, [4, 5, 2, 7, 3]),
  (86, [4, 6, 3, 7, 2]),
  (86, [5, 6, 7, 3, 2]),
  (86, [2, 7, 5, 6, 4]),
  (86, [3, 7, 6, 5, 4])
]
theorem tagsOK181_5 : checkFootprintTags host181 5 tags181_5 = true := by decide +kernel
theorem tagLabelsOK181_5 : checkTagLabels models5 tags181_5 = true := by decide +kernel

def tags181_6 : List (RootTag 8) := [
  (3308, [1, 2, 4, 3, 0, 5]),
  (3308, [0, 3, 4, 2, 1, 6]),
  (236, [0, 3, 4, 2, 1, 7]),
  (3448, [0, 3, 5, 1, 2, 6]),
  (1197, [1, 5, 2, 0, 7, 3]),
  (1197, [0, 6, 3, 1, 7, 2]),
  (1197, [0, 2, 5, 1, 4, 6]),
  (1197, [2, 5, 1, 0, 7, 4]),
  (1187, [0, 2, 6, 7, 4, 1]),
  (3308, [0, 5, 7, 6, 1, 2]),
  (1197, [1, 3, 6, 0, 4, 5]),
  (1187, [1, 3, 5, 7, 4, 0]),
  (1197, [3, 6, 0, 1, 7, 4]),
  (3308, [1, 6, 7, 5, 0, 3]),
  (236, [0, 5, 7, 6, 1, 4]),
  (1260, [2, 3, 6, 0, 4, 5]),
  (1187, [2, 4, 5, 7, 3, 0]),
  (1260, [6, 2, 4, 3, 0, 7]),
  (1260, [6, 2, 5, 7, 0, 3]),
  (1260, [2, 6, 7, 5, 0, 4]),
  (1187, [6, 3, 7, 5, 4, 0]),
  (1260, [3, 2, 5, 1, 4, 6]),
  (1260, [5, 3, 4, 2, 1, 7]),
  (1187, [3, 4, 6, 7, 2, 1]),
  (1260, [5, 3, 6, 7, 1, 2]),
  (1187, [5, 2, 7, 6, 4, 1]),
  (1260, [3, 5, 7, 6, 1, 4]),
  (3440, [2, 3, 7, 6, 5, 4])
]
theorem tagsOK181_6 : checkFootprintTags host181 6 tags181_6 = true := by decide +kernel
theorem tagLabelsOK181_6 : checkTagLabels models6 tags181_6 = true := by decide +kernel

theorem valueTagged181_0 : bTagged0 host181 tags181_4 tags181_5 tags181_6 = -2054628591206400000000000 := by decide +kernel
theorem valueTagged181_1 : bTagged1 host181 tags181_4 tags181_5 tags181_6 = 0 := by decide +kernel
theorem valueTagged181_2 : bTagged2 host181 tags181_4 tags181_5 tags181_6 = -184634068032000000000000 := by decide +kernel
theorem valueTagged181_3 : bTagged3 host181 tags181_4 tags181_5 tags181_6 = 0 := by decide +kernel
theorem valueTagged181_4 : bTagged4 host181 tags181_4 tags181_5 tags181_6 = 0 := by decide +kernel
theorem valueTagged181_5 : bTagged5 host181 tags181_4 tags181_5 tags181_6 = 0 := by decide +kernel
theorem valueTagged181_6 : bTagged6 host181 tags181_4 tags181_5 tags181_6 = 0 := by decide +kernel
theorem valueTagged181_7 : bTagged7 host181 tags181_4 tags181_5 tags181_6 = 0 := by decide +kernel
theorem valueTagged181_8 : bTagged8 host181 tags181_4 tags181_5 tags181_6 = 0 := by decide +kernel
theorem valueTagged181_9 : bTagged9 host181 tags181_4 tags181_5 tags181_6 = 2530996855762865545843200 := by decide +kernel
theorem valueTagged181_10 : bTagged10 host181 tags181_4 tags181_5 tags181_6 = 0 := by decide +kernel
theorem valueTagged181_11 : bTagged11 host181 tags181_4 tags181_5 tags181_6 = -15105815032596532581772800 := by decide +kernel
theorem valueTagged181_12 : bTagged12 host181 tags181_4 tags181_5 tags181_6 = 0 := by decide +kernel
theorem valueTagged181_13 : bTagged13 host181 tags181_4 tags181_5 tags181_6 = 17041524221507600021587200 := by decide +kernel
theorem valueTagged181_14 : bTagged14 host181 tags181_4 tags181_5 tags181_6 = -4924211908938066772704000 := by decide +kernel
theorem valueTagged181_15 : bTagged15 host181 tags181_4 tags181_5 tags181_6 = 0 := by decide +kernel
theorem valueTagged181_16 : bTagged16 host181 tags181_4 tags181_5 tags181_6 = 0 := by decide +kernel
theorem valueTagged181_17 : bTagged17 host181 tags181_4 tags181_5 tags181_6 = -1062345825281239076916480 := by decide +kernel
theorem valueTagged181_18 : bTagged18 host181 tags181_4 tags181_5 tags181_6 = -89633239669289928303360 := by decide +kernel
theorem valueTagged181_19 : bTagged19 host181 tags181_4 tags181_5 tags181_6 = 3790673720718354265276800 := by decide +kernel
end Erdos23Certificate103R1H8Core
