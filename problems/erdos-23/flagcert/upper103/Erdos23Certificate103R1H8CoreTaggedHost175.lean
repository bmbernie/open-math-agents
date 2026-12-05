import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags175_4 : List (RootTag 8) := [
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
  (12, [0, 4, 7, 1]),
  (13, [0, 1, 5, 6]),
  (3, [1, 0, 5, 7]),
  (3, [0, 1, 6, 7]),
  (13, [2, 4, 3, 0]),
  (3, [2, 0, 5, 3]),
  (13, [0, 6, 3, 2]),
  (1, [0, 2, 3, 7]),
  (11, [2, 0, 4, 5]),
  (13, [0, 2, 4, 6]),
  (13, [2, 4, 7, 0]),
  (13, [0, 2, 5, 6]),
  (3, [2, 0, 5, 7]),
  (3, [0, 2, 6, 7]),
  (1, [3, 4, 0, 5]),
  (13, [3, 6, 0, 4]),
  (3, [4, 3, 7, 0]),
  (3, [6, 0, 3, 5]),
  (0, [0, 3, 5, 7]),
  (3, [6, 0, 3, 7]),
  (1, [0, 6, 4, 5]),
  (1, [4, 7, 0, 5]),
  (12, [0, 4, 7, 6]),
  (1, [0, 6, 5, 7]),
  (13, [3, 4, 2, 1]),
  (13, [1, 5, 2, 3]),
  (3, [3, 1, 6, 2]),
  (1, [1, 3, 2, 7]),
  (13, [2, 5, 1, 4]),
  (1, [2, 4, 1, 6]),
  (3, [4, 2, 7, 1]),
  (3, [5, 1, 2, 6]),
  (3, [5, 1, 2, 7]),
  (0, [1, 2, 6, 7]),
  (13, [1, 3, 4, 5]),
  (11, [3, 1, 4, 6]),
  (13, [3, 4, 7, 1]),
  (13, [1, 3, 6, 5]),
  (3, [1, 3, 5, 7]),
  (3, [3, 1, 6, 7]),
  (1, [1, 5, 4, 6]),
  (12, [1, 4, 7, 5]),
  (1, [4, 7, 1, 6]),
  (1, [1, 5, 6, 7]),
  (13, [2, 4, 3, 5]),
  (13, [3, 4, 2, 6]),
  (11, [4, 2, 3, 7]),
  (12, [2, 3, 6, 5]),
  (1, [2, 5, 3, 7]),
  (1, [3, 6, 2, 7]),
  (3, [2, 4, 5, 6]),
  (13, [2, 4, 7, 5]),
  (3, [4, 2, 7, 6]),
  (1, [2, 5, 6, 7]),
  (3, [3, 4, 6, 5]),
  (3, [4, 3, 7, 5]),
  (13, [3, 4, 7, 6]),
  (1, [3, 6, 5, 7]),
  (1, [4, 7, 5, 6])
]
theorem tagsOK175_4 : checkFootprintTags host175 4 tags175_4 = true := by decide +kernel
theorem tagLabelsOK175_4 : checkTagLabels models4 tags175_4 = true := by decide +kernel

def tags175_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (94, [1, 2, 0, 5, 3]),
  (94, [0, 3, 1, 6, 2]),
  (13, [0, 1, 3, 2, 7]),
  (94, [2, 1, 0, 5, 4]),
  (77, [0, 2, 4, 1, 6]),
  (86, [0, 4, 2, 7, 1]),
  (94, [0, 5, 1, 2, 6]),
  (30, [0, 5, 1, 2, 7]),
  (11, [0, 1, 2, 6, 7]),
  (77, [1, 3, 4, 0, 5]),
  (94, [3, 0, 1, 6, 4]),
  (86, [1, 4, 3, 7, 0]),
  (94, [1, 6, 0, 3, 5]),
  (11, [1, 0, 3, 5, 7]),
  (30, [0, 3, 1, 6, 7]),
  (13, [0, 1, 5, 6, 4]),
  (76, [1, 4, 7, 0, 5]),
  (76, [0, 4, 7, 1, 6]),
  (13, [0, 1, 5, 6, 7]),
  (77, [2, 4, 3, 0, 5]),
  (236, [0, 3, 4, 2, 6]),
  (77, [4, 2, 0, 3, 7]),
  (86, [2, 6, 0, 3, 5]),
  (3, [2, 0, 5, 3, 7]),
  (13, [0, 6, 3, 2, 7]),
  (77, [2, 0, 6, 4, 5]),
  (77, [2, 4, 7, 0, 5]),
  (86, [0, 4, 2, 7, 6]),
  (13, [0, 2, 5, 6, 7]),
  (13, [3, 6, 0, 4, 5]),
  (3, [4, 3, 7, 0, 5]),
  (86, [4, 6, 3, 0, 7]),
  (3, [6, 0, 3, 5, 7]),
  (12, [0, 4, 7, 6, 5]),
  (236, [1, 2, 4, 3, 5]),
  (77, [3, 4, 2, 1, 6]),
  (77, [4, 3, 1, 2, 7]),
  (86, [3, 5, 1, 2, 6]),
  (13, [1, 5, 2, 3, 7]),
  (3, [3, 1, 6, 2, 7]),
  (13, [2, 5, 1, 4, 6]),
  (86, [4, 5, 2, 1, 7]),
  (3, [4, 2, 7, 1, 6]),
  (3, [5, 1, 2, 6, 7]),
  (77, [3, 1, 5, 4, 6]),
  (86, [1, 4, 3, 7, 5]),
  (77, [3, 4, 7, 1, 6]),
  (13, [1, 3, 6, 5, 7]),
  (12, [1, 4, 7, 5, 6]),
  (86, [2, 3, 4, 6, 5]),
  (77, [4, 2, 5, 3, 7]),
  (77, [4, 3, 6, 2, 7]),
  (12, [2, 3, 6, 5, 7]),
  (13, [2, 4, 7, 5, 6]),
  (13, [3, 4, 7, 6, 5])
]
theorem tagsOK175_5 : checkFootprintTags host175 5 tags175_5 = true := by decide +kernel
theorem tagLabelsOK175_5 : checkTagLabels models5 tags175_5 = true := by decide +kernel

def tags175_6 : List (RootTag 8) := [
  (3308, [1, 2, 4, 3, 0, 5]),
  (3308, [0, 3, 4, 2, 1, 6]),
  (1260, [4, 0, 1, 3, 2, 7]),
  (3448, [0, 3, 5, 1, 2, 6]),
  (94, [1, 2, 0, 5, 3, 7]),
  (94, [0, 3, 1, 6, 2, 7]),
  (1197, [0, 2, 5, 1, 4, 6]),
  (3298, [2, 1, 4, 7, 0, 5]),
  (1110, [0, 4, 2, 7, 1, 6]),
  (94, [0, 5, 1, 2, 6, 7]),
  (1197, [1, 3, 6, 0, 4, 5]),
  (1110, [1, 4, 3, 7, 0, 5]),
  (3298, [3, 0, 4, 7, 1, 6]),
  (94, [1, 6, 0, 3, 5, 7]),
  (1185, [0, 1, 4, 7, 5, 6]),
  (1260, [2, 3, 6, 0, 4, 5]),
  (1109, [2, 4, 3, 7, 0, 5]),
  (1260, [4, 0, 6, 3, 2, 7]),
  (86, [2, 6, 0, 3, 5, 7]),
  (1187, [2, 0, 4, 7, 6, 5]),
  (86, [4, 6, 3, 0, 7, 5]),
  (1260, [3, 2, 5, 1, 4, 6]),
  (1260, [4, 1, 5, 2, 3, 7]),
  (1109, [3, 4, 2, 7, 1, 6]),
  (86, [3, 5, 1, 2, 6, 7]),
  (86, [4, 5, 2, 1, 7, 6]),
  (1187, [3, 1, 4, 7, 5, 6]),
  (1187, [4, 2, 3, 6, 5, 7])
]
theorem tagsOK175_6 : checkFootprintTags host175 6 tags175_6 = true := by decide +kernel
theorem tagLabelsOK175_6 : checkTagLabels models6 tags175_6 = true := by decide +kernel

theorem valueTagged175_0 : bTagged0 host175 tags175_4 tags175_5 tags175_6 = 256507188019200000000000 := by decide +kernel
theorem valueTagged175_1 : bTagged1 host175 tags175_4 tags175_5 tags175_6 = 0 := by decide +kernel
theorem valueTagged175_2 : bTagged2 host175 tags175_4 tags175_5 tags175_6 = 28311075552000000000000 := by decide +kernel
theorem valueTagged175_3 : bTagged3 host175 tags175_4 tags175_5 tags175_6 = 0 := by decide +kernel
theorem valueTagged175_4 : bTagged4 host175 tags175_4 tags175_5 tags175_6 = 0 := by decide +kernel
theorem valueTagged175_5 : bTagged5 host175 tags175_4 tags175_5 tags175_6 = 0 := by decide +kernel
theorem valueTagged175_6 : bTagged6 host175 tags175_4 tags175_5 tags175_6 = 0 := by decide +kernel
theorem valueTagged175_7 : bTagged7 host175 tags175_4 tags175_5 tags175_6 = 8403667881253832846361600 := by decide +kernel
theorem valueTagged175_8 : bTagged8 host175 tags175_4 tags175_5 tags175_6 = -3070953729912258188985600 := by decide +kernel
theorem valueTagged175_9 : bTagged9 host175 tags175_4 tags175_5 tags175_6 = -1833554681246054966025600 := by decide +kernel
theorem valueTagged175_10 : bTagged10 host175 tags175_4 tags175_5 tags175_6 = 0 := by decide +kernel
theorem valueTagged175_11 : bTagged11 host175 tags175_4 tags175_5 tags175_6 = -5726294458761361834828800 := by decide +kernel
theorem valueTagged175_12 : bTagged12 host175 tags175_4 tags175_5 tags175_6 = 1621477734012481316486400 := by decide +kernel
theorem valueTagged175_13 : bTagged13 host175 tags175_4 tags175_5 tags175_6 = -3200164326225183624019200 := by decide +kernel
theorem valueTagged175_14 : bTagged14 host175 tags175_4 tags175_5 tags175_6 = 1545302053954100901024000 := by decide +kernel
theorem valueTagged175_15 : bTagged15 host175 tags175_4 tags175_5 tags175_6 = 0 := by decide +kernel
theorem valueTagged175_16 : bTagged16 host175 tags175_4 tags175_5 tags175_6 = 146521530616871285107200 := by decide +kernel
theorem valueTagged175_17 : bTagged17 host175 tags175_4 tags175_5 tags175_6 = 2102872079338685696991360 := by decide +kernel
theorem valueTagged175_18 : bTagged18 host175 tags175_4 tags175_5 tags175_6 = -824803479118386929682720 := by decide +kernel
theorem valueTagged175_19 : bTagged19 host175 tags175_4 tags175_5 tags175_6 = 492886839400997199246720 := by decide +kernel
end Erdos23Certificate103R1H8Core
