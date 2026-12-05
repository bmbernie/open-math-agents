import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags272_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (13, [0, 1, 5, 2]),
  (13, [0, 2, 6, 1]),
  (3, [0, 1, 2, 7]),
  (13, [0, 1, 3, 4]),
  (11, [1, 0, 3, 5]),
  (3, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (30, [0, 5, 1, 4]),
  (3, [0, 1, 4, 6]),
  (3, [0, 1, 4, 7]),
  (3, [1, 0, 5, 6]),
  (13, [1, 5, 7, 0]),
  (1, [0, 1, 6, 7]),
  (13, [0, 2, 3, 4]),
  (3, [2, 0, 3, 5]),
  (11, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (13, [0, 4, 5, 2]),
  (13, [0, 2, 6, 4]),
  (3, [0, 2, 4, 7]),
  (3, [2, 0, 6, 5]),
  (12, [0, 5, 7, 2]),
  (3, [2, 0, 6, 7]),
  (3, [4, 0, 5, 3]),
  (1, [0, 4, 3, 6]),
  (1, [0, 4, 3, 7]),
  (0, [0, 3, 5, 6]),
  (1, [5, 7, 0, 3]),
  (0, [0, 3, 6, 7]),
  (3, [4, 0, 5, 6]),
  (13, [4, 5, 7, 0]),
  (1, [0, 4, 6, 7]),
  (1, [5, 7, 0, 6]),
  (3, [3, 1, 2, 4]),
  (13, [1, 3, 2, 5]),
  (13, [2, 3, 1, 6]),
  (3, [3, 1, 2, 7]),
  (3, [5, 1, 4, 2]),
  (1, [2, 6, 1, 4]),
  (0, [1, 2, 4, 7]),
  (12, [1, 2, 6, 5]),
  (3, [5, 1, 7, 2]),
  (1, [2, 6, 1, 7]),
  (13, [1, 5, 4, 3]),
  (1, [1, 3, 4, 6]),
  (1, [1, 3, 4, 7]),
  (3, [1, 3, 5, 6]),
  (13, [1, 5, 7, 3]),
  (1, [1, 3, 6, 7]),
  (3, [5, 1, 4, 6]),
  (11, [5, 1, 4, 7]),
  (0, [1, 4, 6, 7]),
  (3, [5, 1, 7, 6]),
  (12, [2, 4, 5, 3]),
  (3, [2, 3, 6, 4]),
  (1, [2, 3, 4, 7]),
  (3, [2, 3, 6, 5]),
  (12, [2, 5, 7, 3]),
  (3, [2, 3, 6, 7]),
  (12, [2, 4, 5, 6]),
  (3, [5, 4, 7, 2]),
  (1, [2, 6, 4, 7]),
  (12, [2, 5, 7, 6]),
  (1, [4, 5, 3, 6]),
  (3, [5, 4, 7, 3]),
  (0, [3, 4, 6, 7]),
  (1, [5, 7, 3, 6]),
  (3, [5, 4, 7, 6])
]
theorem tagsOK272_4 : checkFootprintTags host272 4 tags272_4 = true := by decide +kernel
theorem tagLabelsOK272_4 : checkTagLabels models4 tags272_4 = true := by decide +kernel

def tags272_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [1, 2, 0, 3, 5]),
  (94, [2, 1, 0, 3, 6]),
  (30, [0, 3, 1, 2, 7]),
  (94, [0, 5, 1, 4, 2]),
  (77, [0, 2, 6, 1, 4]),
  (11, [0, 1, 2, 4, 7]),
  (86, [1, 2, 0, 6, 5]),
  (86, [0, 5, 1, 7, 2]),
  (13, [0, 2, 6, 1, 7]),
  (94, [1, 4, 0, 5, 3]),
  (13, [0, 1, 3, 4, 6]),
  (13, [0, 1, 3, 4, 7]),
  (11, [1, 0, 3, 5, 6]),
  (77, [1, 5, 7, 0, 3]),
  (3, [1, 0, 3, 6, 7]),
  (30, [0, 5, 1, 4, 6]),
  (94, [5, 0, 1, 4, 7]),
  (3, [0, 1, 4, 6, 7]),
  (13, [1, 5, 7, 0, 6]),
  (86, [2, 4, 0, 5, 3]),
  (77, [2, 0, 4, 3, 6]),
  (13, [0, 2, 3, 4, 7]),
  (11, [2, 0, 3, 6, 5]),
  (76, [2, 5, 7, 0, 3]),
  (11, [2, 0, 3, 6, 7]),
  (86, [2, 4, 0, 5, 6]),
  (86, [0, 5, 4, 7, 2]),
  (13, [0, 2, 6, 4, 7]),
  (76, [2, 5, 7, 0, 6]),
  (3, [4, 0, 5, 3, 6]),
  (13, [4, 5, 7, 0, 3]),
  (1, [0, 4, 3, 6, 7]),
  (1, [5, 7, 0, 3, 6]),
  (13, [4, 5, 7, 0, 6]),
  (86, [3, 5, 1, 4, 2]),
  (13, [2, 3, 1, 6, 4]),
  (3, [3, 1, 2, 4, 7]),
  (86, [1, 2, 3, 6, 5]),
  (86, [3, 5, 1, 7, 2]),
  (13, [2, 3, 1, 6, 7]),
  (76, [5, 2, 6, 1, 4]),
  (11, [5, 1, 4, 7, 2]),
  (1, [2, 6, 1, 4, 7]),
  (76, [5, 2, 6, 1, 7]),
  (13, [1, 5, 4, 3, 6]),
  (77, [5, 1, 3, 4, 7]),
  (1, [1, 3, 4, 6, 7]),
  (13, [1, 5, 7, 3, 6]),
  (11, [5, 1, 4, 7, 6]),
  (76, [2, 4, 5, 3, 6]),
  (76, [5, 2, 3, 4, 7]),
  (3, [2, 3, 6, 4, 7]),
  (76, [2, 5, 7, 3, 6]),
  (76, [5, 2, 6, 4, 7]),
  (3, [5, 4, 7, 3, 6])
]
theorem tagsOK272_5 : checkFootprintTags host272 5 tags272_5 = true := by decide +kernel
theorem tagLabelsOK272_5 : checkTagLabels models5 tags272_5 = true := by decide +kernel

def tags272_6 : List (RootTag 8) := [
  (3448, [0, 3, 5, 1, 4, 2]),
  (1197, [0, 2, 3, 1, 6, 4]),
  (94, [0, 3, 1, 2, 4, 7]),
  (1182, [1, 2, 0, 3, 6, 5]),
  (3298, [1, 2, 5, 7, 0, 3]),
  (94, [2, 1, 0, 3, 6, 7]),
  (3298, [0, 5, 2, 6, 1, 4]),
  (1182, [0, 5, 1, 4, 7, 2]),
  (77, [0, 2, 6, 1, 4, 7]),
  (1196, [2, 5, 1, 0, 7, 6]),
  (94, [1, 4, 0, 5, 3, 6]),
  (1197, [1, 5, 4, 0, 7, 3]),
  (13, [0, 1, 3, 4, 6, 7]),
  (77, [1, 5, 7, 0, 3, 6]),
  (94, [5, 0, 1, 4, 7, 6]),
  (1110, [2, 4, 0, 5, 3, 6]),
  (1196, [2, 5, 4, 0, 7, 3]),
  (77, [2, 0, 4, 3, 6, 7]),
  (1100, [2, 5, 7, 0, 3, 6]),
  (1196, [2, 5, 4, 0, 7, 6]),
  (13, [4, 5, 7, 0, 3, 6]),
  (1196, [2, 5, 1, 3, 4, 6]),
  (1110, [5, 3, 1, 2, 4, 7]),
  (13, [2, 3, 1, 6, 4, 7]),
  (1196, [2, 5, 1, 3, 7, 6]),
  (1100, [5, 2, 6, 1, 4, 7]),
  (77, [5, 1, 3, 4, 7, 6]),
  (1108, [2, 5, 4, 7, 3, 6])
]
theorem tagsOK272_6 : checkFootprintTags host272 6 tags272_6 = true := by decide +kernel
theorem tagLabelsOK272_6 : checkTagLabels models6 tags272_6 = true := by decide +kernel

theorem valueTagged272_0 : bTagged0 host272 tags272_4 tags272_5 tags272_6 = 489777444864000000000000 := by decide +kernel
theorem valueTagged272_1 : bTagged1 host272 tags272_4 tags272_5 tags272_6 = 0 := by decide +kernel
theorem valueTagged272_2 : bTagged2 host272 tags272_4 tags272_5 tags272_6 = 129932275200000000000000 := by decide +kernel
theorem valueTagged272_3 : bTagged3 host272 tags272_4 tags272_5 tags272_6 = 0 := by decide +kernel
theorem valueTagged272_4 : bTagged4 host272 tags272_4 tags272_5 tags272_6 = 0 := by decide +kernel
theorem valueTagged272_5 : bTagged5 host272 tags272_4 tags272_5 tags272_6 = 0 := by decide +kernel
theorem valueTagged272_6 : bTagged6 host272 tags272_4 tags272_5 tags272_6 = 5097805126146105662592000 := by decide +kernel
theorem valueTagged272_7 : bTagged7 host272 tags272_4 tags272_5 tags272_6 = -18071640634988419010208000 := by decide +kernel
theorem valueTagged272_8 : bTagged8 host272 tags272_4 tags272_5 tags272_6 = 4209581743304910394464000 := by decide +kernel
theorem valueTagged272_9 : bTagged9 host272 tags272_4 tags272_5 tags272_6 = -61366224818178898790400 := by decide +kernel
theorem valueTagged272_10 : bTagged10 host272 tags272_4 tags272_5 tags272_6 = 5243453148117225570336000 := by decide +kernel
theorem valueTagged272_11 : bTagged11 host272 tags272_4 tags272_5 tags272_6 = 5274401078829803020876800 := by decide +kernel
theorem valueTagged272_12 : bTagged12 host272 tags272_4 tags272_5 tags272_6 = -6278405549550035499302400 := by decide +kernel
theorem valueTagged272_13 : bTagged13 host272 tags272_4 tags272_5 tags272_6 = 0 := by decide +kernel
theorem valueTagged272_14 : bTagged14 host272 tags272_4 tags272_5 tags272_6 = -1186524164097586989158400 := by decide +kernel
theorem valueTagged272_15 : bTagged15 host272 tags272_4 tags272_5 tags272_6 = -4727213218304916616684800 := by decide +kernel
theorem valueTagged272_16 : bTagged16 host272 tags272_4 tags272_5 tags272_6 = -4091167735772777167507200 := by decide +kernel
theorem valueTagged272_17 : bTagged17 host272 tags272_4 tags272_5 tags272_6 = -265495731907881961393920 := by decide +kernel
theorem valueTagged272_18 : bTagged18 host272 tags272_4 tags272_5 tags272_6 = -203648953730038697174400 := by decide +kernel
theorem valueTagged272_19 : bTagged19 host272 tags272_4 tags272_5 tags272_6 = -1815072531498170682326400 := by decide +kernel
end Erdos23Certificate103R1H8Core
