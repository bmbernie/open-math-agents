import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags276_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (13, [0, 1, 5, 2]),
  (30, [0, 6, 1, 2]),
  (13, [0, 1, 7, 2]),
  (13, [0, 1, 3, 4]),
  (11, [1, 0, 3, 5]),
  (11, [1, 0, 3, 6]),
  (11, [1, 0, 3, 7]),
  (30, [0, 5, 1, 4]),
  (13, [0, 1, 6, 4]),
  (13, [0, 1, 7, 4]),
  (11, [1, 0, 5, 6]),
  (11, [1, 0, 5, 7]),
  (11, [1, 0, 6, 7]),
  (13, [0, 2, 3, 4]),
  (3, [2, 0, 3, 5]),
  (11, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (13, [0, 4, 5, 2]),
  (13, [0, 2, 6, 4]),
  (3, [0, 2, 4, 7]),
  (3, [2, 0, 6, 5]),
  (1, [0, 2, 5, 7]),
  (3, [2, 0, 6, 7]),
  (3, [4, 0, 5, 3]),
  (1, [0, 4, 3, 6]),
  (1, [0, 4, 3, 7]),
  (0, [0, 3, 5, 6]),
  (0, [0, 3, 5, 7]),
  (0, [0, 3, 6, 7]),
  (3, [4, 0, 5, 6]),
  (3, [4, 0, 5, 7]),
  (1, [0, 4, 6, 7]),
  (0, [0, 5, 6, 7]),
  (3, [3, 1, 2, 4]),
  (13, [1, 3, 2, 5]),
  (30, [1, 2, 3, 6]),
  (13, [1, 3, 2, 7]),
  (3, [5, 1, 4, 2]),
  (3, [6, 1, 2, 4]),
  (1, [1, 7, 2, 4]),
  (13, [1, 6, 2, 5]),
  (3, [1, 5, 7, 2]),
  (13, [1, 6, 2, 7]),
  (13, [1, 5, 4, 3]),
  (3, [1, 3, 6, 4]),
  (3, [1, 3, 7, 4]),
  (11, [1, 3, 5, 6]),
  (11, [1, 3, 5, 7]),
  (11, [1, 3, 6, 7]),
  (13, [1, 5, 4, 6]),
  (13, [1, 5, 4, 7]),
  (3, [1, 6, 7, 4]),
  (11, [1, 5, 6, 7]),
  (12, [2, 4, 5, 3]),
  (3, [2, 3, 6, 4]),
  (1, [2, 3, 4, 7]),
  (3, [2, 3, 6, 5]),
  (1, [2, 3, 5, 7]),
  (3, [2, 3, 6, 7]),
  (12, [2, 4, 5, 6]),
  (1, [4, 5, 2, 7]),
  (1, [2, 6, 4, 7]),
  (1, [2, 6, 5, 7]),
  (1, [4, 5, 3, 6]),
  (1, [4, 5, 3, 7]),
  (0, [3, 4, 6, 7]),
  (0, [3, 5, 6, 7]),
  (1, [4, 5, 6, 7])
]
theorem tagsOK276_4 : checkFootprintTags host276 4 tags276_4 = true := by decide +kernel
theorem tagLabelsOK276_4 : checkTagLabels models4 tags276_4 = true := by decide +kernel

def tags276_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [1, 2, 0, 3, 5]),
  (222, [1, 2, 0, 3, 6]),
  (94, [1, 2, 0, 3, 7]),
  (94, [0, 5, 1, 4, 2]),
  (94, [0, 6, 1, 2, 4]),
  (77, [0, 1, 7, 2, 4]),
  (94, [1, 2, 0, 6, 5]),
  (77, [1, 0, 2, 5, 7]),
  (94, [1, 2, 0, 6, 7]),
  (94, [1, 4, 0, 5, 3]),
  (77, [1, 0, 4, 3, 6]),
  (77, [1, 0, 4, 3, 7]),
  (75, [1, 0, 3, 5, 6]),
  (75, [1, 0, 3, 5, 7]),
  (75, [1, 0, 3, 6, 7]),
  (94, [1, 4, 0, 5, 6]),
  (94, [1, 4, 0, 5, 7]),
  (77, [1, 0, 4, 6, 7]),
  (75, [1, 0, 5, 6, 7]),
  (86, [2, 4, 0, 5, 3]),
  (77, [2, 0, 4, 3, 6]),
  (13, [0, 2, 3, 4, 7]),
  (11, [2, 0, 3, 6, 5]),
  (3, [2, 0, 3, 5, 7]),
  (11, [2, 0, 3, 6, 7]),
  (86, [2, 4, 0, 5, 6]),
  (13, [0, 4, 5, 2, 7]),
  (13, [0, 2, 6, 4, 7]),
  (3, [2, 0, 6, 5, 7]),
  (3, [4, 0, 5, 3, 6]),
  (3, [4, 0, 5, 3, 7]),
  (1, [0, 4, 3, 6, 7]),
  (0, [0, 3, 5, 6, 7]),
  (3, [4, 0, 5, 6, 7]),
  (86, [3, 5, 1, 4, 2]),
  (30, [1, 2, 3, 6, 4]),
  (13, [1, 3, 2, 7, 4]),
  (94, [1, 2, 3, 6, 5]),
  (77, [1, 3, 2, 5, 7]),
  (94, [1, 2, 3, 6, 7]),
  (86, [5, 6, 1, 2, 4]),
  (13, [1, 5, 4, 7, 2]),
  (13, [1, 6, 2, 7, 4]),
  (77, [1, 6, 2, 5, 7]),
  (77, [1, 5, 4, 3, 6]),
  (77, [1, 5, 4, 3, 7]),
  (11, [1, 3, 6, 7, 4]),
  (75, [1, 3, 5, 6, 7]),
  (77, [1, 5, 4, 6, 7]),
  (76, [2, 4, 5, 3, 6]),
  (12, [2, 4, 5, 3, 7]),
  (3, [2, 3, 6, 4, 7]),
  (3, [2, 3, 6, 5, 7]),
  (12, [2, 4, 5, 6, 7]),
  (1, [4, 5, 3, 6, 7])
]
theorem tagsOK276_5 : checkFootprintTags host276 5 tags276_5 = true := by decide +kernel
theorem tagLabelsOK276_5 : checkTagLabels models5 tags276_5 = true := by decide +kernel

def tags276_6 : List (RootTag 8) := [
  (3448, [0, 3, 5, 1, 4, 2]),
  (3302, [1, 2, 0, 4, 3, 6]),
  (1197, [0, 1, 3, 2, 7, 4]),
  (1246, [1, 2, 0, 3, 6, 5]),
  (1118, [1, 2, 0, 3, 5, 7]),
  (1246, [1, 2, 0, 3, 6, 7]),
  (3448, [0, 5, 6, 1, 2, 4]),
  (1197, [0, 1, 5, 4, 7, 2]),
  (1197, [0, 1, 6, 2, 7, 4]),
  (1118, [1, 2, 0, 6, 5, 7]),
  (1118, [1, 4, 0, 5, 3, 6]),
  (1118, [1, 4, 0, 5, 3, 7]),
  (1101, [1, 0, 4, 3, 6, 7]),
  (1099, [1, 0, 3, 5, 6, 7]),
  (1118, [1, 4, 0, 5, 6, 7]),
  (1110, [2, 4, 0, 5, 3, 6]),
  (86, [2, 4, 0, 5, 3, 7]),
  (77, [2, 0, 4, 3, 6, 7]),
  (11, [2, 0, 3, 6, 5, 7]),
  (86, [2, 4, 0, 5, 6, 7]),
  (3, [4, 0, 5, 3, 6, 7]),
  (3298, [1, 2, 5, 4, 3, 6]),
  (1187, [1, 3, 5, 4, 2, 7]),
  (94, [1, 2, 3, 6, 7, 4]),
  (1118, [1, 2, 3, 6, 5, 7]),
  (1187, [1, 5, 6, 2, 4, 7]),
  (1101, [1, 5, 4, 3, 6, 7]),
  (76, [2, 4, 5, 3, 6, 7])
]
theorem tagsOK276_6 : checkFootprintTags host276 6 tags276_6 = true := by decide +kernel
theorem tagLabelsOK276_6 : checkTagLabels models6 tags276_6 = true := by decide +kernel

theorem valueTagged276_0 : bTagged0 host276 tags276_4 tags276_5 tags276_6 = 6846781158489600000000000 := by decide +kernel
theorem valueTagged276_1 : bTagged1 host276 tags276_4 tags276_5 tags276_6 = 239826173952000000000000 := by decide +kernel
theorem valueTagged276_2 : bTagged2 host276 tags276_4 tags276_5 tags276_6 = 107282603808000000000000 := by decide +kernel
theorem valueTagged276_3 : bTagged3 host276 tags276_4 tags276_5 tags276_6 = 284401916954712888163680 := by decide +kernel
theorem valueTagged276_4 : bTagged4 host276 tags276_4 tags276_5 tags276_6 = 0 := by decide +kernel
theorem valueTagged276_5 : bTagged5 host276 tags276_4 tags276_5 tags276_6 = -1857197646310481192294400 := by decide +kernel
theorem valueTagged276_6 : bTagged6 host276 tags276_4 tags276_5 tags276_6 = -1782886864084537685644800 := by decide +kernel
theorem valueTagged276_7 : bTagged7 host276 tags276_4 tags276_5 tags276_6 = -6954817531027217402966400 := by decide +kernel
theorem valueTagged276_8 : bTagged8 host276 tags276_4 tags276_5 tags276_6 = -655612961182209316771200 := by decide +kernel
theorem valueTagged276_9 : bTagged9 host276 tags276_4 tags276_5 tags276_6 = 3823783189913979606182400 := by decide +kernel
theorem valueTagged276_10 : bTagged10 host276 tags276_4 tags276_5 tags276_6 = -496929091680000000000000 := by decide +kernel
theorem valueTagged276_11 : bTagged11 host276 tags276_4 tags276_5 tags276_6 = 2675643358887566162784000 := by decide +kernel
theorem valueTagged276_12 : bTagged12 host276 tags276_4 tags276_5 tags276_6 = 3025926090106635880051200 := by decide +kernel
theorem valueTagged276_13 : bTagged13 host276 tags276_4 tags276_5 tags276_6 = 0 := by decide +kernel
theorem valueTagged276_14 : bTagged14 host276 tags276_4 tags276_5 tags276_6 = -978895308015066541708800 := by decide +kernel
theorem valueTagged276_15 : bTagged15 host276 tags276_4 tags276_5 tags276_6 = 0 := by decide +kernel
theorem valueTagged276_16 : bTagged16 host276 tags276_4 tags276_5 tags276_6 = -2773330402940816318323200 := by decide +kernel
theorem valueTagged276_17 : bTagged17 host276 tags276_4 tags276_5 tags276_6 = 1190861660974895557918080 := by decide +kernel
theorem valueTagged276_18 : bTagged18 host276 tags276_4 tags276_5 tags276_6 = -1870516447298726730141120 := by decide +kernel
theorem valueTagged276_19 : bTagged19 host276 tags276_4 tags276_5 tags276_6 = -882592257932460606513600 := by decide +kernel
end Erdos23Certificate103R1H8Core
