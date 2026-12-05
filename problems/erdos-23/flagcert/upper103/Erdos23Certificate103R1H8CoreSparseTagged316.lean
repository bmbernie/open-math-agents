import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags316_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (30, [0, 4, 1, 2]),
  (13, [0, 1, 5, 2]),
  (13, [0, 1, 6, 2]),
  (3, [0, 1, 2, 7]),
  (11, [1, 0, 3, 4]),
  (11, [1, 0, 3, 5]),
  (11, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (11, [1, 0, 4, 5]),
  (11, [1, 0, 4, 6]),
  (3, [1, 0, 4, 7]),
  (11, [1, 0, 5, 6]),
  (3, [1, 0, 5, 7]),
  (3, [1, 0, 6, 7]),
  (11, [2, 0, 3, 4]),
  (3, [2, 0, 3, 5]),
  (3, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (3, [2, 0, 4, 5]),
  (3, [2, 0, 4, 6]),
  (3, [2, 0, 4, 7]),
  (1, [0, 2, 5, 6]),
  (1, [0, 2, 5, 7]),
  (1, [0, 2, 6, 7]),
  (0, [0, 3, 4, 5]),
  (0, [0, 3, 4, 6]),
  (0, [0, 3, 4, 7]),
  (0, [0, 3, 5, 6]),
  (0, [0, 3, 5, 7]),
  (0, [0, 3, 6, 7]),
  (0, [0, 4, 5, 6]),
  (0, [0, 4, 5, 7]),
  (0, [0, 4, 6, 7]),
  (0, [0, 5, 6, 7]),
  (30, [1, 2, 3, 4]),
  (13, [1, 3, 2, 5]),
  (13, [1, 3, 2, 6]),
  (3, [3, 1, 2, 7]),
  (13, [1, 4, 2, 5]),
  (13, [1, 4, 2, 6]),
  (3, [4, 1, 2, 7]),
  (3, [1, 5, 6, 2]),
  (1, [1, 5, 2, 7]),
  (1, [1, 6, 2, 7]),
  (11, [1, 3, 4, 5]),
  (11, [1, 3, 4, 6]),
  (3, [1, 3, 4, 7]),
  (11, [1, 3, 5, 6]),
  (3, [1, 3, 5, 7]),
  (3, [1, 3, 6, 7]),
  (11, [1, 4, 5, 6]),
  (3, [1, 4, 5, 7]),
  (3, [1, 4, 6, 7]),
  (3, [1, 5, 6, 7]),
  (3, [2, 3, 4, 5]),
  (3, [2, 3, 4, 6]),
  (3, [2, 3, 4, 7]),
  (1, [2, 3, 5, 6]),
  (1, [2, 3, 5, 7]),
  (1, [2, 3, 6, 7]),
  (1, [2, 4, 5, 6]),
  (1, [2, 4, 5, 7]),
  (1, [2, 4, 6, 7]),
  (0, [2, 5, 6, 7]),
  (0, [3, 4, 5, 6]),
  (0, [3, 4, 5, 7]),
  (0, [3, 4, 6, 7]),
  (0, [3, 5, 6, 7]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK316_4 : checkFootprintTags host316 4 tags316_4 = true := by decide +kernel
theorem tagLabelsOK316_4 : checkTagLabels models4 tags316_4 = true := by decide +kernel

def tags316_5 : List (RootTag 8) := [
  (222, [1, 2, 0, 3, 4]),
  (94, [1, 2, 0, 3, 5]),
  (94, [1, 2, 0, 3, 6]),
  (30, [0, 3, 1, 2, 7]),
  (94, [1, 2, 0, 4, 5]),
  (94, [1, 2, 0, 4, 6]),
  (30, [0, 4, 1, 2, 7]),
  (77, [1, 0, 2, 5, 6]),
  (13, [0, 1, 5, 2, 7]),
  (13, [0, 1, 6, 2, 7]),
  (75, [1, 0, 3, 4, 5]),
  (75, [1, 0, 3, 4, 6]),
  (11, [1, 0, 3, 4, 7]),
  (75, [1, 0, 3, 5, 6]),
  (11, [1, 0, 3, 5, 7]),
  (11, [1, 0, 3, 6, 7]),
  (75, [1, 0, 4, 5, 6]),
  (11, [1, 0, 4, 5, 7]),
  (11, [1, 0, 4, 6, 7]),
  (11, [1, 0, 5, 6, 7]),
  (11, [2, 0, 3, 4, 5]),
  (11, [2, 0, 3, 4, 6]),
  (11, [2, 0, 3, 4, 7]),
  (3, [2, 0, 3, 5, 6]),
  (3, [2, 0, 3, 5, 7]),
  (3, [2, 0, 3, 6, 7]),
  (3, [2, 0, 4, 5, 6]),
  (3, [2, 0, 4, 5, 7]),
  (3, [2, 0, 4, 6, 7]),
  (1, [0, 2, 5, 6, 7]),
  (0, [0, 3, 4, 5, 6]),
  (0, [0, 3, 4, 5, 7]),
  (0, [0, 3, 4, 6, 7]),
  (0, [0, 3, 5, 6, 7]),
  (0, [0, 4, 5, 6, 7]),
  (94, [1, 2, 3, 4, 5]),
  (94, [1, 2, 3, 4, 6]),
  (30, [1, 2, 3, 4, 7]),
  (77, [1, 3, 2, 5, 6]),
  (13, [1, 3, 2, 5, 7]),
  (13, [1, 3, 2, 6, 7]),
  (77, [1, 4, 2, 5, 6]),
  (13, [1, 4, 2, 5, 7]),
  (13, [1, 4, 2, 6, 7]),
  (3, [1, 5, 6, 2, 7]),
  (75, [1, 3, 4, 5, 6]),
  (11, [1, 3, 4, 5, 7]),
  (11, [1, 3, 4, 6, 7]),
  (11, [1, 3, 5, 6, 7]),
  (11, [1, 4, 5, 6, 7]),
  (3, [2, 3, 4, 5, 6]),
  (3, [2, 3, 4, 5, 7]),
  (3, [2, 3, 4, 6, 7]),
  (1, [2, 3, 5, 6, 7]),
  (1, [2, 4, 5, 6, 7]),
  (0, [3, 4, 5, 6, 7])
]
theorem tagsOK316_5 : checkFootprintTags host316 5 tags316_5 = true := by decide +kernel
theorem tagLabelsOK316_5 : checkTagLabels models5 tags316_5 = true := by decide +kernel

def tags316_6 : List (RootTag 8) := [
  (1246, [1, 2, 0, 3, 4, 5]),
  (1246, [1, 2, 0, 3, 4, 6]),
  (222, [1, 2, 0, 3, 4, 7]),
  (1118, [1, 2, 0, 3, 5, 6]),
  (94, [1, 2, 0, 3, 5, 7]),
  (94, [1, 2, 0, 3, 6, 7]),
  (1118, [1, 2, 0, 4, 5, 6]),
  (94, [1, 2, 0, 4, 5, 7]),
  (94, [1, 2, 0, 4, 6, 7]),
  (77, [1, 0, 2, 5, 6, 7]),
  (1099, [1, 0, 3, 4, 5, 6]),
  (75, [1, 0, 3, 4, 5, 7]),
  (75, [1, 0, 3, 4, 6, 7]),
  (75, [1, 0, 3, 5, 6, 7]),
  (75, [1, 0, 4, 5, 6, 7]),
  (11, [2, 0, 3, 4, 5, 6]),
  (11, [2, 0, 3, 4, 5, 7]),
  (11, [2, 0, 3, 4, 6, 7]),
  (3, [2, 0, 3, 5, 6, 7]),
  (3, [2, 0, 4, 5, 6, 7]),
  (0, [0, 3, 4, 5, 6, 7]),
  (1118, [1, 2, 3, 4, 5, 6]),
  (94, [1, 2, 3, 4, 5, 7]),
  (94, [1, 2, 3, 4, 6, 7]),
  (77, [1, 3, 2, 5, 6, 7]),
  (77, [1, 4, 2, 5, 6, 7]),
  (75, [1, 3, 4, 5, 6, 7]),
  (3, [2, 3, 4, 5, 6, 7])
]
theorem tagsOK316_6 : checkFootprintTags host316 6 tags316_6 = true := by decide +kernel
theorem tagLabelsOK316_6 : checkTagLabels models6 tags316_6 = true := by decide +kernel

theorem valueTagged316_0 : bTagged0 host316 tags316_4 tags316_5 tags316_6 = 855461803968000000000000 := by decide +kernel
theorem valueTagged316_2 : bTagged2 host316 tags316_4 tags316_5 tags316_6 = 1707183151200000000000000 := by decide +kernel
theorem valueTagged316_3 : bTagged3 host316 tags316_4 tags316_5 tags316_6 = 1722939820342496660577120 := by decide +kernel
theorem valueTagged316_5 : bTagged5 host316 tags316_4 tags316_5 tags316_6 = -3926900496410044460784000 := by decide +kernel
theorem valueTagged316_6 : bTagged6 host316 tags316_4 tags316_5 tags316_6 = 4234589592315882565075200 := by decide +kernel
theorem valueTagged316_7 : bTagged7 host316 tags316_4 tags316_5 tags316_6 = -3592739222207724878323200 := by decide +kernel
theorem valueTagged316_8 : bTagged8 host316 tags316_4 tags316_5 tags316_6 = 1461325781391334211347200 := by decide +kernel
theorem valueTagged316_9 : bTagged9 host316 tags316_4 tags316_5 tags316_6 = 0 := by decide +kernel
theorem valueTagged316_10 : bTagged10 host316 tags316_4 tags316_5 tags316_6 = 422882616383048914387200 := by decide +kernel
theorem valueTagged316_11 : bTagged11 host316 tags316_4 tags316_5 tags316_6 = 0 := by decide +kernel
theorem valueTagged316_12 : bTagged12 host316 tags316_4 tags316_5 tags316_6 = 0 := by decide +kernel
theorem valueTagged316_13 : bTagged13 host316 tags316_4 tags316_5 tags316_6 = 0 := by decide +kernel
theorem valueTagged316_14 : bTagged14 host316 tags316_4 tags316_5 tags316_6 = 0 := by decide +kernel
theorem valueTagged316_15 : bTagged15 host316 tags316_4 tags316_5 tags316_6 = 0 := by decide +kernel
theorem valueTagged316_16 : bTagged16 host316 tags316_4 tags316_5 tags316_6 = -873498214195200000000000 := by decide +kernel
theorem valueTagged316_17 : bTagged17 host316 tags316_4 tags316_5 tags316_6 = 1007025069198487567518720 := by decide +kernel
theorem valueTagged316_18 : bTagged18 host316 tags316_4 tags316_5 tags316_6 = -716998431809405143252800 := by decide +kernel
theorem valueTagged316_19 : bTagged19 host316 tags316_4 tags316_5 tags316_6 = 89950347656057742161280 := by decide +kernel
end Erdos23Certificate103R1H8Core
