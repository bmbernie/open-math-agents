import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags322_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (30, [0, 4, 1, 2]),
  (13, [0, 1, 5, 2]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (11, [1, 0, 3, 4]),
  (11, [1, 0, 3, 5]),
  (3, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (11, [1, 0, 4, 5]),
  (3, [1, 0, 4, 6]),
  (3, [1, 0, 4, 7]),
  (13, [1, 5, 6, 0]),
  (3, [1, 0, 5, 7]),
  (1, [0, 1, 6, 7]),
  (11, [2, 0, 3, 4]),
  (3, [2, 0, 3, 5]),
  (3, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (3, [2, 0, 4, 5]),
  (3, [2, 0, 4, 6]),
  (3, [2, 0, 4, 7]),
  (12, [0, 5, 6, 2]),
  (1, [0, 2, 5, 7]),
  (1, [0, 2, 6, 7]),
  (0, [0, 3, 4, 5]),
  (0, [0, 3, 4, 6]),
  (0, [0, 3, 4, 7]),
  (1, [5, 6, 0, 3]),
  (0, [0, 3, 5, 7]),
  (0, [0, 3, 6, 7]),
  (1, [5, 6, 0, 4]),
  (0, [0, 4, 5, 7]),
  (0, [0, 4, 6, 7]),
  (1, [5, 6, 0, 7]),
  (30, [1, 2, 3, 4]),
  (13, [1, 3, 2, 5]),
  (3, [3, 1, 2, 6]),
  (3, [3, 1, 2, 7]),
  (13, [1, 4, 2, 5]),
  (3, [4, 1, 2, 6]),
  (3, [4, 1, 2, 7]),
  (3, [5, 1, 6, 2]),
  (1, [1, 5, 2, 7]),
  (0, [1, 2, 6, 7]),
  (11, [1, 3, 4, 5]),
  (3, [1, 3, 4, 6]),
  (3, [1, 3, 4, 7]),
  (13, [1, 5, 6, 3]),
  (3, [1, 3, 5, 7]),
  (1, [1, 3, 6, 7]),
  (13, [1, 5, 6, 4]),
  (3, [1, 4, 5, 7]),
  (1, [1, 4, 6, 7]),
  (3, [5, 1, 6, 7]),
  (3, [2, 3, 4, 5]),
  (3, [2, 3, 4, 6]),
  (3, [2, 3, 4, 7]),
  (12, [2, 5, 6, 3]),
  (1, [2, 3, 5, 7]),
  (1, [2, 3, 6, 7]),
  (12, [2, 5, 6, 4]),
  (1, [2, 4, 5, 7]),
  (1, [2, 4, 6, 7]),
  (1, [5, 6, 2, 7]),
  (1, [5, 6, 3, 4]),
  (0, [3, 4, 5, 7]),
  (0, [3, 4, 6, 7]),
  (1, [5, 6, 3, 7]),
  (1, [5, 6, 4, 7])
]
theorem tagsOK322_4 : checkFootprintTags host322 4 tags322_4 = true := by decide +kernel
theorem tagLabelsOK322_4 : checkTagLabels models4 tags322_4 = true := by decide +kernel

def tags322_5 : List (RootTag 8) := [
  (222, [1, 2, 0, 3, 4]),
  (94, [1, 2, 0, 3, 5]),
  (30, [0, 3, 1, 2, 6]),
  (30, [0, 3, 1, 2, 7]),
  (94, [1, 2, 0, 4, 5]),
  (30, [0, 4, 1, 2, 6]),
  (30, [0, 4, 1, 2, 7]),
  (86, [0, 5, 1, 6, 2]),
  (13, [0, 1, 5, 2, 7]),
  (3, [0, 1, 2, 6, 7]),
  (75, [1, 0, 3, 4, 5]),
  (11, [1, 0, 3, 4, 6]),
  (11, [1, 0, 3, 4, 7]),
  (77, [1, 5, 6, 0, 3]),
  (11, [1, 0, 3, 5, 7]),
  (3, [1, 0, 3, 6, 7]),
  (77, [1, 5, 6, 0, 4]),
  (11, [1, 0, 4, 5, 7]),
  (3, [1, 0, 4, 6, 7]),
  (13, [1, 5, 6, 0, 7]),
  (11, [2, 0, 3, 4, 5]),
  (11, [2, 0, 3, 4, 6]),
  (11, [2, 0, 3, 4, 7]),
  (76, [2, 5, 6, 0, 3]),
  (3, [2, 0, 3, 5, 7]),
  (3, [2, 0, 3, 6, 7]),
  (76, [2, 5, 6, 0, 4]),
  (3, [2, 0, 4, 5, 7]),
  (3, [2, 0, 4, 6, 7]),
  (12, [0, 5, 6, 2, 7]),
  (1, [5, 6, 0, 3, 4]),
  (0, [0, 3, 4, 5, 7]),
  (0, [0, 3, 4, 6, 7]),
  (1, [5, 6, 0, 3, 7]),
  (1, [5, 6, 0, 4, 7]),
  (94, [1, 2, 3, 4, 5]),
  (30, [1, 2, 3, 4, 6]),
  (30, [1, 2, 3, 4, 7]),
  (86, [3, 5, 1, 6, 2]),
  (13, [1, 3, 2, 5, 7]),
  (3, [3, 1, 2, 6, 7]),
  (86, [4, 5, 1, 6, 2]),
  (13, [1, 4, 2, 5, 7]),
  (3, [4, 1, 2, 6, 7]),
  (3, [5, 1, 6, 2, 7]),
  (77, [1, 5, 6, 3, 4]),
  (11, [1, 3, 4, 5, 7]),
  (3, [1, 3, 4, 6, 7]),
  (13, [1, 5, 6, 3, 7]),
  (13, [1, 5, 6, 4, 7]),
  (76, [2, 5, 6, 3, 4]),
  (3, [2, 3, 4, 5, 7]),
  (3, [2, 3, 4, 6, 7]),
  (12, [2, 5, 6, 3, 7]),
  (12, [2, 5, 6, 4, 7]),
  (1, [5, 6, 3, 4, 7])
]
theorem tagsOK322_5 : checkFootprintTags host322 5 tags322_5 = true := by decide +kernel
theorem tagLabelsOK322_5 : checkTagLabels models5 tags322_5 = true := by decide +kernel

def tags322_6 : List (RootTag 8) := [
  (1246, [1, 2, 0, 3, 4, 5]),
  (222, [1, 2, 0, 3, 4, 6]),
  (222, [1, 2, 0, 3, 4, 7]),
  (3298, [1, 2, 5, 6, 0, 3]),
  (94, [1, 2, 0, 3, 5, 7]),
  (30, [0, 3, 1, 2, 6, 7]),
  (3298, [1, 2, 5, 6, 0, 4]),
  (94, [1, 2, 0, 4, 5, 7]),
  (30, [0, 4, 1, 2, 6, 7]),
  (86, [0, 5, 1, 6, 2, 7]),
  (1101, [1, 5, 6, 0, 3, 4]),
  (75, [1, 0, 3, 4, 5, 7]),
  (11, [1, 0, 3, 4, 6, 7]),
  (77, [1, 5, 6, 0, 3, 7]),
  (77, [1, 5, 6, 0, 4, 7]),
  (1100, [2, 5, 6, 0, 3, 4]),
  (11, [2, 0, 3, 4, 5, 7]),
  (11, [2, 0, 3, 4, 6, 7]),
  (76, [2, 5, 6, 0, 3, 7]),
  (76, [2, 5, 6, 0, 4, 7]),
  (1, [5, 6, 0, 3, 4, 7]),
  (3298, [1, 2, 5, 6, 3, 4]),
  (94, [1, 2, 3, 4, 5, 7]),
  (30, [1, 2, 3, 4, 6, 7]),
  (86, [3, 5, 1, 6, 2, 7]),
  (86, [4, 5, 1, 6, 2, 7]),
  (77, [1, 5, 6, 3, 4, 7]),
  (76, [2, 5, 6, 3, 4, 7])
]
theorem tagsOK322_6 : checkFootprintTags host322 6 tags322_6 = true := by decide +kernel
theorem tagLabelsOK322_6 : checkTagLabels models6 tags322_6 = true := by decide +kernel

theorem valueTagged322_0 : bTagged0 host322 tags322_4 tags322_5 tags322_6 = 1373233755686400000000000 := by decide +kernel
theorem valueTagged322_1 : bTagged1 host322 tags322_4 tags322_5 tags322_6 = 281630736384000000000000 := by decide +kernel
theorem valueTagged322_2 : bTagged2 host322 tags322_4 tags322_5 tags322_6 = 1143956577024000000000000 := by decide +kernel
theorem valueTagged322_3 : bTagged3 host322 tags322_4 tags322_5 tags322_6 = 612843748693805964906720 := by decide +kernel
theorem valueTagged322_4 : bTagged4 host322 tags322_4 tags322_5 tags322_6 = 0 := by decide +kernel
theorem valueTagged322_5 : bTagged5 host322 tags322_4 tags322_5 tags322_6 = -635816001415918466822400 := by decide +kernel
theorem valueTagged322_6 : bTagged6 host322 tags322_4 tags322_5 tags322_6 = -27501326128684344993350400 := by decide +kernel
theorem valueTagged322_7 : bTagged7 host322 tags322_4 tags322_5 tags322_6 = 17348100916783426242192000 := by decide +kernel
theorem valueTagged322_8 : bTagged8 host322 tags322_4 tags322_5 tags322_6 = 0 := by decide +kernel
theorem valueTagged322_9 : bTagged9 host322 tags322_4 tags322_5 tags322_6 = 0 := by decide +kernel
theorem valueTagged322_10 : bTagged10 host322 tags322_4 tags322_5 tags322_6 = 8845916082719789452896000 := by decide +kernel
theorem valueTagged322_11 : bTagged11 host322 tags322_4 tags322_5 tags322_6 = 0 := by decide +kernel
theorem valueTagged322_12 : bTagged12 host322 tags322_4 tags322_5 tags322_6 = -7720927005913679094192000 := by decide +kernel
theorem valueTagged322_13 : bTagged13 host322 tags322_4 tags322_5 tags322_6 = 0 := by decide +kernel
theorem valueTagged322_14 : bTagged14 host322 tags322_4 tags322_5 tags322_6 = 1850811795086382262303200 := by decide +kernel
theorem valueTagged322_15 : bTagged15 host322 tags322_4 tags322_5 tags322_6 = -1283194599874679509200000 := by decide +kernel
theorem valueTagged322_16 : bTagged16 host322 tags322_4 tags322_5 tags322_6 = 0 := by decide +kernel
theorem valueTagged322_17 : bTagged17 host322 tags322_4 tags322_5 tags322_6 = -155543454674113572395520 := by decide +kernel
theorem valueTagged322_18 : bTagged18 host322 tags322_4 tags322_5 tags322_6 = 3645553371777685971053280 := by decide +kernel
theorem valueTagged322_19 : bTagged19 host322 tags322_4 tags322_5 tags322_6 = 2136519777043539699412800 := by decide +kernel
end Erdos23Certificate103R1H8Core
