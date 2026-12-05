import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags194_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (30, [0, 5, 1, 2]),
  (11, [0, 1, 2, 6]),
  (11, [0, 1, 2, 7]),
  (13, [1, 3, 4, 0]),
  (11, [1, 0, 3, 5]),
  (13, [0, 1, 3, 6]),
  (13, [0, 1, 3, 7]),
  (3, [1, 0, 5, 4]),
  (3, [0, 1, 6, 4]),
  (3, [0, 1, 7, 4]),
  (30, [0, 5, 1, 6]),
  (30, [0, 5, 1, 7]),
  (11, [0, 1, 6, 7]),
  (13, [2, 4, 3, 0]),
  (3, [2, 0, 5, 3]),
  (3, [0, 2, 6, 3]),
  (3, [0, 2, 7, 3]),
  (11, [2, 0, 4, 5]),
  (13, [0, 2, 4, 6]),
  (13, [0, 2, 4, 7]),
  (30, [0, 5, 2, 6]),
  (30, [0, 5, 2, 7]),
  (11, [0, 2, 6, 7]),
  (1, [3, 4, 0, 5]),
  (12, [0, 3, 4, 6]),
  (12, [0, 3, 4, 7]),
  (3, [6, 0, 5, 3]),
  (3, [7, 0, 5, 3]),
  (3, [0, 6, 7, 3]),
  (3, [6, 0, 5, 4]),
  (3, [7, 0, 5, 4]),
  (3, [0, 6, 7, 4]),
  (30, [0, 5, 6, 7]),
  (13, [3, 4, 2, 1]),
  (13, [1, 5, 2, 3]),
  (1, [1, 3, 2, 6]),
  (1, [1, 3, 2, 7]),
  (13, [2, 5, 1, 4]),
  (1, [2, 4, 1, 6]),
  (1, [2, 4, 1, 7]),
  (11, [5, 1, 2, 6]),
  (11, [5, 1, 2, 7]),
  (0, [1, 2, 6, 7]),
  (13, [1, 3, 4, 5]),
  (3, [3, 1, 4, 6]),
  (3, [3, 1, 4, 7]),
  (13, [1, 5, 6, 3]),
  (13, [1, 5, 7, 3]),
  (1, [1, 3, 6, 7]),
  (3, [5, 1, 6, 4]),
  (3, [5, 1, 7, 4]),
  (0, [1, 4, 6, 7]),
  (11, [5, 1, 6, 7]),
  (13, [2, 4, 3, 5]),
  (3, [4, 2, 3, 6]),
  (3, [4, 2, 3, 7]),
  (3, [5, 2, 6, 3]),
  (3, [5, 2, 7, 3]),
  (0, [2, 3, 6, 7]),
  (13, [2, 5, 6, 4]),
  (13, [2, 5, 7, 4]),
  (1, [2, 4, 6, 7]),
  (11, [5, 2, 6, 7]),
  (12, [3, 5, 6, 4]),
  (12, [3, 5, 7, 4]),
  (1, [3, 4, 6, 7]),
  (3, [5, 6, 7, 3]),
  (3, [5, 6, 7, 4])
]
theorem tagsOK194_4 : checkFootprintTags host194 4 tags194_4 = true := by decide +kernel
theorem tagLabelsOK194_4 : checkTagLabels models4 tags194_4 = true := by decide +kernel

def tags194_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (94, [1, 2, 0, 5, 3]),
  (77, [0, 1, 3, 2, 6]),
  (77, [0, 1, 3, 2, 7]),
  (94, [2, 1, 0, 5, 4]),
  (77, [0, 2, 4, 1, 6]),
  (77, [0, 2, 4, 1, 7]),
  (222, [0, 5, 1, 2, 6]),
  (222, [0, 5, 1, 2, 7]),
  (75, [0, 1, 2, 6, 7]),
  (77, [1, 3, 4, 0, 5]),
  (86, [0, 3, 1, 4, 6]),
  (86, [0, 3, 1, 4, 7]),
  (94, [1, 6, 0, 5, 3]),
  (94, [1, 7, 0, 5, 3]),
  (77, [0, 1, 3, 6, 7]),
  (30, [0, 5, 1, 6, 4]),
  (30, [0, 5, 1, 7, 4]),
  (11, [0, 1, 6, 7, 4]),
  (222, [0, 5, 1, 6, 7]),
  (77, [2, 4, 3, 0, 5]),
  (86, [0, 4, 2, 3, 6]),
  (86, [0, 4, 2, 3, 7]),
  (30, [0, 5, 2, 6, 3]),
  (30, [0, 5, 2, 7, 3]),
  (11, [0, 2, 6, 7, 3]),
  (94, [2, 6, 0, 5, 4]),
  (94, [2, 7, 0, 5, 4]),
  (77, [0, 2, 4, 6, 7]),
  (222, [0, 5, 2, 6, 7]),
  (76, [6, 3, 4, 0, 5]),
  (76, [7, 3, 4, 0, 5]),
  (76, [0, 3, 4, 6, 7]),
  (30, [0, 5, 6, 7, 3]),
  (30, [0, 5, 6, 7, 4]),
  (236, [1, 2, 4, 3, 5]),
  (13, [3, 4, 2, 1, 6]),
  (13, [3, 4, 2, 1, 7]),
  (77, [5, 1, 3, 2, 6]),
  (77, [5, 1, 3, 2, 7]),
  (1, [1, 3, 2, 6, 7]),
  (77, [5, 2, 4, 1, 6]),
  (77, [5, 2, 4, 1, 7]),
  (1, [2, 4, 1, 6, 7]),
  (75, [5, 1, 2, 6, 7]),
  (86, [3, 5, 1, 6, 4]),
  (86, [3, 5, 1, 7, 4]),
  (3, [3, 1, 4, 6, 7]),
  (77, [5, 1, 3, 6, 7]),
  (11, [5, 1, 6, 7, 4]),
  (86, [4, 5, 2, 6, 3]),
  (86, [4, 5, 2, 7, 3]),
  (3, [4, 2, 3, 6, 7]),
  (11, [5, 2, 6, 7, 3]),
  (77, [5, 2, 4, 6, 7]),
  (76, [5, 3, 4, 6, 7])
]
theorem tagsOK194_5 : checkFootprintTags host194 5 tags194_5 = true := by decide +kernel
theorem tagLabelsOK194_5 : checkTagLabels models5 tags194_5 = true := by decide +kernel

def tags194_6 : List (RootTag 8) := [
  (3308, [1, 2, 4, 3, 0, 5]),
  (1260, [0, 3, 4, 2, 1, 6]),
  (1260, [0, 3, 4, 2, 1, 7]),
  (3302, [0, 5, 1, 3, 2, 6]),
  (3302, [0, 5, 1, 3, 2, 7]),
  (1101, [0, 1, 3, 2, 6, 7]),
  (3302, [0, 5, 2, 4, 1, 6]),
  (3302, [0, 5, 2, 4, 1, 7]),
  (1101, [0, 2, 4, 1, 6, 7]),
  (3294, [0, 5, 1, 2, 6, 7]),
  (3298, [1, 6, 3, 4, 0, 5]),
  (3298, [1, 7, 3, 4, 0, 5]),
  (1110, [0, 3, 1, 4, 6, 7]),
  (3302, [0, 5, 1, 3, 6, 7]),
  (222, [0, 5, 1, 6, 7, 4]),
  (3298, [2, 6, 4, 3, 0, 5]),
  (3298, [2, 7, 4, 3, 0, 5]),
  (1110, [0, 4, 2, 3, 6, 7]),
  (222, [0, 5, 2, 6, 7, 3]),
  (3302, [0, 5, 2, 4, 6, 7]),
  (3296, [0, 5, 3, 4, 6, 7]),
  (1260, [5, 3, 4, 2, 1, 6]),
  (1260, [5, 3, 4, 2, 1, 7]),
  (13, [3, 4, 2, 1, 6, 7]),
  (1101, [5, 1, 3, 2, 6, 7]),
  (1101, [5, 2, 4, 1, 6, 7]),
  (1110, [5, 3, 1, 4, 6, 7]),
  (1110, [5, 4, 2, 3, 6, 7])
]
theorem tagsOK194_6 : checkFootprintTags host194 6 tags194_6 = true := by decide +kernel
theorem tagLabelsOK194_6 : checkTagLabels models6 tags194_6 = true := by decide +kernel

theorem valueTagged194_0 : bTagged0 host194 tags194_4 tags194_5 tags194_6 = 2723366487168000000000000 := by decide +kernel
theorem valueTagged194_1 : bTagged1 host194 tags194_4 tags194_5 tags194_6 = 0 := by decide +kernel
theorem valueTagged194_2 : bTagged2 host194 tags194_4 tags194_5 tags194_6 = -272092781376000000000000 := by decide +kernel
theorem valueTagged194_3 : bTagged3 host194 tags194_4 tags194_5 tags194_6 = -1796003824896977752189440 := by decide +kernel
theorem valueTagged194_4 : bTagged4 host194 tags194_4 tags194_5 tags194_6 = 0 := by decide +kernel
theorem valueTagged194_5 : bTagged5 host194 tags194_4 tags194_5 tags194_6 = 0 := by decide +kernel
theorem valueTagged194_6 : bTagged6 host194 tags194_4 tags194_5 tags194_6 = 13433576099261998790304000 := by decide +kernel
theorem valueTagged194_7 : bTagged7 host194 tags194_4 tags194_5 tags194_6 = -4403140715386398397248000 := by decide +kernel
theorem valueTagged194_8 : bTagged8 host194 tags194_4 tags194_5 tags194_6 = 0 := by decide +kernel
theorem valueTagged194_9 : bTagged9 host194 tags194_4 tags194_5 tags194_6 = 0 := by decide +kernel
theorem valueTagged194_10 : bTagged10 host194 tags194_4 tags194_5 tags194_6 = -3230677147793324273625600 := by decide +kernel
theorem valueTagged194_11 : bTagged11 host194 tags194_4 tags194_5 tags194_6 = 3007206044780387366361600 := by decide +kernel
theorem valueTagged194_12 : bTagged12 host194 tags194_4 tags194_5 tags194_6 = -6652777113194477526086400 := by decide +kernel
theorem valueTagged194_13 : bTagged13 host194 tags194_4 tags194_5 tags194_6 = 1542608113410855268473600 := by decide +kernel
theorem valueTagged194_14 : bTagged14 host194 tags194_4 tags194_5 tags194_6 = 0 := by decide +kernel
theorem valueTagged194_15 : bTagged15 host194 tags194_4 tags194_5 tags194_6 = 0 := by decide +kernel
theorem valueTagged194_16 : bTagged16 host194 tags194_4 tags194_5 tags194_6 = -2743461142101707354726400 := by decide +kernel
theorem valueTagged194_17 : bTagged17 host194 tags194_4 tags194_5 tags194_6 = 345822810311780650533120 := by decide +kernel
theorem valueTagged194_18 : bTagged18 host194 tags194_4 tags194_5 tags194_6 = -212333545972739517550080 := by decide +kernel
theorem valueTagged194_19 : bTagged19 host194 tags194_4 tags194_5 tags194_6 = -1800255389311739435118720 := by decide +kernel
end Erdos23Certificate103R1H8Core
