import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags147_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (30, [0, 5, 1, 2]),
  (11, [0, 1, 2, 6]),
  (13, [0, 1, 7, 2]),
  (13, [1, 3, 4, 0]),
  (11, [1, 0, 3, 5]),
  (13, [0, 1, 3, 6]),
  (11, [1, 0, 3, 7]),
  (3, [1, 0, 5, 4]),
  (3, [0, 1, 6, 4]),
  (3, [1, 0, 7, 4]),
  (13, [0, 1, 5, 6]),
  (11, [1, 0, 5, 7]),
  (13, [0, 1, 7, 6]),
  (13, [2, 4, 3, 0]),
  (3, [2, 0, 5, 3]),
  (3, [0, 2, 6, 3]),
  (1, [0, 2, 3, 7]),
  (11, [2, 0, 4, 5]),
  (13, [0, 2, 4, 6]),
  (3, [2, 0, 4, 7]),
  (13, [0, 2, 5, 6]),
  (3, [2, 0, 5, 7]),
  (3, [0, 2, 6, 7]),
  (1, [3, 4, 0, 5]),
  (12, [0, 3, 4, 6]),
  (1, [3, 4, 0, 7]),
  (1, [0, 6, 3, 5]),
  (0, [0, 3, 5, 7]),
  (1, [0, 6, 3, 7]),
  (1, [0, 6, 4, 5]),
  (0, [0, 4, 5, 7]),
  (1, [0, 6, 4, 7]),
  (1, [0, 6, 5, 7]),
  (13, [3, 4, 2, 1]),
  (13, [1, 5, 2, 3]),
  (1, [1, 3, 2, 6]),
  (3, [1, 3, 7, 2]),
  (13, [2, 5, 1, 4]),
  (1, [2, 4, 1, 6]),
  (12, [1, 2, 4, 7]),
  (3, [5, 1, 2, 6]),
  (13, [1, 5, 2, 7]),
  (1, [1, 7, 2, 6]),
  (13, [1, 3, 4, 5]),
  (3, [3, 1, 4, 6]),
  (13, [1, 3, 4, 7]),
  (3, [1, 3, 5, 6]),
  (11, [1, 3, 5, 7]),
  (3, [1, 3, 7, 6]),
  (1, [1, 5, 4, 6]),
  (3, [1, 5, 7, 4]),
  (1, [1, 7, 4, 6]),
  (3, [1, 5, 7, 6]),
  (13, [2, 4, 3, 5]),
  (3, [4, 2, 3, 6]),
  (3, [4, 2, 3, 7]),
  (1, [2, 5, 3, 6]),
  (1, [2, 5, 3, 7]),
  (0, [2, 3, 6, 7]),
  (3, [2, 4, 5, 6]),
  (3, [2, 4, 5, 7]),
  (1, [2, 4, 6, 7]),
  (1, [2, 5, 6, 7]),
  (1, [3, 4, 5, 6]),
  (1, [3, 4, 5, 7]),
  (1, [3, 4, 6, 7]),
  (0, [3, 5, 6, 7]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK147_4 : checkFootprintTags host147 4 tags147_4 = true := by decide +kernel
theorem tagLabelsOK147_4 : checkTagLabels models4 tags147_4 = true := by decide +kernel

def tags147_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (94, [1, 2, 0, 5, 3]),
  (77, [0, 1, 3, 2, 6]),
  (77, [1, 0, 2, 3, 7]),
  (94, [2, 1, 0, 5, 4]),
  (77, [0, 2, 4, 1, 6]),
  (86, [1, 2, 0, 4, 7]),
  (94, [0, 5, 1, 2, 6]),
  (94, [1, 2, 0, 5, 7]),
  (77, [0, 1, 7, 2, 6]),
  (77, [1, 3, 4, 0, 5]),
  (86, [0, 3, 1, 4, 6]),
  (77, [1, 3, 4, 0, 7]),
  (77, [1, 0, 6, 3, 5]),
  (75, [1, 0, 3, 5, 7]),
  (77, [1, 0, 6, 3, 7]),
  (13, [0, 1, 5, 6, 4]),
  (11, [1, 0, 5, 7, 4]),
  (13, [0, 1, 7, 6, 4]),
  (77, [1, 0, 6, 5, 7]),
  (77, [2, 4, 3, 0, 5]),
  (86, [0, 4, 2, 3, 6]),
  (13, [2, 4, 3, 0, 7]),
  (13, [0, 2, 5, 6, 3]),
  (3, [2, 0, 5, 3, 7]),
  (3, [0, 2, 6, 3, 7]),
  (77, [2, 0, 6, 4, 5]),
  (11, [2, 0, 4, 5, 7]),
  (13, [0, 2, 4, 6, 7]),
  (13, [0, 2, 5, 6, 7]),
  (12, [0, 3, 4, 6, 5]),
  (1, [3, 4, 0, 5, 7]),
  (12, [0, 3, 4, 6, 7]),
  (1, [0, 6, 3, 5, 7]),
  (1, [0, 6, 4, 5, 7]),
  (236, [1, 2, 4, 3, 5]),
  (13, [3, 4, 2, 1, 6]),
  (86, [1, 4, 3, 2, 7]),
  (13, [1, 5, 2, 3, 6]),
  (77, [1, 5, 2, 3, 7]),
  (3, [1, 3, 7, 2, 6]),
  (13, [2, 5, 1, 4, 6]),
  (86, [1, 2, 5, 4, 7]),
  (12, [1, 2, 4, 7, 6]),
  (13, [1, 5, 2, 7, 6]),
  (13, [1, 3, 4, 5, 6]),
  (77, [1, 3, 4, 5, 7]),
  (13, [1, 3, 4, 7, 6]),
  (11, [1, 3, 5, 7, 6]),
  (3, [1, 5, 7, 4, 6]),
  (13, [2, 4, 3, 5, 6]),
  (13, [2, 4, 3, 5, 7]),
  (3, [4, 2, 3, 6, 7]),
  (1, [2, 5, 3, 6, 7]),
  (3, [2, 4, 5, 6, 7]),
  (1, [3, 4, 5, 6, 7])
]
theorem tagsOK147_5 : checkFootprintTags host147 5 tags147_5 = true := by decide +kernel
theorem tagLabelsOK147_5 : checkTagLabels models5 tags147_5 = true := by decide +kernel

def tags147_6 : List (RootTag 8) := [
  (3308, [1, 2, 4, 3, 0, 5]),
  (1260, [0, 3, 4, 2, 1, 6]),
  (1260, [1, 2, 4, 3, 0, 7]),
  (1197, [0, 1, 5, 2, 3, 6]),
  (1118, [1, 2, 0, 5, 3, 7]),
  (1109, [0, 1, 3, 7, 2, 6]),
  (1197, [0, 2, 5, 1, 4, 6]),
  (1182, [1, 2, 0, 5, 4, 7]),
  (1187, [0, 1, 2, 4, 7, 6]),
  (1197, [0, 1, 5, 2, 7, 6]),
  (1187, [1, 0, 3, 4, 6, 5]),
  (1101, [1, 3, 4, 0, 5, 7]),
  (1187, [1, 0, 3, 4, 6, 7]),
  (1101, [1, 0, 6, 3, 5, 7]),
  (77, [1, 0, 6, 5, 7, 4]),
  (1187, [2, 0, 4, 3, 6, 5]),
  (77, [2, 4, 3, 0, 5, 7]),
  (86, [0, 4, 2, 3, 6, 7]),
  (13, [0, 2, 5, 6, 3, 7]),
  (77, [2, 0, 6, 4, 5, 7]),
  (12, [0, 3, 4, 6, 5, 7]),
  (236, [1, 2, 4, 3, 5, 6]),
  (1260, [1, 2, 4, 3, 5, 7]),
  (86, [1, 4, 3, 2, 7, 6]),
  (77, [1, 5, 2, 3, 7, 6]),
  (86, [1, 2, 5, 4, 7, 6]),
  (77, [1, 3, 4, 5, 7, 6]),
  (13, [2, 4, 3, 5, 6, 7])
]
theorem tagsOK147_6 : checkFootprintTags host147 6 tags147_6 = true := by decide +kernel
theorem tagLabelsOK147_6 : checkTagLabels models6 tags147_6 = true := by decide +kernel

theorem valueTagged147_0 : bTagged0 host147 tags147_4 tags147_5 tags147_6 = 537855117580800000000000 := by decide +kernel
theorem valueTagged147_1 : bTagged1 host147 tags147_4 tags147_5 tags147_6 = 0 := by decide +kernel
theorem valueTagged147_2 : bTagged2 host147 tags147_4 tags147_5 tags147_6 = 95924827584000000000000 := by decide +kernel
theorem valueTagged147_3 : bTagged3 host147 tags147_4 tags147_5 tags147_6 = 0 := by decide +kernel
theorem valueTagged147_4 : bTagged4 host147 tags147_4 tags147_5 tags147_6 = 0 := by decide +kernel
theorem valueTagged147_5 : bTagged5 host147 tags147_4 tags147_5 tags147_6 = 0 := by decide +kernel
theorem valueTagged147_6 : bTagged6 host147 tags147_4 tags147_5 tags147_6 = 3463735111273195969593600 := by decide +kernel
theorem valueTagged147_7 : bTagged7 host147 tags147_4 tags147_5 tags147_6 = 2691017309928013051104000 := by decide +kernel
theorem valueTagged147_8 : bTagged8 host147 tags147_4 tags147_5 tags147_6 = -201816453516213538152000 := by decide +kernel
theorem valueTagged147_9 : bTagged9 host147 tags147_4 tags147_5 tags147_6 = -7581941586048975867216000 := by decide +kernel
theorem valueTagged147_10 : bTagged10 host147 tags147_4 tags147_5 tags147_6 = 0 := by decide +kernel
theorem valueTagged147_11 : bTagged11 host147 tags147_4 tags147_5 tags147_6 = 7995017353719579986476800 := by decide +kernel
theorem valueTagged147_12 : bTagged12 host147 tags147_4 tags147_5 tags147_6 = 0 := by decide +kernel
theorem valueTagged147_13 : bTagged13 host147 tags147_4 tags147_5 tags147_6 = -2414313433297658818396800 := by decide +kernel
theorem valueTagged147_14 : bTagged14 host147 tags147_4 tags147_5 tags147_6 = 0 := by decide +kernel
theorem valueTagged147_15 : bTagged15 host147 tags147_4 tags147_5 tags147_6 = -1348712507466852034723200 := by decide +kernel
theorem valueTagged147_16 : bTagged16 host147 tags147_4 tags147_5 tags147_6 = 0 := by decide +kernel
theorem valueTagged147_17 : bTagged17 host147 tags147_4 tags147_5 tags147_6 = -1196863736375760264741120 := by decide +kernel
theorem valueTagged147_18 : bTagged18 host147 tags147_4 tags147_5 tags147_6 = 190619733452413031661600 := by decide +kernel
theorem valueTagged147_19 : bTagged19 host147 tags147_4 tags147_5 tags147_6 = -2288755741869245211922560 := by decide +kernel
end Erdos23Certificate103R1H8Core
