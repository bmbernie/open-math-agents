import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags145_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (30, [0, 5, 1, 2]),
  (11, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (13, [1, 3, 4, 0]),
  (11, [1, 0, 3, 5]),
  (13, [0, 1, 3, 6]),
  (3, [1, 0, 3, 7]),
  (3, [1, 0, 5, 4]),
  (3, [0, 1, 6, 4]),
  (1, [0, 1, 4, 7]),
  (13, [0, 1, 5, 6]),
  (3, [1, 0, 5, 7]),
  (3, [0, 1, 6, 7]),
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
  (1, [1, 3, 2, 7]),
  (13, [2, 5, 1, 4]),
  (1, [2, 4, 1, 6]),
  (1, [2, 4, 1, 7]),
  (3, [5, 1, 2, 6]),
  (3, [5, 1, 2, 7]),
  (0, [1, 2, 6, 7]),
  (13, [1, 3, 4, 5]),
  (3, [3, 1, 4, 6]),
  (3, [3, 1, 4, 7]),
  (3, [1, 3, 5, 6]),
  (3, [1, 3, 5, 7]),
  (1, [1, 3, 6, 7]),
  (1, [1, 5, 4, 6]),
  (1, [1, 5, 4, 7]),
  (0, [1, 4, 6, 7]),
  (1, [1, 5, 6, 7]),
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
theorem tagsOK145_4 : checkFootprintTags host145 4 tags145_4 = true := by decide +kernel
theorem tagLabelsOK145_4 : checkTagLabels models4 tags145_4 = true := by decide +kernel

def tags145_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (94, [1, 2, 0, 5, 3]),
  (77, [0, 1, 3, 2, 6]),
  (13, [0, 1, 3, 2, 7]),
  (94, [2, 1, 0, 5, 4]),
  (77, [0, 2, 4, 1, 6]),
  (13, [0, 2, 4, 1, 7]),
  (94, [0, 5, 1, 2, 6]),
  (30, [0, 5, 1, 2, 7]),
  (11, [0, 1, 2, 6, 7]),
  (77, [1, 3, 4, 0, 5]),
  (86, [0, 3, 1, 4, 6]),
  (13, [1, 3, 4, 0, 7]),
  (77, [1, 0, 6, 3, 5]),
  (11, [1, 0, 3, 5, 7]),
  (13, [0, 1, 3, 6, 7]),
  (13, [0, 1, 5, 6, 4]),
  (3, [1, 0, 5, 4, 7]),
  (3, [0, 1, 6, 4, 7]),
  (13, [0, 1, 5, 6, 7]),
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
  (13, [3, 4, 2, 1, 7]),
  (13, [1, 5, 2, 3, 6]),
  (13, [1, 5, 2, 3, 7]),
  (1, [1, 3, 2, 6, 7]),
  (13, [2, 5, 1, 4, 6]),
  (13, [2, 5, 1, 4, 7]),
  (1, [2, 4, 1, 6, 7]),
  (3, [5, 1, 2, 6, 7]),
  (13, [1, 3, 4, 5, 6]),
  (13, [1, 3, 4, 5, 7]),
  (3, [3, 1, 4, 6, 7]),
  (3, [1, 3, 5, 6, 7]),
  (1, [1, 5, 4, 6, 7]),
  (13, [2, 4, 3, 5, 6]),
  (13, [2, 4, 3, 5, 7]),
  (3, [4, 2, 3, 6, 7]),
  (1, [2, 5, 3, 6, 7]),
  (3, [2, 4, 5, 6, 7]),
  (1, [3, 4, 5, 6, 7])
]
theorem tagsOK145_5 : checkFootprintTags host145 5 tags145_5 = true := by decide +kernel
theorem tagLabelsOK145_5 : checkTagLabels models5 tags145_5 = true := by decide +kernel

def tags145_6 : List (RootTag 8) := [
  (3308, [1, 2, 4, 3, 0, 5]),
  (1260, [0, 3, 4, 2, 1, 6]),
  (236, [0, 3, 4, 2, 1, 7]),
  (1197, [0, 1, 5, 2, 3, 6]),
  (94, [1, 2, 0, 5, 3, 7]),
  (77, [0, 1, 3, 2, 6, 7]),
  (1197, [0, 2, 5, 1, 4, 6]),
  (94, [2, 1, 0, 5, 4, 7]),
  (77, [0, 2, 4, 1, 6, 7]),
  (94, [0, 5, 1, 2, 6, 7]),
  (1187, [1, 0, 3, 4, 6, 5]),
  (77, [1, 3, 4, 0, 5, 7]),
  (86, [0, 3, 1, 4, 6, 7]),
  (77, [1, 0, 6, 3, 5, 7]),
  (13, [0, 1, 5, 6, 4, 7]),
  (1187, [2, 0, 4, 3, 6, 5]),
  (77, [2, 4, 3, 0, 5, 7]),
  (86, [0, 4, 2, 3, 6, 7]),
  (13, [0, 2, 5, 6, 3, 7]),
  (77, [2, 0, 6, 4, 5, 7]),
  (12, [0, 3, 4, 6, 5, 7]),
  (236, [1, 2, 4, 3, 5, 6]),
  (236, [1, 2, 4, 3, 5, 7]),
  (13, [3, 4, 2, 1, 6, 7]),
  (13, [1, 5, 2, 3, 6, 7]),
  (13, [2, 5, 1, 4, 6, 7]),
  (13, [1, 3, 4, 5, 6, 7]),
  (13, [2, 4, 3, 5, 6, 7])
]
theorem tagsOK145_6 : checkFootprintTags host145 6 tags145_6 = true := by decide +kernel
theorem tagLabelsOK145_6 : checkTagLabels models6 tags145_6 = true := by decide +kernel

theorem valueTagged145_0 : bTagged0 host145 tags145_4 tags145_5 tags145_6 = -4444158072268800000000000 := by decide +kernel
theorem valueTagged145_1 : bTagged1 host145 tags145_4 tags145_5 tags145_6 = 0 := by decide +kernel
theorem valueTagged145_2 : bTagged2 host145 tags145_4 tags145_5 tags145_6 = -19514169792000000000000 := by decide +kernel
theorem valueTagged145_3 : bTagged3 host145 tags145_4 tags145_5 tags145_6 = 0 := by decide +kernel
theorem valueTagged145_4 : bTagged4 host145 tags145_4 tags145_5 tags145_6 = 0 := by decide +kernel
theorem valueTagged145_5 : bTagged5 host145 tags145_4 tags145_5 tags145_6 = 0 := by decide +kernel
theorem valueTagged145_6 : bTagged6 host145 tags145_4 tags145_5 tags145_6 = 7773362107962883601932800 := by decide +kernel
theorem valueTagged145_7 : bTagged7 host145 tags145_4 tags145_5 tags145_6 = -2450920174850660928192000 := by decide +kernel
theorem valueTagged145_8 : bTagged8 host145 tags145_4 tags145_5 tags145_6 = 0 := by decide +kernel
theorem valueTagged145_9 : bTagged9 host145 tags145_4 tags145_5 tags145_6 = -5821359406712255720851200 := by decide +kernel
theorem valueTagged145_10 : bTagged10 host145 tags145_4 tags145_5 tags145_6 = 0 := by decide +kernel
theorem valueTagged145_11 : bTagged11 host145 tags145_4 tags145_5 tags145_6 = 2022852025581149680012800 := by decide +kernel
theorem valueTagged145_12 : bTagged12 host145 tags145_4 tags145_5 tags145_6 = 0 := by decide +kernel
theorem valueTagged145_13 : bTagged13 host145 tags145_4 tags145_5 tags145_6 = -1985970222851201817523200 := by decide +kernel
theorem valueTagged145_14 : bTagged14 host145 tags145_4 tags145_5 tags145_6 = 0 := by decide +kernel
theorem valueTagged145_15 : bTagged15 host145 tags145_4 tags145_5 tags145_6 = 4885811916192207064224000 := by decide +kernel
theorem valueTagged145_16 : bTagged16 host145 tags145_4 tags145_5 tags145_6 = 0 := by decide +kernel
theorem valueTagged145_17 : bTagged17 host145 tags145_4 tags145_5 tags145_6 = -637848189651859734598080 := by decide +kernel
theorem valueTagged145_18 : bTagged18 host145 tags145_4 tags145_5 tags145_6 = 255718635392552423469120 := by decide +kernel
theorem valueTagged145_19 : bTagged19 host145 tags145_4 tags145_5 tags145_6 = 363851515573946650424640 := by decide +kernel
end Erdos23Certificate103R1H8Core
