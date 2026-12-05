import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags161_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (30, [0, 5, 1, 2]),
  (30, [0, 6, 1, 2]),
  (13, [0, 1, 7, 2]),
  (13, [1, 3, 4, 0]),
  (11, [1, 0, 3, 5]),
  (11, [1, 0, 3, 6]),
  (11, [1, 0, 3, 7]),
  (3, [1, 0, 5, 4]),
  (3, [1, 0, 6, 4]),
  (3, [1, 0, 7, 4]),
  (11, [1, 0, 5, 6]),
  (11, [1, 0, 5, 7]),
  (11, [1, 0, 6, 7]),
  (13, [2, 4, 3, 0]),
  (3, [2, 0, 5, 3]),
  (3, [2, 0, 6, 3]),
  (1, [0, 2, 3, 7]),
  (11, [2, 0, 4, 5]),
  (11, [2, 0, 4, 6]),
  (3, [2, 0, 4, 7]),
  (11, [2, 0, 5, 6]),
  (3, [2, 0, 5, 7]),
  (3, [2, 0, 6, 7]),
  (1, [3, 4, 0, 5]),
  (1, [3, 4, 0, 6]),
  (1, [3, 4, 0, 7]),
  (0, [0, 3, 5, 6]),
  (0, [0, 3, 5, 7]),
  (0, [0, 3, 6, 7]),
  (0, [0, 4, 5, 6]),
  (0, [0, 4, 5, 7]),
  (0, [0, 4, 6, 7]),
  (0, [0, 5, 6, 7]),
  (13, [3, 4, 2, 1]),
  (13, [1, 5, 2, 3]),
  (13, [1, 6, 2, 3]),
  (3, [1, 3, 7, 2]),
  (13, [2, 5, 1, 4]),
  (13, [2, 6, 1, 4]),
  (12, [1, 2, 4, 7]),
  (30, [1, 2, 5, 6]),
  (13, [1, 5, 2, 7]),
  (13, [1, 6, 2, 7]),
  (13, [1, 3, 4, 5]),
  (13, [1, 3, 4, 6]),
  (13, [1, 3, 4, 7]),
  (11, [1, 3, 5, 6]),
  (11, [1, 3, 5, 7]),
  (11, [1, 3, 6, 7]),
  (3, [1, 5, 6, 4]),
  (3, [1, 5, 7, 4]),
  (3, [1, 6, 7, 4]),
  (11, [1, 5, 6, 7]),
  (13, [2, 4, 3, 5]),
  (13, [2, 4, 3, 6]),
  (3, [4, 2, 3, 7]),
  (3, [2, 5, 6, 3]),
  (1, [2, 5, 3, 7]),
  (1, [2, 6, 3, 7]),
  (11, [2, 4, 5, 6]),
  (3, [2, 4, 5, 7]),
  (3, [2, 4, 6, 7]),
  (3, [2, 5, 6, 7]),
  (1, [3, 4, 5, 6]),
  (1, [3, 4, 5, 7]),
  (1, [3, 4, 6, 7]),
  (0, [3, 5, 6, 7]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK161_4 : checkFootprintTags host161 4 tags161_4 = true := by decide +kernel
theorem tagLabelsOK161_4 : checkTagLabels models4 tags161_4 = true := by decide +kernel

def tags161_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (94, [1, 2, 0, 5, 3]),
  (94, [1, 2, 0, 6, 3]),
  (77, [1, 0, 2, 3, 7]),
  (94, [2, 1, 0, 5, 4]),
  (94, [2, 1, 0, 6, 4]),
  (86, [1, 2, 0, 4, 7]),
  (222, [1, 2, 0, 5, 6]),
  (94, [1, 2, 0, 5, 7]),
  (94, [1, 2, 0, 6, 7]),
  (77, [1, 3, 4, 0, 5]),
  (77, [1, 3, 4, 0, 6]),
  (77, [1, 3, 4, 0, 7]),
  (75, [1, 0, 3, 5, 6]),
  (75, [1, 0, 3, 5, 7]),
  (75, [1, 0, 3, 6, 7]),
  (11, [1, 0, 5, 6, 4]),
  (11, [1, 0, 5, 7, 4]),
  (11, [1, 0, 6, 7, 4]),
  (75, [1, 0, 5, 6, 7]),
  (77, [2, 4, 3, 0, 5]),
  (77, [2, 4, 3, 0, 6]),
  (13, [2, 4, 3, 0, 7]),
  (11, [2, 0, 5, 6, 3]),
  (3, [2, 0, 5, 3, 7]),
  (3, [2, 0, 6, 3, 7]),
  (75, [2, 0, 4, 5, 6]),
  (11, [2, 0, 4, 5, 7]),
  (11, [2, 0, 4, 6, 7]),
  (11, [2, 0, 5, 6, 7]),
  (1, [3, 4, 0, 5, 6]),
  (1, [3, 4, 0, 5, 7]),
  (1, [3, 4, 0, 6, 7]),
  (0, [0, 3, 5, 6, 7]),
  (0, [0, 4, 5, 6, 7]),
  (236, [1, 2, 4, 3, 5]),
  (236, [1, 2, 4, 3, 6]),
  (86, [1, 4, 3, 2, 7]),
  (94, [1, 2, 5, 6, 3]),
  (77, [1, 5, 2, 3, 7]),
  (77, [1, 6, 2, 3, 7]),
  (94, [2, 1, 5, 6, 4]),
  (86, [1, 2, 5, 4, 7]),
  (86, [1, 2, 6, 4, 7]),
  (94, [1, 2, 5, 6, 7]),
  (77, [1, 3, 4, 5, 6]),
  (77, [1, 3, 4, 5, 7]),
  (77, [1, 3, 4, 6, 7]),
  (75, [1, 3, 5, 6, 7]),
  (11, [1, 5, 6, 7, 4]),
  (77, [2, 4, 3, 5, 6]),
  (13, [2, 4, 3, 5, 7]),
  (13, [2, 4, 3, 6, 7]),
  (3, [2, 5, 6, 3, 7]),
  (11, [2, 4, 5, 6, 7]),
  (1, [3, 4, 5, 6, 7])
]
theorem tagsOK161_5 : checkFootprintTags host161 5 tags161_5 = true := by decide +kernel
theorem tagLabelsOK161_5 : checkTagLabels models5 tags161_5 = true := by decide +kernel

def tags161_6 : List (RootTag 8) := [
  (3308, [1, 2, 4, 3, 0, 5]),
  (3308, [1, 2, 4, 3, 0, 6]),
  (1260, [1, 2, 4, 3, 0, 7]),
  (1246, [1, 2, 0, 5, 6, 3]),
  (1118, [1, 2, 0, 5, 3, 7]),
  (1118, [1, 2, 0, 6, 3, 7]),
  (1246, [2, 1, 0, 5, 6, 4]),
  (1182, [1, 2, 0, 5, 4, 7]),
  (1182, [1, 2, 0, 6, 4, 7]),
  (1246, [1, 2, 0, 5, 6, 7]),
  (1101, [1, 3, 4, 0, 5, 6]),
  (1101, [1, 3, 4, 0, 5, 7]),
  (1101, [1, 3, 4, 0, 6, 7]),
  (1099, [1, 0, 3, 5, 6, 7]),
  (75, [1, 0, 5, 6, 7, 4]),
  (1101, [2, 4, 3, 0, 5, 6]),
  (77, [2, 4, 3, 0, 5, 7]),
  (77, [2, 4, 3, 0, 6, 7]),
  (11, [2, 0, 5, 6, 3, 7]),
  (75, [2, 0, 4, 5, 6, 7]),
  (1, [3, 4, 0, 5, 6, 7]),
  (3308, [1, 2, 4, 3, 5, 6]),
  (1260, [1, 2, 4, 3, 5, 7]),
  (1260, [1, 2, 4, 3, 6, 7]),
  (1118, [1, 2, 5, 6, 3, 7]),
  (1182, [1, 2, 5, 6, 4, 7]),
  (1101, [1, 3, 4, 5, 6, 7]),
  (77, [2, 4, 3, 5, 6, 7])
]
theorem tagsOK161_6 : checkFootprintTags host161 6 tags161_6 = true := by decide +kernel
theorem tagLabelsOK161_6 : checkTagLabels models6 tags161_6 = true := by decide +kernel

theorem valueTagged161_0 : bTagged0 host161 tags161_4 tags161_5 tags161_6 = 4004121330662400000000000 := by decide +kernel
theorem valueTagged161_1 : bTagged1 host161 tags161_4 tags161_5 tags161_6 = -268429295616000000000000 := by decide +kernel
theorem valueTagged161_2 : bTagged2 host161 tags161_4 tags161_5 tags161_6 = -2398963454208000000000000 := by decide +kernel
theorem valueTagged161_3 : bTagged3 host161 tags161_4 tags161_5 tags161_6 = 280721386033732767091200 := by decide +kernel
theorem valueTagged161_4 : bTagged4 host161 tags161_4 tags161_5 tags161_6 = 0 := by decide +kernel
theorem valueTagged161_5 : bTagged5 host161 tags161_4 tags161_5 tags161_6 = -30354580655416928505600 := by decide +kernel
theorem valueTagged161_6 : bTagged6 host161 tags161_4 tags161_5 tags161_6 = -14227645706603205810364800 := by decide +kernel
theorem valueTagged161_7 : bTagged7 host161 tags161_4 tags161_5 tags161_6 = 16195303606137847567200000 := by decide +kernel
theorem valueTagged161_8 : bTagged8 host161 tags161_4 tags161_5 tags161_6 = 1112829677224110169459200 := by decide +kernel
theorem valueTagged161_9 : bTagged9 host161 tags161_4 tags161_5 tags161_6 = 304080273919453369680000 := by decide +kernel
theorem valueTagged161_10 : bTagged10 host161 tags161_4 tags161_5 tags161_6 = 439485004224000000000000 := by decide +kernel
theorem valueTagged161_11 : bTagged11 host161 tags161_4 tags161_5 tags161_6 = 2919192730264936240243200 := by decide +kernel
theorem valueTagged161_12 : bTagged12 host161 tags161_4 tags161_5 tags161_6 = 0 := by decide +kernel
theorem valueTagged161_13 : bTagged13 host161 tags161_4 tags161_5 tags161_6 = -5221583628131631642134400 := by decide +kernel
theorem valueTagged161_14 : bTagged14 host161 tags161_4 tags161_5 tags161_6 = -995585040204578914053600 := by decide +kernel
theorem valueTagged161_15 : bTagged15 host161 tags161_4 tags161_5 tags161_6 = 0 := by decide +kernel
theorem valueTagged161_16 : bTagged16 host161 tags161_4 tags161_5 tags161_6 = -42879064780800000000000 := by decide +kernel
theorem valueTagged161_17 : bTagged17 host161 tags161_4 tags161_5 tags161_6 = -397739171454000163215360 := by decide +kernel
theorem valueTagged161_18 : bTagged18 host161 tags161_4 tags161_5 tags161_6 = -244251112037713846895520 := by decide +kernel
theorem valueTagged161_19 : bTagged19 host161 tags161_4 tags161_5 tags161_6 = -1486585967043079694707200 := by decide +kernel
end Erdos23Certificate103R1H8Core
