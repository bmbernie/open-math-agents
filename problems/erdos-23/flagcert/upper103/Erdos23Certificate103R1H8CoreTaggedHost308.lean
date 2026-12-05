import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags308_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (30, [0, 4, 1, 2]),
  (11, [0, 1, 2, 5]),
  (13, [0, 1, 6, 2]),
  (3, [0, 1, 2, 7]),
  (11, [1, 0, 3, 4]),
  (13, [0, 1, 3, 5]),
  (11, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (13, [0, 1, 4, 5]),
  (11, [1, 0, 4, 6]),
  (3, [1, 0, 4, 7]),
  (13, [0, 1, 6, 5]),
  (3, [0, 1, 5, 7]),
  (13, [1, 6, 7, 0]),
  (11, [2, 0, 3, 4]),
  (13, [0, 2, 3, 5]),
  (3, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (13, [0, 2, 4, 5]),
  (3, [2, 0, 4, 6]),
  (3, [2, 0, 4, 7]),
  (3, [0, 2, 5, 6]),
  (3, [0, 2, 5, 7]),
  (12, [0, 6, 7, 2]),
  (1, [0, 5, 3, 4]),
  (0, [0, 3, 4, 6]),
  (0, [0, 3, 4, 7]),
  (1, [0, 5, 3, 6]),
  (1, [0, 5, 3, 7]),
  (1, [6, 7, 0, 3]),
  (1, [0, 5, 4, 6]),
  (1, [0, 5, 4, 7]),
  (1, [6, 7, 0, 4]),
  (12, [0, 6, 7, 5]),
  (30, [1, 2, 3, 4]),
  (3, [3, 1, 2, 5]),
  (13, [1, 3, 2, 6]),
  (3, [3, 1, 2, 7]),
  (3, [4, 1, 2, 5]),
  (13, [1, 4, 2, 6]),
  (3, [4, 1, 2, 7]),
  (1, [1, 6, 2, 5]),
  (0, [1, 2, 5, 7]),
  (3, [6, 1, 7, 2]),
  (3, [1, 3, 4, 5]),
  (11, [1, 3, 4, 6]),
  (3, [1, 3, 4, 7]),
  (3, [1, 3, 6, 5]),
  (1, [1, 3, 5, 7]),
  (13, [1, 6, 7, 3]),
  (3, [1, 4, 6, 5]),
  (1, [1, 4, 5, 7]),
  (13, [1, 6, 7, 4]),
  (3, [6, 1, 7, 5]),
  (3, [2, 3, 4, 5]),
  (3, [2, 3, 4, 6]),
  (3, [2, 3, 4, 7]),
  (1, [2, 3, 5, 6]),
  (1, [2, 3, 5, 7]),
  (12, [2, 6, 7, 3]),
  (1, [2, 4, 5, 6]),
  (1, [2, 4, 5, 7]),
  (12, [2, 6, 7, 4]),
  (1, [6, 7, 2, 5]),
  (0, [3, 4, 5, 6]),
  (0, [3, 4, 5, 7]),
  (1, [6, 7, 3, 4]),
  (1, [6, 7, 3, 5]),
  (1, [6, 7, 4, 5])
]
theorem tagsOK308_4 : checkFootprintTags host308 4 tags308_4 = true := by decide +kernel
theorem tagLabelsOK308_4 : checkTagLabels models4 tags308_4 = true := by decide +kernel

def tags308_5 : List (RootTag 8) := [
  (222, [1, 2, 0, 3, 4]),
  (94, [0, 3, 1, 2, 5]),
  (94, [1, 2, 0, 3, 6]),
  (30, [0, 3, 1, 2, 7]),
  (94, [0, 4, 1, 2, 5]),
  (94, [1, 2, 0, 4, 6]),
  (30, [0, 4, 1, 2, 7]),
  (77, [0, 1, 6, 2, 5]),
  (11, [0, 1, 2, 5, 7]),
  (86, [0, 6, 1, 7, 2]),
  (77, [1, 0, 5, 3, 4]),
  (75, [1, 0, 3, 4, 6]),
  (11, [1, 0, 3, 4, 7]),
  (77, [1, 0, 5, 3, 6]),
  (13, [0, 1, 3, 5, 7]),
  (77, [1, 6, 7, 0, 3]),
  (77, [1, 0, 5, 4, 6]),
  (13, [0, 1, 4, 5, 7]),
  (77, [1, 6, 7, 0, 4]),
  (86, [0, 6, 1, 7, 5]),
  (77, [2, 0, 5, 3, 4]),
  (11, [2, 0, 3, 4, 6]),
  (11, [2, 0, 3, 4, 7]),
  (13, [0, 2, 3, 5, 6]),
  (13, [0, 2, 3, 5, 7]),
  (76, [2, 6, 7, 0, 3]),
  (13, [0, 2, 4, 5, 6]),
  (13, [0, 2, 4, 5, 7]),
  (76, [2, 6, 7, 0, 4]),
  (76, [0, 6, 7, 2, 5]),
  (1, [0, 5, 3, 4, 6]),
  (1, [0, 5, 3, 4, 7]),
  (1, [6, 7, 0, 3, 4]),
  (12, [0, 6, 7, 5, 3]),
  (12, [0, 6, 7, 5, 4]),
  (30, [1, 2, 3, 4, 5]),
  (94, [1, 2, 3, 4, 6]),
  (30, [1, 2, 3, 4, 7]),
  (13, [1, 3, 2, 6, 5]),
  (3, [3, 1, 2, 5, 7]),
  (86, [3, 6, 1, 7, 2]),
  (13, [1, 4, 2, 6, 5]),
  (3, [4, 1, 2, 5, 7]),
  (86, [4, 6, 1, 7, 2]),
  (3, [6, 1, 7, 2, 5]),
  (11, [1, 3, 4, 6, 5]),
  (3, [1, 3, 4, 5, 7]),
  (77, [1, 6, 7, 3, 4]),
  (13, [1, 6, 7, 3, 5]),
  (13, [1, 6, 7, 4, 5]),
  (3, [2, 3, 4, 5, 6]),
  (3, [2, 3, 4, 5, 7]),
  (76, [2, 6, 7, 3, 4]),
  (12, [2, 6, 7, 3, 5]),
  (12, [2, 6, 7, 4, 5]),
  (1, [6, 7, 3, 4, 5])
]
theorem tagsOK308_5 : checkFootprintTags host308 5 tags308_5 = true := by decide +kernel
theorem tagLabelsOK308_5 : checkTagLabels models5 tags308_5 = true := by decide +kernel

def tags308_6 : List (RootTag 8) := [
  (3302, [1, 2, 0, 5, 3, 4]),
  (1246, [1, 2, 0, 3, 4, 6]),
  (222, [1, 2, 0, 3, 4, 7]),
  (1197, [0, 1, 3, 2, 6, 5]),
  (94, [0, 3, 1, 2, 5, 7]),
  (3298, [1, 2, 6, 7, 0, 3]),
  (1197, [0, 1, 4, 2, 6, 5]),
  (94, [0, 4, 1, 2, 5, 7]),
  (3298, [1, 2, 6, 7, 0, 4]),
  (1110, [0, 6, 1, 7, 2, 5]),
  (1101, [1, 0, 5, 3, 4, 6]),
  (77, [1, 0, 5, 3, 4, 7]),
  (1101, [1, 6, 7, 0, 3, 4]),
  (1187, [1, 0, 6, 7, 5, 3]),
  (1187, [1, 0, 6, 7, 5, 4]),
  (77, [2, 0, 5, 3, 4, 6]),
  (77, [2, 0, 5, 3, 4, 7]),
  (1100, [2, 6, 7, 0, 3, 4]),
  (1185, [0, 2, 6, 7, 3, 5]),
  (1185, [0, 2, 6, 7, 4, 5]),
  (12, [0, 6, 7, 5, 3, 4]),
  (94, [1, 2, 3, 4, 6, 5]),
  (30, [1, 2, 3, 4, 5, 7]),
  (3298, [1, 2, 6, 7, 3, 4]),
  (86, [3, 6, 1, 7, 2, 5]),
  (86, [4, 6, 1, 7, 2, 5]),
  (77, [1, 6, 7, 3, 4, 5]),
  (76, [2, 6, 7, 3, 4, 5])
]
theorem tagsOK308_6 : checkFootprintTags host308 6 tags308_6 = true := by decide +kernel
theorem tagLabelsOK308_6 : checkTagLabels models6 tags308_6 = true := by decide +kernel

theorem valueTagged308_0 : bTagged0 host308 tags308_4 tags308_5 tags308_6 = 3859155254937600000000000 := by decide +kernel
theorem valueTagged308_1 : bTagged1 host308 tags308_4 tags308_5 tags308_6 = 0 := by decide +kernel
theorem valueTagged308_2 : bTagged2 host308 tags308_4 tags308_5 tags308_6 = 629035615008000000000000 := by decide +kernel
theorem valueTagged308_3 : bTagged3 host308 tags308_4 tags308_5 tags308_6 = 467524291789172091342240 := by decide +kernel
theorem valueTagged308_4 : bTagged4 host308 tags308_4 tags308_5 tags308_6 = 0 := by decide +kernel
theorem valueTagged308_5 : bTagged5 host308 tags308_4 tags308_5 tags308_6 = 0 := by decide +kernel
theorem valueTagged308_6 : bTagged6 host308 tags308_4 tags308_5 tags308_6 = -12426406513459809804460800 := by decide +kernel
theorem valueTagged308_7 : bTagged7 host308 tags308_4 tags308_5 tags308_6 = -1046978423444653995657600 := by decide +kernel
theorem valueTagged308_8 : bTagged8 host308 tags308_4 tags308_5 tags308_6 = 0 := by decide +kernel
theorem valueTagged308_9 : bTagged9 host308 tags308_4 tags308_5 tags308_6 = -2443810621608207878140800 := by decide +kernel
theorem valueTagged308_10 : bTagged10 host308 tags308_4 tags308_5 tags308_6 = -211333881576623319936000 := by decide +kernel
theorem valueTagged308_11 : bTagged11 host308 tags308_4 tags308_5 tags308_6 = -4031525238047433381024000 := by decide +kernel
theorem valueTagged308_12 : bTagged12 host308 tags308_4 tags308_5 tags308_6 = 10620787858645328053804800 := by decide +kernel
theorem valueTagged308_13 : bTagged13 host308 tags308_4 tags308_5 tags308_6 = 0 := by decide +kernel
theorem valueTagged308_14 : bTagged14 host308 tags308_4 tags308_5 tags308_6 = 0 := by decide +kernel
theorem valueTagged308_15 : bTagged15 host308 tags308_4 tags308_5 tags308_6 = 5386936871670735569385600 := by decide +kernel
theorem valueTagged308_16 : bTagged16 host308 tags308_4 tags308_5 tags308_6 = 260084599574090218214400 := by decide +kernel
theorem valueTagged308_17 : bTagged17 host308 tags308_4 tags308_5 tags308_6 = -24377754819927518639040 := by decide +kernel
theorem valueTagged308_18 : bTagged18 host308 tags308_4 tags308_5 tags308_6 = -149223451361854719043680 := by decide +kernel
theorem valueTagged308_19 : bTagged19 host308 tags308_4 tags308_5 tags308_6 = -948119561316727271859840 := by decide +kernel
end Erdos23Certificate103R1H8Core
