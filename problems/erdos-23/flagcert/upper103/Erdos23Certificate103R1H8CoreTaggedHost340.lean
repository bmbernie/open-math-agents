import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags340_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (30, [0, 4, 1, 2]),
  (30, [0, 5, 1, 2]),
  (30, [0, 6, 1, 2]),
  (11, [0, 1, 2, 7]),
  (11, [1, 0, 3, 4]),
  (11, [1, 0, 3, 5]),
  (11, [1, 0, 3, 6]),
  (30, [0, 3, 1, 7]),
  (11, [1, 0, 4, 5]),
  (11, [1, 0, 4, 6]),
  (13, [0, 1, 4, 7]),
  (11, [1, 0, 5, 6]),
  (13, [0, 1, 5, 7]),
  (13, [0, 1, 6, 7]),
  (11, [2, 0, 3, 4]),
  (11, [2, 0, 3, 5]),
  (11, [2, 0, 3, 6]),
  (30, [0, 3, 2, 7]),
  (11, [2, 0, 4, 5]),
  (11, [2, 0, 4, 6]),
  (13, [0, 2, 4, 7]),
  (11, [2, 0, 5, 6]),
  (13, [0, 2, 5, 7]),
  (13, [0, 2, 6, 7]),
  (0, [0, 3, 4, 5]),
  (0, [0, 3, 4, 6]),
  (3, [7, 0, 3, 4]),
  (0, [0, 3, 5, 6]),
  (3, [7, 0, 3, 5]),
  (3, [7, 0, 3, 6]),
  (0, [0, 4, 5, 6]),
  (1, [0, 7, 4, 5]),
  (1, [0, 7, 4, 6]),
  (1, [0, 7, 5, 6]),
  (30, [1, 2, 3, 4]),
  (30, [1, 2, 3, 5]),
  (30, [1, 2, 3, 6]),
  (11, [3, 1, 2, 7]),
  (30, [1, 2, 4, 5]),
  (30, [1, 2, 4, 6]),
  (3, [4, 1, 2, 7]),
  (30, [1, 2, 5, 6]),
  (3, [5, 1, 2, 7]),
  (3, [6, 1, 2, 7]),
  (11, [1, 3, 4, 5]),
  (11, [1, 3, 4, 6]),
  (13, [1, 3, 7, 4]),
  (11, [1, 3, 5, 6]),
  (13, [1, 3, 7, 5]),
  (13, [1, 3, 7, 6]),
  (11, [1, 4, 5, 6]),
  (3, [1, 4, 5, 7]),
  (3, [1, 4, 6, 7]),
  (3, [1, 5, 6, 7]),
  (11, [2, 3, 4, 5]),
  (11, [2, 3, 4, 6]),
  (13, [2, 3, 7, 4]),
  (11, [2, 3, 5, 6]),
  (13, [2, 3, 7, 5]),
  (13, [2, 3, 7, 6]),
  (11, [2, 4, 5, 6]),
  (3, [2, 4, 5, 7]),
  (3, [2, 4, 6, 7]),
  (3, [2, 5, 6, 7]),
  (0, [3, 4, 5, 6]),
  (1, [3, 7, 4, 5]),
  (1, [3, 7, 4, 6]),
  (1, [3, 7, 5, 6]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK340_4 : checkFootprintTags host340 4 tags340_4 = true := by decide +kernel
theorem tagLabelsOK340_4 : checkTagLabels models4 tags340_4 = true := by decide +kernel

def tags340_5 : List (RootTag 8) := [
  (222, [1, 2, 0, 3, 4]),
  (222, [1, 2, 0, 3, 5]),
  (222, [1, 2, 0, 3, 6]),
  (222, [0, 3, 1, 2, 7]),
  (222, [1, 2, 0, 4, 5]),
  (222, [1, 2, 0, 4, 6]),
  (94, [0, 4, 1, 2, 7]),
  (222, [1, 2, 0, 5, 6]),
  (94, [0, 5, 1, 2, 7]),
  (94, [0, 6, 1, 2, 7]),
  (75, [1, 0, 3, 4, 5]),
  (75, [1, 0, 3, 4, 6]),
  (94, [1, 7, 0, 3, 4]),
  (75, [1, 0, 3, 5, 6]),
  (94, [1, 7, 0, 3, 5]),
  (94, [1, 7, 0, 3, 6]),
  (75, [1, 0, 4, 5, 6]),
  (77, [1, 0, 7, 4, 5]),
  (77, [1, 0, 7, 4, 6]),
  (77, [1, 0, 7, 5, 6]),
  (75, [2, 0, 3, 4, 5]),
  (75, [2, 0, 3, 4, 6]),
  (94, [2, 7, 0, 3, 4]),
  (75, [2, 0, 3, 5, 6]),
  (94, [2, 7, 0, 3, 5]),
  (94, [2, 7, 0, 3, 6]),
  (75, [2, 0, 4, 5, 6]),
  (77, [2, 0, 7, 4, 5]),
  (77, [2, 0, 7, 4, 6]),
  (77, [2, 0, 7, 5, 6]),
  (0, [0, 3, 4, 5, 6]),
  (3, [7, 0, 3, 4, 5]),
  (3, [7, 0, 3, 4, 6]),
  (3, [7, 0, 3, 5, 6]),
  (1, [0, 7, 4, 5, 6]),
  (222, [1, 2, 3, 4, 5]),
  (222, [1, 2, 3, 4, 6]),
  (94, [3, 4, 1, 2, 7]),
  (222, [1, 2, 3, 5, 6]),
  (94, [3, 5, 1, 2, 7]),
  (94, [3, 6, 1, 2, 7]),
  (222, [1, 2, 4, 5, 6]),
  (30, [1, 2, 4, 5, 7]),
  (30, [1, 2, 4, 6, 7]),
  (30, [1, 2, 5, 6, 7]),
  (75, [1, 3, 4, 5, 6]),
  (77, [1, 3, 7, 4, 5]),
  (77, [1, 3, 7, 4, 6]),
  (77, [1, 3, 7, 5, 6]),
  (11, [1, 4, 5, 6, 7]),
  (75, [2, 3, 4, 5, 6]),
  (77, [2, 3, 7, 4, 5]),
  (77, [2, 3, 7, 4, 6]),
  (77, [2, 3, 7, 5, 6]),
  (11, [2, 4, 5, 6, 7]),
  (1, [3, 7, 4, 5, 6])
]
theorem tagsOK340_5 : checkFootprintTags host340 5 tags340_5 = true := by decide +kernel
theorem tagLabelsOK340_5 : checkTagLabels models5 tags340_5 = true := by decide +kernel

def tags340_6 : List (RootTag 8) := [
  (3294, [1, 2, 0, 3, 4, 5]),
  (3294, [1, 2, 0, 3, 4, 6]),
  (3576, [0, 3, 4, 1, 2, 7]),
  (3294, [1, 2, 0, 3, 5, 6]),
  (3576, [0, 3, 5, 1, 2, 7]),
  (3576, [0, 3, 6, 1, 2, 7]),
  (3294, [1, 2, 0, 4, 5, 6]),
  (3302, [1, 2, 0, 7, 4, 5]),
  (3302, [1, 2, 0, 7, 4, 6]),
  (3302, [1, 2, 0, 7, 5, 6]),
  (1099, [1, 0, 3, 4, 5, 6]),
  (1118, [1, 7, 0, 3, 4, 5]),
  (1118, [1, 7, 0, 3, 4, 6]),
  (1118, [1, 7, 0, 3, 5, 6]),
  (1101, [1, 0, 7, 4, 5, 6]),
  (1099, [2, 0, 3, 4, 5, 6]),
  (1118, [2, 7, 0, 3, 4, 5]),
  (1118, [2, 7, 0, 3, 4, 6]),
  (1118, [2, 7, 0, 3, 5, 6]),
  (1101, [2, 0, 7, 4, 5, 6]),
  (3, [7, 0, 3, 4, 5, 6]),
  (3294, [1, 2, 3, 4, 5, 6]),
  (3302, [1, 2, 3, 7, 4, 5]),
  (3302, [1, 2, 3, 7, 4, 6]),
  (3302, [1, 2, 3, 7, 5, 6]),
  (222, [1, 2, 4, 5, 6, 7]),
  (1101, [1, 3, 7, 4, 5, 6]),
  (1101, [2, 3, 7, 4, 5, 6])
]
theorem tagsOK340_6 : checkFootprintTags host340 6 tags340_6 = true := by decide +kernel
theorem tagLabelsOK340_6 : checkTagLabels models6 tags340_6 = true := by decide +kernel

theorem valueTagged340_0 : bTagged0 host340 tags340_4 tags340_5 tags340_6 = 5576230940544000000000000 := by decide +kernel
theorem valueTagged340_1 : bTagged1 host340 tags340_4 tags340_5 tags340_6 = 151816568832000000000000 := by decide +kernel
theorem valueTagged340_2 : bTagged2 host340 tags340_4 tags340_5 tags340_6 = -2998704317760000000000000 := by decide +kernel
theorem valueTagged340_3 : bTagged3 host340 tags340_4 tags340_5 tags340_6 = 3619055223086138366284320 := by decide +kernel
theorem valueTagged340_4 : bTagged4 host340 tags340_4 tags340_5 tags340_6 = 0 := by decide +kernel
theorem valueTagged340_5 : bTagged5 host340 tags340_4 tags340_5 tags340_6 = 6102426264151911382195200 := by decide +kernel
theorem valueTagged340_6 : bTagged6 host340 tags340_4 tags340_5 tags340_6 = 0 := by decide +kernel
theorem valueTagged340_7 : bTagged7 host340 tags340_4 tags340_5 tags340_6 = -3192606135919747250496000 := by decide +kernel
theorem valueTagged340_8 : bTagged8 host340 tags340_4 tags340_5 tags340_6 = -7741488243189682416268800 := by decide +kernel
theorem valueTagged340_9 : bTagged9 host340 tags340_4 tags340_5 tags340_6 = 0 := by decide +kernel
theorem valueTagged340_10 : bTagged10 host340 tags340_4 tags340_5 tags340_6 = 92697654484136987769600 := by decide +kernel
theorem valueTagged340_11 : bTagged11 host340 tags340_4 tags340_5 tags340_6 = 0 := by decide +kernel
theorem valueTagged340_12 : bTagged12 host340 tags340_4 tags340_5 tags340_6 = -8657459634574416985862400 := by decide +kernel
theorem valueTagged340_13 : bTagged13 host340 tags340_4 tags340_5 tags340_6 = -1467155244672000000000000 := by decide +kernel
theorem valueTagged340_14 : bTagged14 host340 tags340_4 tags340_5 tags340_6 = 12625823674873333527091200 := by decide +kernel
theorem valueTagged340_15 : bTagged15 host340 tags340_4 tags340_5 tags340_6 = 0 := by decide +kernel
theorem valueTagged340_16 : bTagged16 host340 tags340_4 tags340_5 tags340_6 = -1680507104140800000000000 := by decide +kernel
theorem valueTagged340_17 : bTagged17 host340 tags340_4 tags340_5 tags340_6 = -3520308108879373926140160 := by decide +kernel
theorem valueTagged340_18 : bTagged18 host340 tags340_4 tags340_5 tags340_6 = 1575726237191060686440000 := by decide +kernel
theorem valueTagged340_19 : bTagged19 host340 tags340_4 tags340_5 tags340_6 = -543798987940828053020160 := by decide +kernel
end Erdos23Certificate103R1H8Core
