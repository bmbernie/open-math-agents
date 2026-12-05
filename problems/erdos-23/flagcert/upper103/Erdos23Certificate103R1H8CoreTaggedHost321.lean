import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags321_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (30, [0, 4, 1, 2]),
  (13, [0, 1, 5, 2]),
  (13, [0, 2, 6, 1]),
  (3, [0, 1, 2, 7]),
  (11, [1, 0, 3, 4]),
  (11, [1, 0, 3, 5]),
  (3, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (11, [1, 0, 4, 5]),
  (3, [1, 0, 4, 6]),
  (3, [1, 0, 4, 7]),
  (3, [1, 0, 5, 6]),
  (13, [1, 5, 7, 0]),
  (1, [0, 1, 6, 7]),
  (11, [2, 0, 3, 4]),
  (3, [2, 0, 3, 5]),
  (11, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (3, [2, 0, 4, 5]),
  (11, [2, 0, 4, 6]),
  (3, [2, 0, 4, 7]),
  (3, [2, 0, 6, 5]),
  (12, [0, 5, 7, 2]),
  (3, [2, 0, 6, 7]),
  (0, [0, 3, 4, 5]),
  (0, [0, 3, 4, 6]),
  (0, [0, 3, 4, 7]),
  (0, [0, 3, 5, 6]),
  (1, [5, 7, 0, 3]),
  (0, [0, 3, 6, 7]),
  (0, [0, 4, 5, 6]),
  (1, [5, 7, 0, 4]),
  (0, [0, 4, 6, 7]),
  (1, [5, 7, 0, 6]),
  (30, [1, 2, 3, 4]),
  (13, [1, 3, 2, 5]),
  (13, [2, 3, 1, 6]),
  (3, [3, 1, 2, 7]),
  (13, [1, 4, 2, 5]),
  (13, [2, 4, 1, 6]),
  (3, [4, 1, 2, 7]),
  (12, [1, 2, 6, 5]),
  (3, [5, 1, 7, 2]),
  (1, [2, 6, 1, 7]),
  (11, [1, 3, 4, 5]),
  (3, [1, 3, 4, 6]),
  (3, [1, 3, 4, 7]),
  (3, [1, 3, 5, 6]),
  (13, [1, 5, 7, 3]),
  (1, [1, 3, 6, 7]),
  (3, [1, 4, 5, 6]),
  (13, [1, 5, 7, 4]),
  (1, [1, 4, 6, 7]),
  (3, [5, 1, 7, 6]),
  (3, [2, 3, 4, 5]),
  (11, [2, 3, 4, 6]),
  (3, [2, 3, 4, 7]),
  (3, [2, 3, 6, 5]),
  (12, [2, 5, 7, 3]),
  (3, [2, 3, 6, 7]),
  (3, [2, 4, 6, 5]),
  (12, [2, 5, 7, 4]),
  (3, [2, 4, 6, 7]),
  (12, [2, 5, 7, 6]),
  (0, [3, 4, 5, 6]),
  (1, [5, 7, 3, 4]),
  (0, [3, 4, 6, 7]),
  (1, [5, 7, 3, 6]),
  (1, [5, 7, 4, 6])
]
theorem tagsOK321_4 : checkFootprintTags host321 4 tags321_4 = true := by decide +kernel
theorem tagLabelsOK321_4 : checkTagLabels models4 tags321_4 = true := by decide +kernel

def tags321_5 : List (RootTag 8) := [
  (222, [1, 2, 0, 3, 4]),
  (94, [1, 2, 0, 3, 5]),
  (94, [2, 1, 0, 3, 6]),
  (30, [0, 3, 1, 2, 7]),
  (94, [1, 2, 0, 4, 5]),
  (94, [2, 1, 0, 4, 6]),
  (30, [0, 4, 1, 2, 7]),
  (86, [1, 2, 0, 6, 5]),
  (86, [0, 5, 1, 7, 2]),
  (13, [0, 2, 6, 1, 7]),
  (75, [1, 0, 3, 4, 5]),
  (11, [1, 0, 3, 4, 6]),
  (11, [1, 0, 3, 4, 7]),
  (11, [1, 0, 3, 5, 6]),
  (77, [1, 5, 7, 0, 3]),
  (3, [1, 0, 3, 6, 7]),
  (11, [1, 0, 4, 5, 6]),
  (77, [1, 5, 7, 0, 4]),
  (3, [1, 0, 4, 6, 7]),
  (13, [1, 5, 7, 0, 6]),
  (11, [2, 0, 3, 4, 5]),
  (75, [2, 0, 3, 4, 6]),
  (11, [2, 0, 3, 4, 7]),
  (11, [2, 0, 3, 6, 5]),
  (76, [2, 5, 7, 0, 3]),
  (11, [2, 0, 3, 6, 7]),
  (11, [2, 0, 4, 6, 5]),
  (76, [2, 5, 7, 0, 4]),
  (11, [2, 0, 4, 6, 7]),
  (76, [2, 5, 7, 0, 6]),
  (0, [0, 3, 4, 5, 6]),
  (1, [5, 7, 0, 3, 4]),
  (0, [0, 3, 4, 6, 7]),
  (1, [5, 7, 0, 3, 6]),
  (1, [5, 7, 0, 4, 6]),
  (94, [1, 2, 3, 4, 5]),
  (94, [2, 1, 3, 4, 6]),
  (30, [1, 2, 3, 4, 7]),
  (86, [1, 2, 3, 6, 5]),
  (86, [3, 5, 1, 7, 2]),
  (13, [2, 3, 1, 6, 7]),
  (86, [1, 2, 4, 6, 5]),
  (86, [4, 5, 1, 7, 2]),
  (13, [2, 4, 1, 6, 7]),
  (76, [5, 2, 6, 1, 7]),
  (11, [1, 3, 4, 5, 6]),
  (77, [1, 5, 7, 3, 4]),
  (3, [1, 3, 4, 6, 7]),
  (13, [1, 5, 7, 3, 6]),
  (13, [1, 5, 7, 4, 6]),
  (11, [2, 3, 4, 6, 5]),
  (76, [2, 5, 7, 3, 4]),
  (11, [2, 3, 4, 6, 7]),
  (76, [2, 5, 7, 3, 6]),
  (76, [2, 5, 7, 4, 6]),
  (1, [5, 7, 3, 4, 6])
]
theorem tagsOK321_5 : checkFootprintTags host321 5 tags321_5 = true := by decide +kernel
theorem tagLabelsOK321_5 : checkTagLabels models5 tags321_5 = true := by decide +kernel

def tags321_6 : List (RootTag 8) := [
  (1246, [1, 2, 0, 3, 4, 5]),
  (1246, [2, 1, 0, 3, 4, 6]),
  (222, [1, 2, 0, 3, 4, 7]),
  (1182, [1, 2, 0, 3, 6, 5]),
  (3298, [1, 2, 5, 7, 0, 3]),
  (94, [2, 1, 0, 3, 6, 7]),
  (1182, [1, 2, 0, 4, 6, 5]),
  (3298, [1, 2, 5, 7, 0, 4]),
  (94, [2, 1, 0, 4, 6, 7]),
  (1196, [2, 5, 1, 0, 7, 6]),
  (75, [1, 0, 3, 4, 5, 6]),
  (1101, [1, 5, 7, 0, 3, 4]),
  (11, [1, 0, 3, 4, 6, 7]),
  (77, [1, 5, 7, 0, 3, 6]),
  (77, [1, 5, 7, 0, 4, 6]),
  (75, [2, 0, 3, 4, 6, 5]),
  (1100, [2, 5, 7, 0, 3, 4]),
  (75, [2, 0, 3, 4, 6, 7]),
  (1100, [2, 5, 7, 0, 3, 6]),
  (1100, [2, 5, 7, 0, 4, 6]),
  (1, [5, 7, 0, 3, 4, 6]),
  (1182, [1, 2, 3, 4, 6, 5]),
  (3298, [1, 2, 5, 7, 3, 4]),
  (94, [2, 1, 3, 4, 6, 7]),
  (1196, [2, 5, 1, 3, 7, 6]),
  (1196, [2, 5, 1, 4, 7, 6]),
  (77, [1, 5, 7, 3, 4, 6]),
  (1100, [2, 5, 7, 3, 4, 6])
]
theorem tagsOK321_6 : checkFootprintTags host321 6 tags321_6 = true := by decide +kernel
theorem tagLabelsOK321_6 : checkTagLabels models6 tags321_6 = true := by decide +kernel

theorem valueTagged321_0 : bTagged0 host321 tags321_4 tags321_5 tags321_6 = 2235228451315200000000000 := by decide +kernel
theorem valueTagged321_1 : bTagged1 host321 tags321_4 tags321_5 tags321_6 = 193621131264000000000000 := by decide +kernel
theorem valueTagged321_2 : bTagged2 host321 tags321_4 tags321_5 tags321_6 = -782927073216000000000000 := by decide +kernel
theorem valueTagged321_3 : bTagged3 host321 tags321_4 tags321_5 tags321_6 = 422348312182496660577120 := by decide +kernel
theorem valueTagged321_4 : bTagged4 host321 tags321_4 tags321_5 tags321_6 = 0 := by decide +kernel
theorem valueTagged321_5 : bTagged5 host321 tags321_4 tags321_5 tags321_6 = 1270021245676531144358400 := by decide +kernel
theorem valueTagged321_6 : bTagged6 host321 tags321_4 tags321_5 tags321_6 = -9984881713298314345689600 := by decide +kernel
theorem valueTagged321_7 : bTagged7 host321 tags321_4 tags321_5 tags321_6 = -594976672320187379068800 := by decide +kernel
theorem valueTagged321_8 : bTagged8 host321 tags321_4 tags321_5 tags321_6 = 0 := by decide +kernel
theorem valueTagged321_9 : bTagged9 host321 tags321_4 tags321_5 tags321_6 = 265884842077165083340800 := by decide +kernel
theorem valueTagged321_10 : bTagged10 host321 tags321_4 tags321_5 tags321_6 = 14243414270619763326412800 := by decide +kernel
theorem valueTagged321_11 : bTagged11 host321 tags321_4 tags321_5 tags321_6 = 0 := by decide +kernel
theorem valueTagged321_12 : bTagged12 host321 tags321_4 tags321_5 tags321_6 = -4747760628552878362416000 := by decide +kernel
theorem valueTagged321_13 : bTagged13 host321 tags321_4 tags321_5 tags321_6 = 0 := by decide +kernel
theorem valueTagged321_14 : bTagged14 host321 tags321_4 tags321_5 tags321_6 = -198041884730022630175200 := by decide +kernel
theorem valueTagged321_15 : bTagged15 host321 tags321_4 tags321_5 tags321_6 = -1533378384364674628425600 := by decide +kernel
theorem valueTagged321_16 : bTagged16 host321 tags321_4 tags321_5 tags321_6 = 0 := by decide +kernel
theorem valueTagged321_17 : bTagged17 host321 tags321_4 tags321_5 tags321_6 = -155543454674113572395520 := by decide +kernel
theorem valueTagged321_18 : bTagged18 host321 tags321_4 tags321_5 tags321_6 = 71076670781017279459680 := by decide +kernel
theorem valueTagged321_19 : bTagged19 host321 tags321_4 tags321_5 tags321_6 = -762422458566880820458560 := by decide +kernel
end Erdos23Certificate103R1H8Core
