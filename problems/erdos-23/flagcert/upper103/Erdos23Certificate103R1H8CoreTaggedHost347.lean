import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags347_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (30, [0, 4, 1, 2]),
  (30, [0, 5, 1, 2]),
  (11, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (11, [1, 0, 3, 4]),
  (11, [1, 0, 3, 5]),
  (30, [0, 3, 1, 6]),
  (3, [1, 0, 3, 7]),
  (11, [1, 0, 4, 5]),
  (13, [0, 1, 4, 6]),
  (13, [1, 4, 7, 0]),
  (13, [0, 1, 5, 6]),
  (13, [1, 5, 7, 0]),
  (3, [0, 1, 6, 7]),
  (11, [2, 0, 3, 4]),
  (11, [2, 0, 3, 5]),
  (30, [0, 3, 2, 6]),
  (3, [2, 0, 3, 7]),
  (11, [2, 0, 4, 5]),
  (13, [0, 2, 4, 6]),
  (13, [2, 4, 7, 0]),
  (13, [0, 2, 5, 6]),
  (13, [2, 5, 7, 0]),
  (3, [0, 2, 6, 7]),
  (0, [0, 3, 4, 5]),
  (3, [6, 0, 3, 4]),
  (1, [4, 7, 0, 3]),
  (3, [6, 0, 3, 5]),
  (1, [5, 7, 0, 3]),
  (3, [6, 0, 3, 7]),
  (1, [0, 6, 4, 5]),
  (3, [7, 4, 5, 0]),
  (12, [0, 4, 7, 6]),
  (12, [0, 5, 7, 6]),
  (30, [1, 2, 3, 4]),
  (30, [1, 2, 3, 5]),
  (11, [3, 1, 2, 6]),
  (3, [3, 1, 2, 7]),
  (30, [1, 2, 4, 5]),
  (3, [4, 1, 2, 6]),
  (11, [4, 1, 2, 7]),
  (3, [5, 1, 2, 6]),
  (11, [5, 1, 2, 7]),
  (0, [1, 2, 6, 7]),
  (11, [1, 3, 4, 5]),
  (13, [1, 3, 6, 4]),
  (13, [1, 4, 7, 3]),
  (13, [1, 3, 6, 5]),
  (13, [1, 5, 7, 3]),
  (3, [3, 1, 6, 7]),
  (3, [1, 4, 5, 6]),
  (30, [1, 7, 4, 5]),
  (3, [4, 1, 7, 6]),
  (3, [5, 1, 7, 6]),
  (11, [2, 3, 4, 5]),
  (13, [2, 3, 6, 4]),
  (13, [2, 4, 7, 3]),
  (13, [2, 3, 6, 5]),
  (13, [2, 5, 7, 3]),
  (3, [3, 2, 6, 7]),
  (3, [2, 4, 5, 6]),
  (30, [2, 7, 4, 5]),
  (3, [4, 2, 7, 6]),
  (3, [5, 2, 7, 6]),
  (1, [3, 6, 4, 5]),
  (3, [7, 4, 5, 3]),
  (12, [3, 4, 7, 6]),
  (12, [3, 5, 7, 6]),
  (3, [7, 4, 5, 6])
]
theorem tagsOK347_4 : checkFootprintTags host347 4 tags347_4 = true := by decide +kernel
theorem tagLabelsOK347_4 : checkTagLabels models4 tags347_4 = true := by decide +kernel

def tags347_5 : List (RootTag 8) := [
  (222, [1, 2, 0, 3, 4]),
  (222, [1, 2, 0, 3, 5]),
  (222, [0, 3, 1, 2, 6]),
  (30, [0, 3, 1, 2, 7]),
  (222, [1, 2, 0, 4, 5]),
  (94, [0, 4, 1, 2, 6]),
  (94, [4, 0, 1, 2, 7]),
  (94, [0, 5, 1, 2, 6]),
  (94, [5, 0, 1, 2, 7]),
  (11, [0, 1, 2, 6, 7]),
  (75, [1, 0, 3, 4, 5]),
  (94, [1, 6, 0, 3, 4]),
  (77, [1, 4, 7, 0, 3]),
  (94, [1, 6, 0, 3, 5]),
  (77, [1, 5, 7, 0, 3]),
  (30, [0, 3, 1, 6, 7]),
  (77, [1, 0, 6, 4, 5]),
  (94, [1, 7, 4, 5, 0]),
  (86, [0, 4, 1, 7, 6]),
  (86, [0, 5, 1, 7, 6]),
  (75, [2, 0, 3, 4, 5]),
  (94, [2, 6, 0, 3, 4]),
  (77, [2, 4, 7, 0, 3]),
  (94, [2, 6, 0, 3, 5]),
  (77, [2, 5, 7, 0, 3]),
  (30, [0, 3, 2, 6, 7]),
  (77, [2, 0, 6, 4, 5]),
  (94, [2, 7, 4, 5, 0]),
  (86, [0, 4, 2, 7, 6]),
  (86, [0, 5, 2, 7, 6]),
  (3, [6, 0, 3, 4, 5]),
  (3, [7, 4, 5, 0, 3]),
  (76, [6, 4, 7, 0, 3]),
  (76, [6, 5, 7, 0, 3]),
  (76, [7, 0, 6, 4, 5]),
  (222, [1, 2, 3, 4, 5]),
  (94, [3, 4, 1, 2, 6]),
  (94, [4, 3, 1, 2, 7]),
  (94, [3, 5, 1, 2, 6]),
  (94, [5, 3, 1, 2, 7]),
  (11, [3, 1, 2, 6, 7]),
  (30, [1, 2, 4, 5, 6]),
  (222, [4, 5, 1, 2, 7]),
  (11, [4, 1, 2, 7, 6]),
  (11, [5, 1, 2, 7, 6]),
  (77, [1, 3, 6, 4, 5]),
  (94, [1, 7, 4, 5, 3]),
  (86, [3, 4, 1, 7, 6]),
  (86, [3, 5, 1, 7, 6]),
  (30, [1, 7, 4, 5, 6]),
  (77, [2, 3, 6, 4, 5]),
  (94, [2, 7, 4, 5, 3]),
  (86, [3, 4, 2, 7, 6]),
  (86, [3, 5, 2, 7, 6]),
  (30, [2, 7, 4, 5, 6]),
  (76, [7, 3, 6, 4, 5])
]
theorem tagsOK347_5 : checkFootprintTags host347 5 tags347_5 = true := by decide +kernel
theorem tagLabelsOK347_5 : checkTagLabels models5 tags347_5 = true := by decide +kernel

def tags347_6 : List (RootTag 8) := [
  (3294, [1, 2, 0, 3, 4, 5]),
  (3576, [0, 3, 4, 1, 2, 6]),
  (3302, [1, 2, 4, 7, 0, 3]),
  (3576, [0, 3, 5, 1, 2, 6]),
  (3302, [1, 2, 5, 7, 0, 3]),
  (222, [0, 3, 1, 2, 6, 7]),
  (3302, [1, 2, 0, 6, 4, 5]),
  (3576, [1, 2, 7, 4, 5, 0]),
  (1182, [0, 4, 1, 2, 7, 6]),
  (1182, [0, 5, 1, 2, 7, 6]),
  (1118, [1, 6, 0, 3, 4, 5]),
  (1118, [1, 7, 4, 5, 0, 3]),
  (3298, [1, 6, 4, 7, 0, 3]),
  (3298, [1, 6, 5, 7, 0, 3]),
  (3298, [1, 7, 0, 6, 4, 5]),
  (1118, [2, 6, 0, 3, 4, 5]),
  (1118, [2, 7, 4, 5, 0, 3]),
  (3298, [2, 6, 4, 7, 0, 3]),
  (3298, [2, 6, 5, 7, 0, 3]),
  (3298, [2, 7, 0, 6, 4, 5]),
  (1108, [6, 7, 4, 5, 0, 3]),
  (3302, [1, 2, 3, 6, 4, 5]),
  (3576, [1, 2, 7, 4, 5, 3]),
  (1182, [3, 4, 1, 2, 7, 6]),
  (1182, [3, 5, 1, 2, 7, 6]),
  (222, [4, 5, 1, 2, 7, 6]),
  (3298, [1, 7, 3, 6, 4, 5]),
  (3298, [2, 7, 3, 6, 4, 5])
]
theorem tagsOK347_6 : checkFootprintTags host347 6 tags347_6 = true := by decide +kernel
theorem tagLabelsOK347_6 : checkTagLabels models6 tags347_6 = true := by decide +kernel

theorem valueTagged347_0 : bTagged0 host347 tags347_4 tags347_5 tags347_6 = 2526547993344000000000000 := by decide +kernel
theorem valueTagged347_1 : bTagged1 host347 tags347_4 tags347_5 tags347_6 = 0 := by decide +kernel
theorem valueTagged347_2 : bTagged2 host347 tags347_4 tags347_5 tags347_6 = -615745142976000000000000 := by decide +kernel
theorem valueTagged347_3 : bTagged3 host347 tags347_4 tags347_5 tags347_6 = -2490489850525096454888640 := by decide +kernel
theorem valueTagged347_4 : bTagged4 host347 tags347_4 tags347_5 tags347_6 = 0 := by decide +kernel
theorem valueTagged347_5 : bTagged5 host347 tags347_4 tags347_5 tags347_6 = 0 := by decide +kernel
theorem valueTagged347_6 : bTagged6 host347 tags347_4 tags347_5 tags347_6 = 0 := by decide +kernel
theorem valueTagged347_7 : bTagged7 host347 tags347_4 tags347_5 tags347_6 = 0 := by decide +kernel
theorem valueTagged347_8 : bTagged8 host347 tags347_4 tags347_5 tags347_6 = 3856350839902733995084800 := by decide +kernel
theorem valueTagged347_9 : bTagged9 host347 tags347_4 tags347_5 tags347_6 = -5600646105405296539161600 := by decide +kernel
theorem valueTagged347_10 : bTagged10 host347 tags347_4 tags347_5 tags347_6 = -2317153415038243709875200 := by decide +kernel
theorem valueTagged347_11 : bTagged11 host347 tags347_4 tags347_5 tags347_6 = 0 := by decide +kernel
theorem valueTagged347_12 : bTagged12 host347 tags347_4 tags347_5 tags347_6 = 1754498793183408466329600 := by decide +kernel
theorem valueTagged347_13 : bTagged13 host347 tags347_4 tags347_5 tags347_6 = -904646569536000000000000 := by decide +kernel
theorem valueTagged347_14 : bTagged14 host347 tags347_4 tags347_5 tags347_6 = 3180066226466794104614400 := by decide +kernel
theorem valueTagged347_15 : bTagged15 host347 tags347_4 tags347_5 tags347_6 = 0 := by decide +kernel
theorem valueTagged347_16 : bTagged16 host347 tags347_4 tags347_5 tags347_6 = 0 := by decide +kernel
theorem valueTagged347_17 : bTagged17 host347 tags347_4 tags347_5 tags347_6 = -1745888074896472282552320 := by decide +kernel
theorem valueTagged347_18 : bTagged18 host347 tags347_4 tags347_5 tags347_6 = 2656933615519324056871680 := by decide +kernel
theorem valueTagged347_19 : bTagged19 host347 tags347_4 tags347_5 tags347_6 = -358099615019836654648320 := by decide +kernel
end Erdos23Certificate103R1H8Core
