import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags67_4 : List (RootTag 8) := [
  (11, [0, 1, 2, 3]),
  (13, [0, 1, 4, 2]),
  (3, [0, 1, 2, 5]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (13, [0, 1, 4, 3]),
  (3, [0, 1, 3, 5]),
  (3, [0, 1, 3, 6]),
  (3, [0, 1, 3, 7]),
  (13, [1, 4, 5, 0]),
  (13, [1, 4, 6, 0]),
  (3, [1, 0, 4, 7]),
  (1, [0, 1, 5, 6]),
  (1, [0, 1, 5, 7]),
  (1, [0, 1, 6, 7]),
  (3, [0, 2, 3, 4]),
  (3, [0, 2, 3, 5]),
  (3, [0, 2, 3, 6]),
  (3, [0, 2, 3, 7]),
  (12, [0, 4, 5, 2]),
  (12, [0, 4, 6, 2]),
  (1, [0, 2, 4, 7]),
  (1, [0, 2, 5, 6]),
  (1, [0, 2, 5, 7]),
  (1, [0, 2, 6, 7]),
  (12, [0, 4, 5, 3]),
  (12, [0, 4, 6, 3]),
  (1, [0, 3, 4, 7]),
  (1, [0, 3, 5, 6]),
  (1, [0, 3, 5, 7]),
  (1, [0, 3, 6, 7]),
  (3, [4, 5, 6, 0]),
  (1, [4, 5, 0, 7]),
  (1, [4, 6, 0, 7]),
  (0, [0, 5, 6, 7]),
  (1, [1, 4, 2, 3]),
  (0, [1, 2, 3, 5]),
  (0, [1, 2, 3, 6]),
  (0, [1, 2, 3, 7]),
  (3, [4, 1, 5, 2]),
  (3, [4, 1, 6, 2]),
  (1, [1, 4, 2, 7]),
  (0, [1, 2, 5, 6]),
  (0, [1, 2, 5, 7]),
  (0, [1, 2, 6, 7]),
  (3, [4, 1, 5, 3]),
  (3, [4, 1, 6, 3]),
  (1, [1, 4, 3, 7]),
  (0, [1, 3, 5, 6]),
  (0, [1, 3, 5, 7]),
  (0, [1, 3, 6, 7]),
  (11, [4, 1, 5, 6]),
  (3, [4, 1, 5, 7]),
  (3, [4, 1, 6, 7]),
  (0, [1, 5, 6, 7]),
  (1, [4, 5, 2, 3]),
  (1, [4, 6, 2, 3]),
  (0, [2, 3, 4, 7]),
  (0, [2, 3, 5, 6]),
  (0, [2, 3, 5, 7]),
  (0, [2, 3, 6, 7]),
  (3, [4, 5, 6, 2]),
  (1, [4, 5, 2, 7]),
  (1, [4, 6, 2, 7]),
  (0, [2, 5, 6, 7]),
  (3, [4, 5, 6, 3]),
  (1, [4, 5, 3, 7]),
  (1, [4, 6, 3, 7]),
  (0, [3, 5, 6, 7]),
  (3, [4, 5, 6, 7])
]
theorem tagsOK67_4 : checkFootprintTags host67 4 tags67_4 = true := by decide +kernel
theorem tagLabelsOK67_4 : checkTagLabels models4 tags67_4 = true := by decide +kernel

def tags67_5 : List (RootTag 8) := [
  (77, [0, 1, 4, 2, 3]),
  (11, [0, 1, 2, 3, 5]),
  (11, [0, 1, 2, 3, 6]),
  (11, [0, 1, 2, 3, 7]),
  (86, [0, 4, 1, 5, 2]),
  (86, [0, 4, 1, 6, 2]),
  (13, [0, 1, 4, 2, 7]),
  (3, [0, 1, 2, 5, 6]),
  (3, [0, 1, 2, 5, 7]),
  (3, [0, 1, 2, 6, 7]),
  (86, [0, 4, 1, 5, 3]),
  (86, [0, 4, 1, 6, 3]),
  (13, [0, 1, 4, 3, 7]),
  (3, [0, 1, 3, 5, 6]),
  (3, [0, 1, 3, 5, 7]),
  (3, [0, 1, 3, 6, 7]),
  (77, [4, 1, 0, 5, 6]),
  (13, [1, 4, 5, 0, 7]),
  (13, [1, 4, 6, 0, 7]),
  (1, [0, 1, 5, 6, 7]),
  (76, [0, 4, 5, 2, 3]),
  (76, [0, 4, 6, 2, 3]),
  (3, [0, 2, 3, 4, 7]),
  (3, [0, 2, 3, 5, 6]),
  (3, [0, 2, 3, 5, 7]),
  (3, [0, 2, 3, 6, 7]),
  (76, [4, 0, 2, 5, 6]),
  (12, [0, 4, 5, 2, 7]),
  (12, [0, 4, 6, 2, 7]),
  (1, [0, 2, 5, 6, 7]),
  (76, [4, 0, 3, 5, 6]),
  (12, [0, 4, 5, 3, 7]),
  (12, [0, 4, 6, 3, 7]),
  (1, [0, 3, 5, 6, 7]),
  (3, [4, 5, 6, 0, 7]),
  (3, [4, 1, 5, 2, 3]),
  (3, [4, 1, 6, 2, 3]),
  (1, [1, 4, 2, 3, 7]),
  (0, [1, 2, 3, 5, 6]),
  (0, [1, 2, 3, 5, 7]),
  (0, [1, 2, 3, 6, 7]),
  (11, [4, 1, 5, 6, 2]),
  (3, [4, 1, 5, 2, 7]),
  (3, [4, 1, 6, 2, 7]),
  (0, [1, 2, 5, 6, 7]),
  (11, [4, 1, 5, 6, 3]),
  (3, [4, 1, 5, 3, 7]),
  (3, [4, 1, 6, 3, 7]),
  (0, [1, 3, 5, 6, 7]),
  (11, [4, 1, 5, 6, 7]),
  (3, [4, 5, 6, 2, 3]),
  (1, [4, 5, 2, 3, 7]),
  (1, [4, 6, 2, 3, 7]),
  (0, [2, 3, 5, 6, 7]),
  (3, [4, 5, 6, 2, 7]),
  (3, [4, 5, 6, 3, 7])
]
theorem tagsOK67_5 : checkFootprintTags host67 5 tags67_5 = true := by decide +kernel
theorem tagLabelsOK67_5 : checkTagLabels models5 tags67_5 = true := by decide +kernel

def tags67_6 : List (RootTag 8) := [
  (1110, [0, 4, 1, 5, 2, 3]),
  (1110, [0, 4, 1, 6, 2, 3]),
  (77, [0, 1, 4, 2, 3, 7]),
  (11, [0, 1, 2, 3, 5, 6]),
  (11, [0, 1, 2, 3, 5, 7]),
  (11, [0, 1, 2, 3, 6, 7]),
  (1110, [4, 0, 1, 2, 5, 6]),
  (86, [0, 4, 1, 5, 2, 7]),
  (86, [0, 4, 1, 6, 2, 7]),
  (3, [0, 1, 2, 5, 6, 7]),
  (1110, [4, 0, 1, 3, 5, 6]),
  (86, [0, 4, 1, 5, 3, 7]),
  (86, [0, 4, 1, 6, 3, 7]),
  (3, [0, 1, 3, 5, 6, 7]),
  (77, [4, 1, 0, 5, 6, 7]),
  (1108, [0, 4, 5, 6, 2, 3]),
  (76, [0, 4, 5, 2, 3, 7]),
  (76, [0, 4, 6, 2, 3, 7]),
  (3, [0, 2, 3, 5, 6, 7]),
  (76, [4, 0, 2, 5, 6, 7]),
  (76, [4, 0, 3, 5, 6, 7]),
  (11, [4, 1, 5, 6, 2, 3]),
  (3, [4, 1, 5, 2, 3, 7]),
  (3, [4, 1, 6, 2, 3, 7]),
  (0, [1, 2, 3, 5, 6, 7]),
  (11, [4, 1, 5, 6, 2, 7]),
  (11, [4, 1, 5, 6, 3, 7]),
  (3, [4, 5, 6, 2, 3, 7])
]
theorem tagsOK67_6 : checkFootprintTags host67 6 tags67_6 = true := by decide +kernel
theorem tagLabelsOK67_6 : checkTagLabels models6 tags67_6 = true := by decide +kernel

theorem valueTagged67_0 : bTagged0 host67 tags67_4 tags67_5 tags67_6 = -18410320991923200000000000 := by decide +kernel
theorem valueTagged67_2 : bTagged2 host67 tags67_4 tags67_5 tags67_6 = 889701169536000000000000 := by decide +kernel
theorem valueTagged67_3 : bTagged3 host67 tags67_4 tags67_5 tags67_6 = 0 := by decide +kernel
theorem valueTagged67_5 : bTagged5 host67 tags67_4 tags67_5 tags67_6 = -1589624710614715101696000 := by decide +kernel
theorem valueTagged67_6 : bTagged6 host67 tags67_4 tags67_5 tags67_6 = 7903442511768553864358400 := by decide +kernel
theorem valueTagged67_7 : bTagged7 host67 tags67_4 tags67_5 tags67_6 = 10684082106021972549888000 := by decide +kernel
theorem valueTagged67_8 : bTagged8 host67 tags67_4 tags67_5 tags67_6 = -6988567956192079165555200 := by decide +kernel
theorem valueTagged67_9 : bTagged9 host67 tags67_4 tags67_5 tags67_6 = 0 := by decide +kernel
theorem valueTagged67_10 : bTagged10 host67 tags67_4 tags67_5 tags67_6 = 0 := by decide +kernel
theorem valueTagged67_11 : bTagged11 host67 tags67_4 tags67_5 tags67_6 = 0 := by decide +kernel
theorem valueTagged67_12 : bTagged12 host67 tags67_4 tags67_5 tags67_6 = 0 := by decide +kernel
theorem valueTagged67_13 : bTagged13 host67 tags67_4 tags67_5 tags67_6 = 0 := by decide +kernel
theorem valueTagged67_14 : bTagged14 host67 tags67_4 tags67_5 tags67_6 = 0 := by decide +kernel
theorem valueTagged67_15 : bTagged15 host67 tags67_4 tags67_5 tags67_6 = 0 := by decide +kernel
theorem valueTagged67_16 : bTagged16 host67 tags67_4 tags67_5 tags67_6 = -1891894119061235548723200 := by decide +kernel
theorem valueTagged67_17 : bTagged17 host67 tags67_4 tags67_5 tags67_6 = 1762778952806445484375680 := by decide +kernel
theorem valueTagged67_18 : bTagged18 host67 tags67_4 tags67_5 tags67_6 = 2808979049598268488387840 := by decide +kernel
theorem valueTagged67_19 : bTagged19 host67 tags67_4 tags67_5 tags67_6 = 5931066511393411681044480 := by decide +kernel
end Erdos23Certificate103R1H8Core
