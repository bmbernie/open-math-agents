import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags281_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (13, [0, 1, 5, 2]),
  (30, [0, 6, 1, 2]),
  (3, [0, 1, 2, 7]),
  (13, [0, 1, 3, 4]),
  (11, [1, 0, 3, 5]),
  (11, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (30, [0, 5, 1, 4]),
  (13, [0, 1, 6, 4]),
  (13, [0, 4, 7, 1]),
  (11, [1, 0, 5, 6]),
  (3, [1, 0, 5, 7]),
  (3, [1, 0, 6, 7]),
  (13, [0, 2, 3, 4]),
  (3, [2, 0, 3, 5]),
  (11, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (13, [0, 4, 5, 2]),
  (13, [0, 2, 6, 4]),
  (13, [0, 4, 7, 2]),
  (3, [2, 0, 6, 5]),
  (1, [0, 2, 5, 7]),
  (3, [2, 0, 6, 7]),
  (3, [4, 0, 5, 3]),
  (1, [0, 4, 3, 6]),
  (3, [4, 0, 7, 3]),
  (0, [0, 3, 5, 6]),
  (0, [0, 3, 5, 7]),
  (0, [0, 3, 6, 7]),
  (3, [4, 0, 5, 6]),
  (11, [4, 0, 5, 7]),
  (3, [4, 0, 7, 6]),
  (0, [0, 5, 6, 7]),
  (3, [3, 1, 2, 4]),
  (13, [1, 3, 2, 5]),
  (30, [1, 2, 3, 6]),
  (3, [3, 1, 2, 7]),
  (3, [5, 1, 4, 2]),
  (3, [6, 1, 2, 4]),
  (1, [4, 7, 1, 2]),
  (13, [1, 6, 2, 5]),
  (1, [1, 5, 2, 7]),
  (3, [6, 1, 2, 7]),
  (13, [1, 5, 4, 3]),
  (3, [1, 3, 6, 4]),
  (12, [1, 4, 7, 3]),
  (11, [1, 3, 5, 6]),
  (3, [1, 3, 5, 7]),
  (3, [1, 3, 6, 7]),
  (13, [1, 5, 4, 6]),
  (13, [4, 5, 1, 7]),
  (12, [1, 4, 7, 6]),
  (3, [1, 5, 6, 7]),
  (12, [2, 4, 5, 3]),
  (3, [2, 3, 6, 4]),
  (12, [2, 4, 7, 3]),
  (3, [2, 3, 6, 5]),
  (1, [2, 3, 5, 7]),
  (3, [2, 3, 6, 7]),
  (12, [2, 4, 5, 6]),
  (3, [4, 5, 7, 2]),
  (12, [2, 4, 7, 6]),
  (1, [2, 6, 5, 7]),
  (1, [4, 5, 3, 6]),
  (3, [4, 5, 7, 3]),
  (1, [4, 7, 3, 6]),
  (0, [3, 5, 6, 7]),
  (3, [4, 5, 7, 6])
]
theorem tagsOK281_4 : checkFootprintTags host281 4 tags281_4 = true := by decide +kernel
theorem tagLabelsOK281_4 : checkTagLabels models4 tags281_4 = true := by decide +kernel

def tags281_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [1, 2, 0, 3, 5]),
  (222, [1, 2, 0, 3, 6]),
  (30, [0, 3, 1, 2, 7]),
  (94, [0, 5, 1, 4, 2]),
  (94, [0, 6, 1, 2, 4]),
  (77, [0, 4, 7, 1, 2]),
  (94, [1, 2, 0, 6, 5]),
  (13, [0, 1, 5, 2, 7]),
  (30, [0, 6, 1, 2, 7]),
  (94, [1, 4, 0, 5, 3]),
  (77, [1, 0, 4, 3, 6]),
  (86, [1, 4, 0, 7, 3]),
  (75, [1, 0, 3, 5, 6]),
  (11, [1, 0, 3, 5, 7]),
  (11, [1, 0, 3, 6, 7]),
  (94, [1, 4, 0, 5, 6]),
  (94, [4, 1, 0, 5, 7]),
  (86, [1, 4, 0, 7, 6]),
  (11, [1, 0, 5, 6, 7]),
  (86, [2, 4, 0, 5, 3]),
  (77, [2, 0, 4, 3, 6]),
  (86, [2, 4, 0, 7, 3]),
  (11, [2, 0, 3, 6, 5]),
  (3, [2, 0, 3, 5, 7]),
  (11, [2, 0, 3, 6, 7]),
  (86, [2, 4, 0, 5, 6]),
  (77, [4, 0, 2, 5, 7]),
  (86, [2, 4, 0, 7, 6]),
  (3, [2, 0, 6, 5, 7]),
  (3, [4, 0, 5, 3, 6]),
  (11, [4, 0, 5, 7, 3]),
  (3, [4, 0, 7, 3, 6]),
  (0, [0, 3, 5, 6, 7]),
  (11, [4, 0, 5, 7, 6]),
  (86, [3, 5, 1, 4, 2]),
  (30, [1, 2, 3, 6, 4]),
  (76, [3, 4, 7, 1, 2]),
  (94, [1, 2, 3, 6, 5]),
  (13, [1, 3, 2, 5, 7]),
  (30, [1, 2, 3, 6, 7]),
  (86, [5, 6, 1, 2, 4]),
  (13, [4, 5, 1, 7, 2]),
  (76, [6, 4, 7, 1, 2]),
  (13, [1, 6, 2, 5, 7]),
  (77, [1, 5, 4, 3, 6]),
  (86, [1, 4, 5, 7, 3]),
  (76, [1, 4, 7, 3, 6]),
  (11, [1, 3, 5, 6, 7]),
  (86, [1, 4, 5, 7, 6]),
  (76, [2, 4, 5, 3, 6]),
  (76, [4, 2, 3, 5, 7]),
  (76, [2, 4, 7, 3, 6]),
  (3, [2, 3, 6, 5, 7]),
  (76, [4, 2, 6, 5, 7]),
  (3, [4, 5, 7, 3, 6])
]
theorem tagsOK281_5 : checkFootprintTags host281 5 tags281_5 = true := by decide +kernel
theorem tagLabelsOK281_5 : checkTagLabels models5 tags281_5 = true := by decide +kernel

def tags281_6 : List (RootTag 8) := [
  (3448, [0, 3, 5, 1, 4, 2]),
  (3302, [1, 2, 0, 4, 3, 6]),
  (3298, [0, 3, 4, 7, 1, 2]),
  (1246, [1, 2, 0, 3, 6, 5]),
  (94, [1, 2, 0, 3, 5, 7]),
  (222, [1, 2, 0, 3, 6, 7]),
  (3448, [0, 5, 6, 1, 2, 4]),
  (1197, [0, 4, 5, 1, 7, 2]),
  (3298, [0, 6, 4, 7, 1, 2]),
  (94, [1, 2, 0, 6, 5, 7]),
  (1118, [1, 4, 0, 5, 3, 6]),
  (1182, [1, 4, 0, 5, 7, 3]),
  (1110, [1, 4, 0, 7, 3, 6]),
  (75, [1, 0, 3, 5, 6, 7]),
  (1182, [1, 4, 0, 5, 7, 6]),
  (1110, [2, 4, 0, 5, 3, 6]),
  (1110, [4, 2, 0, 3, 5, 7]),
  (1110, [2, 4, 0, 7, 3, 6]),
  (11, [2, 0, 3, 6, 5, 7]),
  (1110, [4, 2, 0, 6, 5, 7]),
  (11, [4, 0, 5, 7, 3, 6]),
  (3298, [1, 2, 5, 4, 3, 6]),
  (1196, [3, 4, 5, 1, 7, 2]),
  (3296, [1, 2, 4, 7, 3, 6]),
  (94, [1, 2, 3, 6, 5, 7]),
  (1196, [4, 6, 1, 5, 2, 7]),
  (1110, [1, 4, 5, 7, 3, 6]),
  (1108, [2, 4, 5, 7, 3, 6])
]
theorem tagsOK281_6 : checkFootprintTags host281 6 tags281_6 = true := by decide +kernel
theorem tagLabelsOK281_6 : checkTagLabels models6 tags281_6 = true := by decide +kernel

theorem valueTagged281_0 : bTagged0 host281 tags281_4 tags281_5 tags281_6 = 673452927936000000000000 := by decide +kernel
theorem valueTagged281_1 : bTagged1 host281 tags281_4 tags281_5 tags281_6 = 239826173952000000000000 := by decide +kernel
theorem valueTagged281_2 : bTagged2 host281 tags281_4 tags281_5 tags281_6 = -369013726368000000000000 := by decide +kernel
theorem valueTagged281_3 : bTagged3 host281 tags281_4 tags281_5 tags281_6 = -833067216370827908657760 := by decide +kernel
theorem valueTagged281_4 : bTagged4 host281 tags281_4 tags281_5 tags281_6 = 0 := by decide +kernel
theorem valueTagged281_5 : bTagged5 host281 tags281_4 tags281_5 tags281_6 = -1300865347827127787347200 := by decide +kernel
theorem valueTagged281_6 : bTagged6 host281 tags281_4 tags281_5 tags281_6 = 0 := by decide +kernel
theorem valueTagged281_7 : bTagged7 host281 tags281_4 tags281_5 tags281_6 = -5442697678577142174508800 := by decide +kernel
theorem valueTagged281_8 : bTagged8 host281 tags281_4 tags281_5 tags281_6 = 11730318425240714349364800 := by decide +kernel
theorem valueTagged281_9 : bTagged9 host281 tags281_4 tags281_5 tags281_6 = 642819317323338420422400 := by decide +kernel
theorem valueTagged281_10 : bTagged10 host281 tags281_4 tags281_5 tags281_6 = 6112990770217746128985600 := by decide +kernel
theorem valueTagged281_11 : bTagged11 host281 tags281_4 tags281_5 tags281_6 = 705600468061617301401600 := by decide +kernel
theorem valueTagged281_12 : bTagged12 host281 tags281_4 tags281_5 tags281_6 = -7104721760685628687526400 := by decide +kernel
theorem valueTagged281_13 : bTagged13 host281 tags281_4 tags281_5 tags281_6 = 0 := by decide +kernel
theorem valueTagged281_14 : bTagged14 host281 tags281_4 tags281_5 tags281_6 = -6873556988613883143628800 := by decide +kernel
theorem valueTagged281_15 : bTagged15 host281 tags281_4 tags281_5 tags281_6 = 0 := by decide +kernel
theorem valueTagged281_16 : bTagged16 host281 tags281_4 tags281_5 tags281_6 = 1240223716086839091763200 := by decide +kernel
theorem valueTagged281_17 : bTagged17 host281 tags281_4 tags281_5 tags281_6 = -59281544982719960017920 := by decide +kernel
theorem valueTagged281_18 : bTagged18 host281 tags281_4 tags281_5 tags281_6 = -650494575300576912334080 := by decide +kernel
theorem valueTagged281_19 : bTagged19 host281 tags281_4 tags281_5 tags281_6 = 1230186577958522960273280 := by decide +kernel
end Erdos23Certificate103R1H8Core
