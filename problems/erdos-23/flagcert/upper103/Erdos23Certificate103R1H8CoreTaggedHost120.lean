import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags120_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (11, [0, 1, 2, 5]),
  (11, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (13, [1, 3, 4, 0]),
  (13, [0, 1, 3, 5]),
  (13, [0, 1, 3, 6]),
  (3, [1, 0, 3, 7]),
  (3, [0, 1, 5, 4]),
  (3, [0, 1, 6, 4]),
  (1, [0, 1, 4, 7]),
  (11, [0, 1, 5, 6]),
  (13, [0, 5, 7, 1]),
  (3, [0, 1, 6, 7]),
  (13, [2, 4, 3, 0]),
  (3, [0, 2, 5, 3]),
  (3, [0, 2, 6, 3]),
  (1, [0, 2, 3, 7]),
  (13, [0, 2, 4, 5]),
  (13, [0, 2, 4, 6]),
  (3, [2, 0, 4, 7]),
  (11, [0, 2, 5, 6]),
  (13, [0, 5, 7, 2]),
  (3, [0, 2, 6, 7]),
  (12, [0, 3, 4, 5]),
  (12, [0, 3, 4, 6]),
  (1, [3, 4, 0, 7]),
  (3, [0, 5, 6, 3]),
  (3, [5, 0, 7, 3]),
  (1, [0, 6, 3, 7]),
  (3, [0, 5, 6, 4]),
  (3, [5, 0, 7, 4]),
  (1, [0, 6, 4, 7]),
  (13, [0, 5, 7, 6]),
  (13, [3, 4, 2, 1]),
  (1, [1, 3, 2, 5]),
  (1, [1, 3, 2, 6]),
  (1, [1, 3, 2, 7]),
  (1, [2, 4, 1, 5]),
  (1, [2, 4, 1, 6]),
  (1, [2, 4, 1, 7]),
  (0, [1, 2, 5, 6]),
  (1, [5, 7, 1, 2]),
  (0, [1, 2, 6, 7]),
  (3, [3, 1, 4, 5]),
  (3, [3, 1, 4, 6]),
  (3, [3, 1, 4, 7]),
  (1, [1, 3, 5, 6]),
  (12, [1, 5, 7, 3]),
  (1, [1, 3, 6, 7]),
  (0, [1, 4, 5, 6]),
  (1, [5, 7, 1, 4]),
  (0, [1, 4, 6, 7]),
  (1, [5, 7, 1, 6]),
  (3, [4, 2, 3, 5]),
  (3, [4, 2, 3, 6]),
  (3, [4, 2, 3, 7]),
  (0, [2, 3, 5, 6]),
  (1, [5, 7, 2, 3]),
  (0, [2, 3, 6, 7]),
  (1, [2, 4, 5, 6]),
  (12, [2, 5, 7, 4]),
  (1, [2, 4, 6, 7]),
  (1, [5, 7, 2, 6]),
  (1, [3, 4, 5, 6]),
  (12, [3, 5, 7, 4]),
  (1, [3, 4, 6, 7]),
  (1, [5, 7, 3, 6]),
  (1, [5, 7, 4, 6])
]
theorem tagsOK120_4 : checkFootprintTags host120 4 tags120_4 = true := by decide +kernel
theorem tagLabelsOK120_4 : checkTagLabels models4 tags120_4 = true := by decide +kernel

def tags120_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (77, [0, 1, 3, 2, 5]),
  (77, [0, 1, 3, 2, 6]),
  (13, [0, 1, 3, 2, 7]),
  (77, [0, 2, 4, 1, 5]),
  (77, [0, 2, 4, 1, 6]),
  (13, [0, 2, 4, 1, 7]),
  (75, [0, 1, 2, 5, 6]),
  (77, [0, 5, 7, 1, 2]),
  (11, [0, 1, 2, 6, 7]),
  (86, [0, 3, 1, 4, 5]),
  (86, [0, 3, 1, 4, 6]),
  (13, [1, 3, 4, 0, 7]),
  (77, [0, 1, 3, 5, 6]),
  (86, [1, 5, 0, 7, 3]),
  (13, [0, 1, 3, 6, 7]),
  (11, [0, 1, 5, 6, 4]),
  (13, [0, 5, 7, 1, 4]),
  (3, [0, 1, 6, 4, 7]),
  (77, [0, 5, 7, 1, 6]),
  (86, [0, 4, 2, 3, 5]),
  (86, [0, 4, 2, 3, 6]),
  (13, [2, 4, 3, 0, 7]),
  (11, [0, 2, 5, 6, 3]),
  (13, [0, 5, 7, 2, 3]),
  (3, [0, 2, 6, 3, 7]),
  (77, [0, 2, 4, 5, 6]),
  (86, [2, 5, 0, 7, 4]),
  (13, [0, 2, 4, 6, 7]),
  (77, [0, 5, 7, 2, 6]),
  (76, [0, 3, 4, 5, 6]),
  (76, [5, 3, 4, 0, 7]),
  (12, [0, 3, 4, 6, 7]),
  (13, [0, 5, 7, 6, 3]),
  (13, [0, 5, 7, 6, 4]),
  (13, [3, 4, 2, 1, 5]),
  (13, [3, 4, 2, 1, 6]),
  (13, [3, 4, 2, 1, 7]),
  (1, [1, 3, 2, 5, 6]),
  (12, [1, 5, 7, 3, 2]),
  (1, [1, 3, 2, 6, 7]),
  (1, [2, 4, 1, 5, 6]),
  (12, [2, 5, 7, 4, 1]),
  (1, [2, 4, 1, 6, 7]),
  (1, [5, 7, 1, 2, 6]),
  (3, [3, 1, 4, 5, 6]),
  (76, [3, 5, 7, 1, 4]),
  (3, [3, 1, 4, 6, 7]),
  (12, [1, 5, 7, 3, 6]),
  (1, [5, 7, 1, 4, 6]),
  (3, [4, 2, 3, 5, 6]),
  (76, [4, 5, 7, 2, 3]),
  (3, [4, 2, 3, 6, 7]),
  (1, [5, 7, 2, 3, 6]),
  (12, [2, 5, 7, 4, 6]),
  (12, [3, 5, 7, 4, 6])
]
theorem tagsOK120_5 : checkFootprintTags host120 5 tags120_5 = true := by decide +kernel
theorem tagLabelsOK120_5 : checkTagLabels models5 tags120_5 = true := by decide +kernel

def tags120_6 : List (RootTag 8) := [
  (1260, [0, 3, 4, 2, 1, 5]),
  (1260, [0, 3, 4, 2, 1, 6]),
  (236, [0, 3, 4, 2, 1, 7]),
  (1101, [0, 1, 3, 2, 5, 6]),
  (1187, [0, 1, 5, 7, 3, 2]),
  (77, [0, 1, 3, 2, 6, 7]),
  (1101, [0, 2, 4, 1, 5, 6]),
  (1187, [0, 2, 5, 7, 4, 1]),
  (77, [0, 2, 4, 1, 6, 7]),
  (1101, [0, 5, 7, 1, 2, 6]),
  (1110, [0, 3, 1, 4, 5, 6]),
  (1196, [3, 5, 0, 1, 7, 4]),
  (86, [0, 3, 1, 4, 6, 7]),
  (1187, [0, 1, 5, 7, 3, 6]),
  (77, [0, 5, 7, 1, 6, 4]),
  (1110, [0, 4, 2, 3, 5, 6]),
  (1196, [4, 5, 0, 2, 7, 3]),
  (86, [0, 4, 2, 3, 6, 7]),
  (77, [0, 5, 7, 2, 6, 3]),
  (1187, [0, 2, 5, 7, 4, 6]),
  (1185, [0, 5, 3, 4, 7, 6]),
  (13, [3, 4, 2, 1, 5, 6]),
  (1185, [3, 4, 5, 7, 2, 1]),
  (13, [3, 4, 2, 1, 6, 7]),
  (12, [1, 5, 7, 3, 2, 6]),
  (12, [2, 5, 7, 4, 1, 6]),
  (76, [3, 5, 7, 1, 4, 6]),
  (76, [4, 5, 7, 2, 3, 6])
]
theorem tagsOK120_6 : checkFootprintTags host120 6 tags120_6 = true := by decide +kernel
theorem tagLabelsOK120_6 : checkTagLabels models6 tags120_6 = true := by decide +kernel

theorem valueTagged120_0 : bTagged0 host120 tags120_4 tags120_5 tags120_6 = -4835383293427200000000000 := by decide +kernel
theorem valueTagged120_1 : bTagged1 host120 tags120_4 tags120_5 tags120_6 = 0 := by decide +kernel
theorem valueTagged120_2 : bTagged2 host120 tags120_4 tags120_5 tags120_6 = 531084866976000000000000 := by decide +kernel
theorem valueTagged120_3 : bTagged3 host120 tags120_4 tags120_5 tags120_6 = 0 := by decide +kernel
theorem valueTagged120_4 : bTagged4 host120 tags120_4 tags120_5 tags120_6 = 0 := by decide +kernel
theorem valueTagged120_5 : bTagged5 host120 tags120_4 tags120_5 tags120_6 = 0 := by decide +kernel
theorem valueTagged120_6 : bTagged6 host120 tags120_4 tags120_5 tags120_6 = 13543634050258829091091200 := by decide +kernel
theorem valueTagged120_7 : bTagged7 host120 tags120_4 tags120_5 tags120_6 = -2309588701968134398118400 := by decide +kernel
theorem valueTagged120_8 : bTagged8 host120 tags120_4 tags120_5 tags120_6 = 0 := by decide +kernel
theorem valueTagged120_9 : bTagged9 host120 tags120_4 tags120_5 tags120_6 = -11563751456825693734684800 := by decide +kernel
theorem valueTagged120_10 : bTagged10 host120 tags120_4 tags120_5 tags120_6 = 3173147307366732310579200 := by decide +kernel
theorem valueTagged120_11 : bTagged11 host120 tags120_4 tags120_5 tags120_6 = 1000627157341359309991680 := by decide +kernel
theorem valueTagged120_12 : bTagged12 host120 tags120_4 tags120_5 tags120_6 = 0 := by decide +kernel
theorem valueTagged120_13 : bTagged13 host120 tags120_4 tags120_5 tags120_6 = 0 := by decide +kernel
theorem valueTagged120_14 : bTagged14 host120 tags120_4 tags120_5 tags120_6 = 0 := by decide +kernel
theorem valueTagged120_15 : bTagged15 host120 tags120_4 tags120_5 tags120_6 = 5230982505426910671456000 := by decide +kernel
theorem valueTagged120_16 : bTagged16 host120 tags120_4 tags120_5 tags120_6 = -2155416153532009778073600 := by decide +kernel
theorem valueTagged120_17 : bTagged17 host120 tags120_4 tags120_5 tags120_6 = -820786127667343852236480 := by decide +kernel
theorem valueTagged120_18 : bTagged18 host120 tags120_4 tags120_5 tags120_6 = 163518095136833240872320 := by decide +kernel
theorem valueTagged120_19 : bTagged19 host120 tags120_4 tags120_5 tags120_6 = -2016348434680295610019200 := by decide +kernel
end Erdos23Certificate103R1H8Core
