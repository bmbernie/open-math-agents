import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags168_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (30, [0, 5, 1, 2]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (13, [1, 3, 4, 0]),
  (11, [1, 0, 3, 5]),
  (13, [1, 3, 6, 0]),
  (13, [1, 3, 7, 0]),
  (3, [1, 0, 5, 4]),
  (1, [0, 1, 4, 6]),
  (1, [0, 1, 4, 7]),
  (3, [1, 0, 5, 6]),
  (3, [1, 0, 5, 7]),
  (1, [0, 1, 6, 7]),
  (13, [2, 4, 3, 0]),
  (3, [2, 0, 5, 3]),
  (12, [0, 3, 6, 2]),
  (12, [0, 3, 7, 2]),
  (11, [2, 0, 4, 5]),
  (3, [2, 0, 4, 6]),
  (3, [2, 0, 4, 7]),
  (3, [2, 0, 5, 6]),
  (3, [2, 0, 5, 7]),
  (1, [0, 2, 6, 7]),
  (1, [3, 4, 0, 5]),
  (3, [3, 4, 6, 0]),
  (3, [3, 4, 7, 0]),
  (1, [3, 6, 0, 5]),
  (1, [3, 7, 0, 5]),
  (3, [3, 6, 7, 0]),
  (0, [0, 4, 5, 6]),
  (0, [0, 4, 5, 7]),
  (0, [0, 4, 6, 7]),
  (0, [0, 5, 6, 7]),
  (13, [3, 4, 2, 1]),
  (13, [1, 5, 2, 3]),
  (3, [3, 1, 6, 2]),
  (3, [3, 1, 7, 2]),
  (13, [2, 5, 1, 4]),
  (1, [2, 4, 1, 6]),
  (1, [2, 4, 1, 7]),
  (3, [5, 1, 2, 6]),
  (3, [5, 1, 2, 7]),
  (0, [1, 2, 6, 7]),
  (13, [1, 3, 4, 5]),
  (11, [3, 1, 4, 6]),
  (11, [3, 1, 4, 7]),
  (13, [1, 3, 6, 5]),
  (13, [1, 3, 7, 5]),
  (11, [3, 1, 6, 7]),
  (1, [1, 5, 4, 6]),
  (1, [1, 5, 4, 7]),
  (0, [1, 4, 6, 7]),
  (1, [1, 5, 6, 7]),
  (13, [2, 4, 3, 5]),
  (13, [3, 4, 2, 6]),
  (13, [3, 4, 2, 7]),
  (12, [2, 3, 6, 5]),
  (12, [2, 3, 7, 5]),
  (3, [3, 6, 7, 2]),
  (3, [2, 4, 5, 6]),
  (3, [2, 4, 5, 7]),
  (1, [2, 4, 6, 7]),
  (1, [2, 5, 6, 7]),
  (3, [3, 4, 6, 5]),
  (3, [3, 4, 7, 5]),
  (11, [3, 4, 6, 7]),
  (3, [3, 6, 7, 5]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK168_4 : checkFootprintTags host168 4 tags168_4 = true := by decide +kernel
theorem tagLabelsOK168_4 : checkTagLabels models4 tags168_4 = true := by decide +kernel

def tags168_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (94, [1, 2, 0, 5, 3]),
  (86, [0, 3, 1, 6, 2]),
  (86, [0, 3, 1, 7, 2]),
  (94, [2, 1, 0, 5, 4]),
  (13, [0, 2, 4, 1, 6]),
  (13, [0, 2, 4, 1, 7]),
  (30, [0, 5, 1, 2, 6]),
  (30, [0, 5, 1, 2, 7]),
  (3, [0, 1, 2, 6, 7]),
  (77, [1, 3, 4, 0, 5]),
  (77, [3, 1, 0, 4, 6]),
  (77, [3, 1, 0, 4, 7]),
  (77, [1, 3, 6, 0, 5]),
  (77, [1, 3, 7, 0, 5]),
  (77, [3, 1, 0, 6, 7]),
  (3, [1, 0, 5, 4, 6]),
  (3, [1, 0, 5, 4, 7]),
  (1, [0, 1, 4, 6, 7]),
  (3, [1, 0, 5, 6, 7]),
  (77, [2, 4, 3, 0, 5]),
  (86, [2, 3, 4, 6, 0]),
  (86, [2, 3, 4, 7, 0]),
  (76, [2, 3, 6, 0, 5]),
  (76, [2, 3, 7, 0, 5]),
  (76, [3, 0, 2, 6, 7]),
  (11, [2, 0, 4, 5, 6]),
  (11, [2, 0, 4, 5, 7]),
  (3, [2, 0, 4, 6, 7]),
  (3, [2, 0, 5, 6, 7]),
  (3, [3, 4, 6, 0, 5]),
  (3, [3, 4, 7, 0, 5]),
  (11, [3, 4, 6, 7, 0]),
  (3, [3, 6, 7, 0, 5]),
  (0, [0, 4, 5, 6, 7]),
  (236, [1, 2, 4, 3, 5]),
  (77, [3, 4, 2, 1, 6]),
  (77, [3, 4, 2, 1, 7]),
  (86, [3, 5, 1, 2, 6]),
  (86, [3, 5, 1, 2, 7]),
  (11, [3, 1, 6, 7, 2]),
  (13, [2, 5, 1, 4, 6]),
  (13, [2, 5, 1, 4, 7]),
  (1, [2, 4, 1, 6, 7]),
  (3, [5, 1, 2, 6, 7]),
  (77, [3, 1, 5, 4, 6]),
  (77, [3, 1, 5, 4, 7]),
  (75, [3, 1, 4, 6, 7]),
  (77, [3, 1, 5, 6, 7]),
  (1, [1, 5, 4, 6, 7]),
  (86, [2, 3, 4, 6, 5]),
  (86, [2, 3, 4, 7, 5]),
  (77, [3, 4, 2, 6, 7]),
  (76, [3, 2, 5, 6, 7]),
  (3, [2, 4, 5, 6, 7]),
  (11, [3, 4, 6, 7, 5])
]
theorem tagsOK168_5 : checkFootprintTags host168 5 tags168_5 = true := by decide +kernel
theorem tagLabelsOK168_5 : checkTagLabels models5 tags168_5 = true := by decide +kernel

def tags168_6 : List (RootTag 8) := [
  (3308, [1, 2, 4, 3, 0, 5]),
  (1260, [3, 0, 2, 4, 1, 6]),
  (1260, [3, 0, 2, 4, 1, 7]),
  (3298, [1, 2, 3, 6, 0, 5]),
  (3298, [1, 2, 3, 7, 0, 5]),
  (1110, [3, 0, 1, 2, 6, 7]),
  (94, [2, 1, 0, 5, 4, 6]),
  (94, [2, 1, 0, 5, 4, 7]),
  (13, [0, 2, 4, 1, 6, 7]),
  (30, [0, 5, 1, 2, 6, 7]),
  (1109, [1, 3, 4, 6, 0, 5]),
  (1109, [1, 3, 4, 7, 0, 5]),
  (1101, [3, 1, 0, 4, 6, 7]),
  (1109, [1, 3, 6, 7, 0, 5]),
  (3, [1, 0, 5, 4, 6, 7]),
  (1110, [2, 3, 4, 6, 0, 5]),
  (1110, [2, 3, 4, 7, 0, 5]),
  (1110, [3, 2, 4, 0, 6, 7]),
  (1108, [2, 3, 6, 7, 0, 5]),
  (11, [2, 0, 4, 5, 6, 7]),
  (11, [3, 4, 6, 7, 0, 5]),
  (1260, [3, 2, 5, 1, 4, 6]),
  (1260, [3, 2, 5, 1, 4, 7]),
  (1101, [3, 4, 2, 1, 6, 7]),
  (1110, [3, 5, 1, 2, 6, 7]),
  (13, [2, 5, 1, 4, 6, 7]),
  (1101, [3, 1, 5, 4, 6, 7]),
  (1110, [3, 2, 4, 5, 6, 7])
]
theorem tagsOK168_6 : checkFootprintTags host168 6 tags168_6 = true := by decide +kernel
theorem tagLabelsOK168_6 : checkTagLabels models6 tags168_6 = true := by decide +kernel

theorem valueTagged168_0 : bTagged0 host168 tags168_4 tags168_5 tags168_6 = -800523698803200000000000 := by decide +kernel
theorem valueTagged168_1 : bTagged1 host168 tags168_4 tags168_5 tags168_6 = -90209845248000000000000 := by decide +kernel
theorem valueTagged168_2 : bTagged2 host168 tags168_4 tags168_5 tags168_6 = 192609280032000000000000 := by decide +kernel
theorem valueTagged168_3 : bTagged3 host168 tags168_4 tags168_5 tags168_6 = 0 := by decide +kernel
theorem valueTagged168_4 : bTagged4 host168 tags168_4 tags168_5 tags168_6 = 0 := by decide +kernel
theorem valueTagged168_5 : bTagged5 host168 tags168_4 tags168_5 tags168_6 = 2765436031707423188582400 := by decide +kernel
theorem valueTagged168_6 : bTagged6 host168 tags168_4 tags168_5 tags168_6 = -10251710616318789875385600 := by decide +kernel
theorem valueTagged168_7 : bTagged7 host168 tags168_4 tags168_5 tags168_6 = 3747745712484185603788800 := by decide +kernel
theorem valueTagged168_8 : bTagged8 host168 tags168_4 tags168_5 tags168_6 = 904843478364155842608000 := by decide +kernel
theorem valueTagged168_9 : bTagged9 host168 tags168_4 tags168_5 tags168_6 = 0 := by decide +kernel
theorem valueTagged168_10 : bTagged10 host168 tags168_4 tags168_5 tags168_6 = 0 := by decide +kernel
theorem valueTagged168_11 : bTagged11 host168 tags168_4 tags168_5 tags168_6 = 3568572835302687352934400 := by decide +kernel
theorem valueTagged168_12 : bTagged12 host168 tags168_4 tags168_5 tags168_6 = -3192618853189905674745600 := by decide +kernel
theorem valueTagged168_13 : bTagged13 host168 tags168_4 tags168_5 tags168_6 = 1617213415982094701107200 := by decide +kernel
theorem valueTagged168_14 : bTagged14 host168 tags168_4 tags168_5 tags168_6 = 0 := by decide +kernel
theorem valueTagged168_15 : bTagged15 host168 tags168_4 tags168_5 tags168_6 = 534440756225198368051200 := by decide +kernel
theorem valueTagged168_16 : bTagged16 host168 tags168_4 tags168_5 tags168_6 = 1395585689442675298214400 := by decide +kernel
theorem valueTagged168_17 : bTagged17 host168 tags168_4 tags168_5 tags168_6 = 442761057134707958887680 := by decide +kernel
theorem valueTagged168_18 : bTagged18 host168 tags168_4 tags168_5 tags168_6 = 1036234917282363217912320 := by decide +kernel
theorem valueTagged168_19 : bTagged19 host168 tags168_4 tags168_5 tags168_6 = -1928562920318855341089600 := by decide +kernel
end Erdos23Certificate103R1H8Core
