import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags136_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (11, [0, 1, 2, 5]),
  (13, [0, 1, 6, 2]),
  (30, [0, 7, 1, 2]),
  (13, [1, 3, 4, 0]),
  (13, [0, 1, 3, 5]),
  (11, [1, 0, 3, 6]),
  (11, [1, 0, 3, 7]),
  (3, [0, 1, 5, 4]),
  (3, [1, 0, 6, 4]),
  (3, [1, 0, 7, 4]),
  (30, [0, 6, 1, 5]),
  (13, [0, 1, 7, 5]),
  (11, [1, 0, 6, 7]),
  (13, [2, 4, 3, 0]),
  (3, [0, 2, 5, 3]),
  (1, [0, 2, 3, 6]),
  (3, [2, 0, 7, 3]),
  (13, [0, 2, 4, 5]),
  (3, [2, 0, 4, 6]),
  (11, [2, 0, 4, 7]),
  (13, [0, 5, 6, 2]),
  (13, [0, 2, 7, 5]),
  (3, [2, 0, 7, 6]),
  (12, [0, 3, 4, 5]),
  (1, [3, 4, 0, 6]),
  (1, [3, 4, 0, 7]),
  (3, [5, 0, 6, 3]),
  (1, [0, 5, 3, 7]),
  (0, [0, 3, 6, 7]),
  (3, [5, 0, 6, 4]),
  (1, [0, 5, 4, 7]),
  (0, [0, 4, 6, 7]),
  (3, [5, 0, 6, 7]),
  (13, [3, 4, 2, 1]),
  (1, [1, 3, 2, 5]),
  (3, [1, 3, 6, 2]),
  (13, [1, 7, 2, 3]),
  (1, [2, 4, 1, 5]),
  (12, [1, 2, 4, 6]),
  (13, [2, 7, 1, 4]),
  (3, [6, 1, 5, 2]),
  (3, [7, 1, 2, 5]),
  (13, [1, 7, 2, 6]),
  (3, [3, 1, 4, 5]),
  (13, [1, 3, 4, 6]),
  (13, [1, 3, 4, 7]),
  (13, [1, 6, 5, 3]),
  (3, [1, 3, 7, 5]),
  (11, [1, 3, 6, 7]),
  (3, [6, 1, 5, 4]),
  (1, [1, 7, 4, 5]),
  (3, [1, 6, 7, 4]),
  (13, [1, 6, 5, 7]),
  (3, [4, 2, 3, 5]),
  (3, [4, 2, 3, 6]),
  (13, [2, 4, 3, 7]),
  (1, [5, 6, 2, 3]),
  (1, [2, 7, 3, 5]),
  (1, [2, 7, 3, 6]),
  (12, [2, 5, 6, 4]),
  (3, [2, 4, 7, 5]),
  (3, [2, 4, 7, 6]),
  (12, [2, 5, 6, 7]),
  (12, [3, 5, 6, 4]),
  (1, [3, 4, 5, 7]),
  (1, [3, 4, 6, 7]),
  (1, [5, 6, 3, 7]),
  (1, [5, 6, 4, 7])
]
theorem tagsOK136_4 : checkFootprintTags host136 4 tags136_4 = true := by decide +kernel
theorem tagLabelsOK136_4 : checkTagLabels models4 tags136_4 = true := by decide +kernel

def tags136_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (77, [0, 1, 3, 2, 5]),
  (77, [1, 0, 2, 3, 6]),
  (94, [1, 2, 0, 7, 3]),
  (77, [0, 2, 4, 1, 5]),
  (86, [1, 2, 0, 4, 6]),
  (94, [2, 1, 0, 7, 4]),
  (94, [0, 6, 1, 5, 2]),
  (94, [0, 7, 1, 2, 5]),
  (94, [1, 2, 0, 7, 6]),
  (86, [0, 3, 1, 4, 5]),
  (77, [1, 3, 4, 0, 6]),
  (77, [1, 3, 4, 0, 7]),
  (94, [1, 5, 0, 6, 3]),
  (77, [1, 0, 5, 3, 7]),
  (75, [1, 0, 3, 6, 7]),
  (30, [0, 6, 1, 5, 4]),
  (13, [0, 1, 7, 5, 4]),
  (11, [1, 0, 6, 7, 4]),
  (94, [1, 5, 0, 6, 7]),
  (86, [0, 4, 2, 3, 5]),
  (13, [2, 4, 3, 0, 6]),
  (77, [2, 4, 3, 0, 7]),
  (13, [0, 5, 6, 2, 3]),
  (13, [0, 2, 7, 5, 3]),
  (3, [2, 0, 7, 3, 6]),
  (86, [2, 5, 0, 6, 4]),
  (77, [2, 0, 5, 4, 7]),
  (11, [2, 0, 4, 7, 6]),
  (86, [2, 5, 0, 6, 7]),
  (76, [5, 3, 4, 0, 6]),
  (12, [0, 3, 4, 5, 7]),
  (1, [3, 4, 0, 6, 7]),
  (3, [5, 0, 6, 3, 7]),
  (3, [5, 0, 6, 4, 7]),
  (13, [3, 4, 2, 1, 5]),
  (86, [1, 4, 3, 2, 6]),
  (236, [1, 2, 4, 3, 7]),
  (13, [1, 6, 5, 3, 2]),
  (13, [1, 7, 2, 3, 5]),
  (77, [1, 7, 2, 3, 6]),
  (76, [6, 2, 4, 1, 5]),
  (13, [2, 7, 1, 4, 5]),
  (86, [1, 2, 7, 4, 6]),
  (86, [6, 7, 1, 2, 5]),
  (86, [3, 6, 1, 5, 4]),
  (13, [1, 3, 4, 7, 5]),
  (77, [1, 3, 4, 6, 7]),
  (77, [1, 6, 5, 3, 7]),
  (13, [1, 6, 5, 7, 4]),
  (76, [4, 5, 6, 2, 3]),
  (13, [2, 4, 3, 7, 5]),
  (13, [2, 4, 3, 7, 6]),
  (12, [2, 5, 6, 7, 3]),
  (76, [2, 5, 6, 4, 7]),
  (12, [3, 5, 6, 4, 7])
]
theorem tagsOK136_5 : checkFootprintTags host136 5 tags136_5 = true := by decide +kernel
theorem tagLabelsOK136_5 : checkTagLabels models5 tags136_5 = true := by decide +kernel

def tags136_6 : List (RootTag 8) := [
  (1260, [0, 3, 4, 2, 1, 5]),
  (1260, [1, 2, 4, 3, 0, 6]),
  (3308, [1, 2, 4, 3, 0, 7]),
  (1197, [0, 1, 6, 5, 3, 2]),
  (1197, [0, 1, 7, 2, 3, 5]),
  (1118, [1, 2, 0, 7, 3, 6]),
  (3298, [0, 6, 2, 4, 1, 5]),
  (1197, [0, 2, 7, 1, 4, 5]),
  (1182, [1, 2, 0, 7, 4, 6]),
  (3448, [0, 6, 7, 1, 2, 5]),
  (3298, [1, 5, 3, 4, 0, 6]),
  (1187, [1, 0, 3, 4, 5, 7]),
  (1101, [1, 3, 4, 0, 6, 7]),
  (1118, [1, 5, 0, 6, 3, 7]),
  (94, [1, 5, 0, 6, 7, 4]),
  (1196, [4, 5, 0, 2, 6, 3]),
  (1187, [2, 0, 4, 3, 5, 7]),
  (77, [2, 4, 3, 0, 7, 6]),
  (86, [2, 5, 0, 6, 7, 3]),
  (1110, [2, 5, 0, 6, 4, 7]),
  (76, [5, 3, 4, 0, 6, 7]),
  (1196, [4, 6, 1, 3, 5, 2]),
  (236, [1, 2, 4, 3, 7, 5]),
  (1260, [1, 2, 4, 3, 7, 6]),
  (1187, [1, 6, 7, 2, 5, 3]),
  (1196, [2, 6, 1, 7, 5, 4]),
  (1187, [1, 3, 6, 5, 4, 7]),
  (1185, [2, 4, 5, 6, 3, 7])
]
theorem tagsOK136_6 : checkFootprintTags host136 6 tags136_6 = true := by decide +kernel
theorem tagLabelsOK136_6 : checkTagLabels models6 tags136_6 = true := by decide +kernel

theorem valueTagged136_0 : bTagged0 host136 tags136_4 tags136_5 tags136_6 = 288275026291200000000000 := by decide +kernel
theorem valueTagged136_1 : bTagged1 host136 tags136_4 tags136_5 tags136_6 = 0 := by decide +kernel
theorem valueTagged136_2 : bTagged2 host136 tags136_4 tags136_5 tags136_6 = -408008414976000000000000 := by decide +kernel
theorem valueTagged136_3 : bTagged3 host136 tags136_4 tags136_5 tags136_6 = 0 := by decide +kernel
theorem valueTagged136_4 : bTagged4 host136 tags136_4 tags136_5 tags136_6 = 0 := by decide +kernel
theorem valueTagged136_5 : bTagged5 host136 tags136_4 tags136_5 tags136_6 = 0 := by decide +kernel
theorem valueTagged136_6 : bTagged6 host136 tags136_4 tags136_5 tags136_6 = 170271804887513687260800 := by decide +kernel
theorem valueTagged136_7 : bTagged7 host136 tags136_4 tags136_5 tags136_6 = -4021345136828921383468800 := by decide +kernel
theorem valueTagged136_8 : bTagged8 host136 tags136_4 tags136_5 tags136_6 = -297740069260081697664000 := by decide +kernel
theorem valueTagged136_9 : bTagged9 host136 tags136_4 tags136_5 tags136_6 = -2284068447413399187100800 := by decide +kernel
theorem valueTagged136_10 : bTagged10 host136 tags136_4 tags136_5 tags136_6 = 8522716010416572853180800 := by decide +kernel
theorem valueTagged136_11 : bTagged11 host136 tags136_4 tags136_5 tags136_6 = -60299867599941893875200 := by decide +kernel
theorem valueTagged136_12 : bTagged12 host136 tags136_4 tags136_5 tags136_6 = 2348522163356740908220800 := by decide +kernel
theorem valueTagged136_13 : bTagged13 host136 tags136_4 tags136_5 tags136_6 = -2800783074961658818396800 := by decide +kernel
theorem valueTagged136_14 : bTagged14 host136 tags136_4 tags136_5 tags136_6 = 2614445358596540167737600 := by decide +kernel
theorem valueTagged136_15 : bTagged15 host136 tags136_4 tags136_5 tags136_6 = 0 := by decide +kernel
theorem valueTagged136_16 : bTagged16 host136 tags136_4 tags136_5 tags136_6 = -3406203492878604765398400 := by decide +kernel
theorem valueTagged136_17 : bTagged17 host136 tags136_4 tags136_5 tags136_6 = -1356456729168559775084160 := by decide +kernel
theorem valueTagged136_18 : bTagged18 host136 tags136_4 tags136_5 tags136_6 = 157066216287291277731360 := by decide +kernel
theorem valueTagged136_19 : bTagged19 host136 tags136_4 tags136_5 tags136_6 = 475394986539559091313600 := by decide +kernel
end Erdos23Certificate103R1H8Core
