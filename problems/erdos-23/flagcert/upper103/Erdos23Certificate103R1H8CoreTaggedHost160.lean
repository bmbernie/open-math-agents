import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags160_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (30, [0, 5, 1, 2]),
  (30, [0, 6, 1, 2]),
  (11, [0, 1, 2, 7]),
  (13, [1, 3, 4, 0]),
  (11, [1, 0, 3, 5]),
  (11, [1, 0, 3, 6]),
  (13, [0, 1, 3, 7]),
  (3, [1, 0, 5, 4]),
  (3, [1, 0, 6, 4]),
  (3, [0, 1, 7, 4]),
  (11, [1, 0, 5, 6]),
  (13, [0, 1, 5, 7]),
  (13, [0, 1, 6, 7]),
  (13, [2, 4, 3, 0]),
  (3, [2, 0, 5, 3]),
  (3, [2, 0, 6, 3]),
  (3, [0, 2, 7, 3]),
  (11, [2, 0, 4, 5]),
  (11, [2, 0, 4, 6]),
  (13, [0, 2, 4, 7]),
  (11, [2, 0, 5, 6]),
  (13, [0, 2, 5, 7]),
  (13, [0, 2, 6, 7]),
  (1, [3, 4, 0, 5]),
  (1, [3, 4, 0, 6]),
  (12, [0, 3, 4, 7]),
  (0, [0, 3, 5, 6]),
  (1, [0, 7, 3, 5]),
  (1, [0, 7, 3, 6]),
  (0, [0, 4, 5, 6]),
  (1, [0, 7, 4, 5]),
  (1, [0, 7, 4, 6]),
  (1, [0, 7, 5, 6]),
  (13, [3, 4, 2, 1]),
  (13, [1, 5, 2, 3]),
  (13, [1, 6, 2, 3]),
  (1, [1, 3, 2, 7]),
  (13, [2, 5, 1, 4]),
  (13, [2, 6, 1, 4]),
  (1, [2, 4, 1, 7]),
  (30, [1, 2, 5, 6]),
  (3, [5, 1, 2, 7]),
  (3, [6, 1, 2, 7]),
  (13, [1, 3, 4, 5]),
  (13, [1, 3, 4, 6]),
  (3, [3, 1, 4, 7]),
  (11, [1, 3, 5, 6]),
  (3, [1, 3, 5, 7]),
  (3, [1, 3, 6, 7]),
  (3, [1, 5, 6, 4]),
  (1, [1, 5, 4, 7]),
  (1, [1, 6, 4, 7]),
  (3, [1, 5, 6, 7]),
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
theorem tagsOK160_4 : checkFootprintTags host160 4 tags160_4 = true := by decide +kernel
theorem tagLabelsOK160_4 : checkTagLabels models4 tags160_4 = true := by decide +kernel

def tags160_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (94, [1, 2, 0, 5, 3]),
  (94, [1, 2, 0, 6, 3]),
  (77, [0, 1, 3, 2, 7]),
  (94, [2, 1, 0, 5, 4]),
  (94, [2, 1, 0, 6, 4]),
  (77, [0, 2, 4, 1, 7]),
  (222, [1, 2, 0, 5, 6]),
  (94, [0, 5, 1, 2, 7]),
  (94, [0, 6, 1, 2, 7]),
  (77, [1, 3, 4, 0, 5]),
  (77, [1, 3, 4, 0, 6]),
  (86, [0, 3, 1, 4, 7]),
  (75, [1, 0, 3, 5, 6]),
  (77, [1, 0, 7, 3, 5]),
  (77, [1, 0, 7, 3, 6]),
  (11, [1, 0, 5, 6, 4]),
  (13, [0, 1, 5, 7, 4]),
  (13, [0, 1, 6, 7, 4]),
  (77, [1, 0, 7, 5, 6]),
  (77, [2, 4, 3, 0, 5]),
  (77, [2, 4, 3, 0, 6]),
  (86, [0, 4, 2, 3, 7]),
  (11, [2, 0, 5, 6, 3]),
  (13, [0, 2, 5, 7, 3]),
  (13, [0, 2, 6, 7, 3]),
  (75, [2, 0, 4, 5, 6]),
  (77, [2, 0, 7, 4, 5]),
  (77, [2, 0, 7, 4, 6]),
  (77, [2, 0, 7, 5, 6]),
  (1, [3, 4, 0, 5, 6]),
  (12, [0, 3, 4, 7, 5]),
  (12, [0, 3, 4, 7, 6]),
  (1, [0, 7, 3, 5, 6]),
  (1, [0, 7, 4, 5, 6]),
  (236, [1, 2, 4, 3, 5]),
  (236, [1, 2, 4, 3, 6]),
  (13, [3, 4, 2, 1, 7]),
  (94, [1, 2, 5, 6, 3]),
  (13, [1, 5, 2, 3, 7]),
  (13, [1, 6, 2, 3, 7]),
  (94, [2, 1, 5, 6, 4]),
  (13, [2, 5, 1, 4, 7]),
  (13, [2, 6, 1, 4, 7]),
  (30, [1, 2, 5, 6, 7]),
  (77, [1, 3, 4, 5, 6]),
  (13, [1, 3, 4, 5, 7]),
  (13, [1, 3, 4, 6, 7]),
  (11, [1, 3, 5, 6, 7]),
  (3, [1, 5, 6, 4, 7]),
  (77, [2, 4, 3, 5, 6]),
  (13, [2, 4, 3, 5, 7]),
  (13, [2, 4, 3, 6, 7]),
  (3, [2, 5, 6, 3, 7]),
  (11, [2, 4, 5, 6, 7]),
  (1, [3, 4, 5, 6, 7])
]
theorem tagsOK160_5 : checkFootprintTags host160 5 tags160_5 = true := by decide +kernel
theorem tagLabelsOK160_5 : checkTagLabels models5 tags160_5 = true := by decide +kernel

def tags160_6 : List (RootTag 8) := [
  (3308, [1, 2, 4, 3, 0, 5]),
  (3308, [1, 2, 4, 3, 0, 6]),
  (1260, [0, 3, 4, 2, 1, 7]),
  (1246, [1, 2, 0, 5, 6, 3]),
  (1197, [0, 1, 5, 2, 3, 7]),
  (1197, [0, 1, 6, 2, 3, 7]),
  (1246, [2, 1, 0, 5, 6, 4]),
  (1197, [0, 2, 5, 1, 4, 7]),
  (1197, [0, 2, 6, 1, 4, 7]),
  (3302, [1, 2, 0, 7, 5, 6]),
  (1101, [1, 3, 4, 0, 5, 6]),
  (1187, [1, 0, 3, 4, 7, 5]),
  (1187, [1, 0, 3, 4, 7, 6]),
  (1101, [1, 0, 7, 3, 5, 6]),
  (77, [1, 0, 7, 5, 6, 4]),
  (1101, [2, 4, 3, 0, 5, 6]),
  (1187, [2, 0, 4, 3, 7, 5]),
  (1187, [2, 0, 4, 3, 7, 6]),
  (77, [2, 0, 7, 5, 6, 3]),
  (1101, [2, 0, 7, 4, 5, 6]),
  (12, [0, 3, 4, 7, 5, 6]),
  (3308, [1, 2, 4, 3, 5, 6]),
  (236, [1, 2, 4, 3, 5, 7]),
  (236, [1, 2, 4, 3, 6, 7]),
  (94, [1, 2, 5, 6, 3, 7]),
  (94, [2, 1, 5, 6, 4, 7]),
  (77, [1, 3, 4, 5, 6, 7]),
  (77, [2, 4, 3, 5, 6, 7])
]
theorem tagsOK160_6 : checkFootprintTags host160 6 tags160_6 = true := by decide +kernel
theorem tagLabelsOK160_6 : checkTagLabels models6 tags160_6 = true := by decide +kernel

theorem valueTagged160_0 : bTagged0 host160 tags160_4 tags160_5 tags160_6 = 4553032779648000000000000 := by decide +kernel
theorem valueTagged160_1 : bTagged1 host160 tags160_4 tags160_5 tags160_6 = 0 := by decide +kernel
theorem valueTagged160_2 : bTagged2 host160 tags160_4 tags160_5 tags160_6 = 337280925312000000000000 := by decide +kernel
theorem valueTagged160_3 : bTagged3 host160 tags160_4 tags160_5 tags160_6 = 284401916954712888163680 := by decide +kernel
theorem valueTagged160_4 : bTagged4 host160 tags160_4 tags160_5 tags160_6 = 0 := by decide +kernel
theorem valueTagged160_5 : bTagged5 host160 tags160_4 tags160_5 tags160_6 = 0 := by decide +kernel
theorem valueTagged160_6 : bTagged6 host160 tags160_4 tags160_5 tags160_6 = -16849414775364669364089600 := by decide +kernel
theorem valueTagged160_7 : bTagged7 host160 tags160_4 tags160_5 tags160_6 = 7455610205008854732633600 := by decide +kernel
theorem valueTagged160_8 : bTagged8 host160 tags160_4 tags160_5 tags160_6 = 0 := by decide +kernel
theorem valueTagged160_9 : bTagged9 host160 tags160_4 tags160_5 tags160_6 = -14337280180032537736166400 := by decide +kernel
theorem valueTagged160_10 : bTagged10 host160 tags160_4 tags160_5 tags160_6 = 1872828191808000000000000 := by decide +kernel
theorem valueTagged160_11 : bTagged11 host160 tags160_4 tags160_5 tags160_6 = -4353770128941484331339520 := by decide +kernel
theorem valueTagged160_12 : bTagged12 host160 tags160_4 tags160_5 tags160_6 = 5264816325275251308844800 := by decide +kernel
theorem valueTagged160_13 : bTagged13 host160 tags160_4 tags160_5 tags160_6 = 8824789955910036345062400 := by decide +kernel
theorem valueTagged160_14 : bTagged14 host160 tags160_4 tags160_5 tags160_6 = 0 := by decide +kernel
theorem valueTagged160_15 : bTagged15 host160 tags160_4 tags160_5 tags160_6 = 8184989436867799431552000 := by decide +kernel
theorem valueTagged160_16 : bTagged16 host160 tags160_4 tags160_5 tags160_6 = 0 := by decide +kernel
theorem valueTagged160_17 : bTagged17 host160 tags160_4 tags160_5 tags160_6 = -1394203558375119732429120 := by decide +kernel
theorem valueTagged160_18 : bTagged18 host160 tags160_4 tags160_5 tags160_6 = 286266236655131842739520 := by decide +kernel
theorem valueTagged160_19 : bTagged19 host160 tags160_4 tags160_5 tags160_6 = -187694188082218758333120 := by decide +kernel
end Erdos23Certificate103R1H8Core
