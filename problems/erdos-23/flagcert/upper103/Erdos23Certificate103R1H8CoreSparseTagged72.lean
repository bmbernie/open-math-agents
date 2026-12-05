import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags72_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (3, [0, 1, 2, 5]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (3, [1, 0, 3, 4]),
  (3, [1, 0, 3, 5]),
  (3, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (1, [0, 1, 4, 5]),
  (1, [0, 1, 4, 6]),
  (1, [0, 1, 4, 7]),
  (1, [0, 1, 5, 6]),
  (1, [0, 1, 5, 7]),
  (1, [0, 1, 6, 7]),
  (3, [2, 0, 4, 3]),
  (1, [0, 2, 3, 5]),
  (1, [0, 2, 3, 6]),
  (1, [0, 2, 3, 7]),
  (3, [2, 0, 4, 5]),
  (3, [2, 0, 4, 6]),
  (3, [2, 0, 4, 7]),
  (1, [0, 2, 5, 6]),
  (1, [0, 2, 5, 7]),
  (1, [0, 2, 6, 7]),
  (0, [0, 3, 4, 5]),
  (0, [0, 3, 4, 6]),
  (0, [0, 3, 4, 7]),
  (0, [0, 3, 5, 6]),
  (0, [0, 3, 5, 7]),
  (0, [0, 3, 6, 7]),
  (0, [0, 4, 5, 6]),
  (0, [0, 4, 5, 7]),
  (0, [0, 4, 6, 7]),
  (0, [0, 5, 6, 7]),
  (12, [1, 2, 4, 3]),
  (1, [1, 3, 2, 5]),
  (1, [1, 3, 2, 6]),
  (1, [1, 3, 2, 7]),
  (1, [2, 4, 1, 5]),
  (1, [2, 4, 1, 6]),
  (1, [2, 4, 1, 7]),
  (0, [1, 2, 5, 6]),
  (0, [1, 2, 5, 7]),
  (0, [1, 2, 6, 7]),
  (1, [1, 3, 4, 5]),
  (1, [1, 3, 4, 6]),
  (1, [1, 3, 4, 7]),
  (1, [1, 3, 5, 6]),
  (1, [1, 3, 5, 7]),
  (1, [1, 3, 6, 7]),
  (0, [1, 4, 5, 6]),
  (0, [1, 4, 5, 7]),
  (0, [1, 4, 6, 7]),
  (0, [1, 5, 6, 7]),
  (1, [2, 4, 3, 5]),
  (1, [2, 4, 3, 6]),
  (1, [2, 4, 3, 7]),
  (0, [2, 3, 5, 6]),
  (0, [2, 3, 5, 7]),
  (0, [2, 3, 6, 7]),
  (1, [2, 4, 5, 6]),
  (1, [2, 4, 5, 7]),
  (1, [2, 4, 6, 7]),
  (0, [2, 5, 6, 7]),
  (0, [3, 4, 5, 6]),
  (0, [3, 4, 5, 7]),
  (0, [3, 4, 6, 7]),
  (0, [3, 5, 6, 7]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK72_4 : checkFootprintTags host72 4 tags72_4 = true := by decide +kernel
theorem tagLabelsOK72_4 : checkTagLabels models4 tags72_4 = true := by decide +kernel

def tags72_5 : List (RootTag 8) := [
  (86, [1, 2, 0, 4, 3]),
  (13, [0, 1, 3, 2, 5]),
  (13, [0, 1, 3, 2, 6]),
  (13, [0, 1, 3, 2, 7]),
  (13, [0, 2, 4, 1, 5]),
  (13, [0, 2, 4, 1, 6]),
  (13, [0, 2, 4, 1, 7]),
  (3, [0, 1, 2, 5, 6]),
  (3, [0, 1, 2, 5, 7]),
  (3, [0, 1, 2, 6, 7]),
  (3, [1, 0, 3, 4, 5]),
  (3, [1, 0, 3, 4, 6]),
  (3, [1, 0, 3, 4, 7]),
  (3, [1, 0, 3, 5, 6]),
  (3, [1, 0, 3, 5, 7]),
  (3, [1, 0, 3, 6, 7]),
  (1, [0, 1, 4, 5, 6]),
  (1, [0, 1, 4, 5, 7]),
  (1, [0, 1, 4, 6, 7]),
  (1, [0, 1, 5, 6, 7]),
  (3, [2, 0, 4, 3, 5]),
  (3, [2, 0, 4, 3, 6]),
  (3, [2, 0, 4, 3, 7]),
  (1, [0, 2, 3, 5, 6]),
  (1, [0, 2, 3, 5, 7]),
  (1, [0, 2, 3, 6, 7]),
  (3, [2, 0, 4, 5, 6]),
  (3, [2, 0, 4, 5, 7]),
  (3, [2, 0, 4, 6, 7]),
  (1, [0, 2, 5, 6, 7]),
  (0, [0, 3, 4, 5, 6]),
  (0, [0, 3, 4, 5, 7]),
  (0, [0, 3, 4, 6, 7]),
  (0, [0, 3, 5, 6, 7]),
  (0, [0, 4, 5, 6, 7]),
  (12, [1, 2, 4, 3, 5]),
  (12, [1, 2, 4, 3, 6]),
  (12, [1, 2, 4, 3, 7]),
  (1, [1, 3, 2, 5, 6]),
  (1, [1, 3, 2, 5, 7]),
  (1, [1, 3, 2, 6, 7]),
  (1, [2, 4, 1, 5, 6]),
  (1, [2, 4, 1, 5, 7]),
  (1, [2, 4, 1, 6, 7]),
  (0, [1, 2, 5, 6, 7]),
  (1, [1, 3, 4, 5, 6]),
  (1, [1, 3, 4, 5, 7]),
  (1, [1, 3, 4, 6, 7]),
  (1, [1, 3, 5, 6, 7]),
  (0, [1, 4, 5, 6, 7]),
  (1, [2, 4, 3, 5, 6]),
  (1, [2, 4, 3, 5, 7]),
  (1, [2, 4, 3, 6, 7]),
  (0, [2, 3, 5, 6, 7]),
  (1, [2, 4, 5, 6, 7]),
  (0, [3, 4, 5, 6, 7])
]
theorem tagsOK72_5 : checkFootprintTags host72 5 tags72_5 = true := by decide +kernel
theorem tagLabelsOK72_5 : checkTagLabels models5 tags72_5 = true := by decide +kernel

def tags72_6 : List (RootTag 8) := [
  (86, [1, 2, 0, 4, 3, 5]),
  (86, [1, 2, 0, 4, 3, 6]),
  (86, [1, 2, 0, 4, 3, 7]),
  (13, [0, 1, 3, 2, 5, 6]),
  (13, [0, 1, 3, 2, 5, 7]),
  (13, [0, 1, 3, 2, 6, 7]),
  (13, [0, 2, 4, 1, 5, 6]),
  (13, [0, 2, 4, 1, 5, 7]),
  (13, [0, 2, 4, 1, 6, 7]),
  (3, [0, 1, 2, 5, 6, 7]),
  (3, [1, 0, 3, 4, 5, 6]),
  (3, [1, 0, 3, 4, 5, 7]),
  (3, [1, 0, 3, 4, 6, 7]),
  (3, [1, 0, 3, 5, 6, 7]),
  (1, [0, 1, 4, 5, 6, 7]),
  (3, [2, 0, 4, 3, 5, 6]),
  (3, [2, 0, 4, 3, 5, 7]),
  (3, [2, 0, 4, 3, 6, 7]),
  (1, [0, 2, 3, 5, 6, 7]),
  (3, [2, 0, 4, 5, 6, 7]),
  (0, [0, 3, 4, 5, 6, 7]),
  (12, [1, 2, 4, 3, 5, 6]),
  (12, [1, 2, 4, 3, 5, 7]),
  (12, [1, 2, 4, 3, 6, 7]),
  (1, [1, 3, 2, 5, 6, 7]),
  (1, [2, 4, 1, 5, 6, 7]),
  (1, [1, 3, 4, 5, 6, 7]),
  (1, [2, 4, 3, 5, 6, 7])
]
theorem tagsOK72_6 : checkFootprintTags host72 6 tags72_6 = true := by decide +kernel
theorem tagLabelsOK72_6 : checkTagLabels models6 tags72_6 = true := by decide +kernel

theorem valueTagged72_0 : bTagged0 host72 tags72_4 tags72_5 tags72_6 = -34374883697280000000000000 := by decide +kernel
theorem valueTagged72_2 : bTagged2 host72 tags72_4 tags72_5 tags72_6 = -592179998688000000000000 := by decide +kernel
theorem valueTagged72_3 : bTagged3 host72 tags72_4 tags72_5 tags72_6 = 0 := by decide +kernel
theorem valueTagged72_5 : bTagged5 host72 tags72_4 tags72_5 tags72_6 = 3262688220722045138611200 := by decide +kernel
theorem valueTagged72_6 : bTagged6 host72 tags72_4 tags72_5 tags72_6 = 4227559079618771445196800 := by decide +kernel
theorem valueTagged72_7 : bTagged7 host72 tags72_4 tags72_5 tags72_6 = 7201783698440350528627200 := by decide +kernel
theorem valueTagged72_8 : bTagged8 host72 tags72_4 tags72_5 tags72_6 = 0 := by decide +kernel
theorem valueTagged72_9 : bTagged9 host72 tags72_4 tags72_5 tags72_6 = 0 := by decide +kernel
theorem valueTagged72_10 : bTagged10 host72 tags72_4 tags72_5 tags72_6 = 0 := by decide +kernel
theorem valueTagged72_11 : bTagged11 host72 tags72_4 tags72_5 tags72_6 = 0 := by decide +kernel
theorem valueTagged72_12 : bTagged12 host72 tags72_4 tags72_5 tags72_6 = 0 := by decide +kernel
theorem valueTagged72_13 : bTagged13 host72 tags72_4 tags72_5 tags72_6 = 0 := by decide +kernel
theorem valueTagged72_14 : bTagged14 host72 tags72_4 tags72_5 tags72_6 = 10296882945336637022083200 := by decide +kernel
theorem valueTagged72_15 : bTagged15 host72 tags72_4 tags72_5 tags72_6 = 2083558999423779753825600 := by decide +kernel
theorem valueTagged72_16 : bTagged16 host72 tags72_4 tags72_5 tags72_6 = 0 := by decide +kernel
theorem valueTagged72_17 : bTagged17 host72 tags72_4 tags72_5 tags72_6 = 189355142013093749637120 := by decide +kernel
theorem valueTagged72_18 : bTagged18 host72 tags72_4 tags72_5 tags72_6 = 2410786569273928471627200 := by decide +kernel
theorem valueTagged72_19 : bTagged19 host72 tags72_4 tags72_5 tags72_6 = 3634210014458484045404160 := by decide +kernel
end Erdos23Certificate103R1H8Core
