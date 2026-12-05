import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags252_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (3, [0, 1, 2, 5]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (13, [0, 1, 3, 4]),
  (3, [1, 0, 3, 5]),
  (3, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (13, [0, 4, 5, 1]),
  (3, [0, 1, 4, 6]),
  (3, [0, 1, 4, 7]),
  (1, [0, 1, 5, 6]),
  (1, [0, 1, 5, 7]),
  (1, [0, 1, 6, 7]),
  (13, [0, 2, 3, 4]),
  (3, [2, 0, 3, 5]),
  (3, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (13, [0, 4, 5, 2]),
  (3, [0, 2, 4, 6]),
  (3, [0, 2, 4, 7]),
  (1, [0, 2, 5, 6]),
  (1, [0, 2, 5, 7]),
  (1, [0, 2, 6, 7]),
  (3, [4, 0, 5, 3]),
  (1, [0, 4, 3, 6]),
  (1, [0, 4, 3, 7]),
  (0, [0, 3, 5, 6]),
  (0, [0, 3, 5, 7]),
  (0, [0, 3, 6, 7]),
  (3, [4, 0, 5, 6]),
  (3, [4, 0, 5, 7]),
  (1, [0, 4, 6, 7]),
  (0, [0, 5, 6, 7]),
  (3, [3, 1, 2, 4]),
  (3, [3, 1, 2, 5]),
  (3, [3, 1, 2, 6]),
  (3, [3, 1, 2, 7]),
  (1, [4, 5, 1, 2]),
  (0, [1, 2, 4, 6]),
  (0, [1, 2, 4, 7]),
  (0, [1, 2, 5, 6]),
  (0, [1, 2, 5, 7]),
  (0, [1, 2, 6, 7]),
  (12, [1, 4, 5, 3]),
  (1, [1, 3, 4, 6]),
  (1, [1, 3, 4, 7]),
  (1, [1, 3, 5, 6]),
  (1, [1, 3, 5, 7]),
  (1, [1, 3, 6, 7]),
  (1, [4, 5, 1, 6]),
  (1, [4, 5, 1, 7]),
  (0, [1, 4, 6, 7]),
  (0, [1, 5, 6, 7]),
  (12, [2, 4, 5, 3]),
  (1, [2, 3, 4, 6]),
  (1, [2, 3, 4, 7]),
  (1, [2, 3, 5, 6]),
  (1, [2, 3, 5, 7]),
  (1, [2, 3, 6, 7]),
  (1, [4, 5, 2, 6]),
  (1, [4, 5, 2, 7]),
  (0, [2, 4, 6, 7]),
  (0, [2, 5, 6, 7]),
  (1, [4, 5, 3, 6]),
  (1, [4, 5, 3, 7]),
  (0, [3, 4, 6, 7]),
  (0, [3, 5, 6, 7]),
  (1, [4, 5, 6, 7])
]
theorem tagsOK252_4 : checkFootprintTags host252 4 tags252_4 = true := by decide +kernel
theorem tagLabelsOK252_4 : checkTagLabels models4 tags252_4 = true := by decide +kernel

def tags252_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (30, [0, 3, 1, 2, 5]),
  (30, [0, 3, 1, 2, 6]),
  (30, [0, 3, 1, 2, 7]),
  (77, [0, 4, 5, 1, 2]),
  (11, [0, 1, 2, 4, 6]),
  (11, [0, 1, 2, 4, 7]),
  (3, [0, 1, 2, 5, 6]),
  (3, [0, 1, 2, 5, 7]),
  (3, [0, 1, 2, 6, 7]),
  (86, [1, 4, 0, 5, 3]),
  (13, [0, 1, 3, 4, 6]),
  (13, [0, 1, 3, 4, 7]),
  (3, [1, 0, 3, 5, 6]),
  (3, [1, 0, 3, 5, 7]),
  (3, [1, 0, 3, 6, 7]),
  (13, [0, 4, 5, 1, 6]),
  (13, [0, 4, 5, 1, 7]),
  (3, [0, 1, 4, 6, 7]),
  (1, [0, 1, 5, 6, 7]),
  (86, [2, 4, 0, 5, 3]),
  (13, [0, 2, 3, 4, 6]),
  (13, [0, 2, 3, 4, 7]),
  (3, [2, 0, 3, 5, 6]),
  (3, [2, 0, 3, 5, 7]),
  (3, [2, 0, 3, 6, 7]),
  (13, [0, 4, 5, 2, 6]),
  (13, [0, 4, 5, 2, 7]),
  (3, [0, 2, 4, 6, 7]),
  (1, [0, 2, 5, 6, 7]),
  (3, [4, 0, 5, 3, 6]),
  (3, [4, 0, 5, 3, 7]),
  (1, [0, 4, 3, 6, 7]),
  (0, [0, 3, 5, 6, 7]),
  (3, [4, 0, 5, 6, 7]),
  (76, [3, 4, 5, 1, 2]),
  (3, [3, 1, 2, 4, 6]),
  (3, [3, 1, 2, 4, 7]),
  (3, [3, 1, 2, 5, 6]),
  (3, [3, 1, 2, 5, 7]),
  (3, [3, 1, 2, 6, 7]),
  (1, [4, 5, 1, 2, 6]),
  (1, [4, 5, 1, 2, 7]),
  (0, [1, 2, 4, 6, 7]),
  (0, [1, 2, 5, 6, 7]),
  (12, [1, 4, 5, 3, 6]),
  (12, [1, 4, 5, 3, 7]),
  (1, [1, 3, 4, 6, 7]),
  (1, [1, 3, 5, 6, 7]),
  (1, [4, 5, 1, 6, 7]),
  (12, [2, 4, 5, 3, 6]),
  (12, [2, 4, 5, 3, 7]),
  (1, [2, 3, 4, 6, 7]),
  (1, [2, 3, 5, 6, 7]),
  (1, [4, 5, 2, 6, 7]),
  (1, [4, 5, 3, 6, 7])
]
theorem tagsOK252_5 : checkFootprintTags host252 5 tags252_5 = true := by decide +kernel
theorem tagLabelsOK252_5 : checkTagLabels models5 tags252_5 = true := by decide +kernel

def tags252_6 : List (RootTag 8) := [
  (3298, [0, 3, 4, 5, 1, 2]),
  (94, [0, 3, 1, 2, 4, 6]),
  (94, [0, 3, 1, 2, 4, 7]),
  (30, [0, 3, 1, 2, 5, 6]),
  (30, [0, 3, 1, 2, 5, 7]),
  (30, [0, 3, 1, 2, 6, 7]),
  (77, [0, 4, 5, 1, 2, 6]),
  (77, [0, 4, 5, 1, 2, 7]),
  (11, [0, 1, 2, 4, 6, 7]),
  (3, [0, 1, 2, 5, 6, 7]),
  (86, [1, 4, 0, 5, 3, 6]),
  (86, [1, 4, 0, 5, 3, 7]),
  (13, [0, 1, 3, 4, 6, 7]),
  (3, [1, 0, 3, 5, 6, 7]),
  (13, [0, 4, 5, 1, 6, 7]),
  (86, [2, 4, 0, 5, 3, 6]),
  (86, [2, 4, 0, 5, 3, 7]),
  (13, [0, 2, 3, 4, 6, 7]),
  (3, [2, 0, 3, 5, 6, 7]),
  (13, [0, 4, 5, 2, 6, 7]),
  (3, [4, 0, 5, 3, 6, 7]),
  (76, [3, 4, 5, 1, 2, 6]),
  (76, [3, 4, 5, 1, 2, 7]),
  (3, [3, 1, 2, 4, 6, 7]),
  (3, [3, 1, 2, 5, 6, 7]),
  (1, [4, 5, 1, 2, 6, 7]),
  (12, [1, 4, 5, 3, 6, 7]),
  (12, [2, 4, 5, 3, 6, 7])
]
theorem tagsOK252_6 : checkFootprintTags host252 6 tags252_6 = true := by decide +kernel
theorem tagLabelsOK252_6 : checkTagLabels models6 tags252_6 = true := by decide +kernel

theorem valueTagged252_0 : bTagged0 host252 tags252_4 tags252_5 tags252_6 = -15363828573120000000000000 := by decide +kernel
theorem valueTagged252_1 : bTagged1 host252 tags252_4 tags252_5 tags252_6 = 873495330816000000000000 := by decide +kernel
theorem valueTagged252_2 : bTagged2 host252 tags252_4 tags252_5 tags252_6 = 230681287296000000000000 := by decide +kernel
theorem valueTagged252_3 : bTagged3 host252 tags252_4 tags252_5 tags252_6 = 0 := by decide +kernel
theorem valueTagged252_4 : bTagged4 host252 tags252_4 tags252_5 tags252_6 = 0 := by decide +kernel
theorem valueTagged252_5 : bTagged5 host252 tags252_4 tags252_5 tags252_6 = -2840028528789324606038400 := by decide +kernel
theorem valueTagged252_6 : bTagged6 host252 tags252_4 tags252_5 tags252_6 = -11501272896946973778470400 := by decide +kernel
theorem valueTagged252_7 : bTagged7 host252 tags252_4 tags252_5 tags252_6 = -7079678869741478361734400 := by decide +kernel
theorem valueTagged252_8 : bTagged8 host252 tags252_4 tags252_5 tags252_6 = 0 := by decide +kernel
theorem valueTagged252_9 : bTagged9 host252 tags252_4 tags252_5 tags252_6 = 0 := by decide +kernel
theorem valueTagged252_10 : bTagged10 host252 tags252_4 tags252_5 tags252_6 = 0 := by decide +kernel
theorem valueTagged252_11 : bTagged11 host252 tags252_4 tags252_5 tags252_6 = 0 := by decide +kernel
theorem valueTagged252_12 : bTagged12 host252 tags252_4 tags252_5 tags252_6 = 2598519872428666831296000 := by decide +kernel
theorem valueTagged252_13 : bTagged13 host252 tags252_4 tags252_5 tags252_6 = 0 := by decide +kernel
theorem valueTagged252_14 : bTagged14 host252 tags252_4 tags252_5 tags252_6 = -196477024451213839929600 := by decide +kernel
theorem valueTagged252_15 : bTagged15 host252 tags252_4 tags252_5 tags252_6 = 24345764264025021024979200 := by decide +kernel
theorem valueTagged252_16 : bTagged16 host252 tags252_4 tags252_5 tags252_6 = 0 := by decide +kernel
theorem valueTagged252_17 : bTagged17 host252 tags252_4 tags252_5 tags252_6 = -420304362965229449737920 := by decide +kernel
theorem valueTagged252_18 : bTagged18 host252 tags252_4 tags252_5 tags252_6 = 6903109523031004864638720 := by decide +kernel
theorem valueTagged252_19 : bTagged19 host252 tags252_4 tags252_5 tags252_6 = 2391840417758051374060800 := by decide +kernel
end Erdos23Certificate103R1H8Core
