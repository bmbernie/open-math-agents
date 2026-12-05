import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags263_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (13, [0, 1, 5, 2]),
  (11, [0, 1, 2, 6]),
  (13, [0, 1, 7, 2]),
  (13, [0, 1, 3, 4]),
  (11, [1, 0, 3, 5]),
  (13, [0, 1, 3, 6]),
  (11, [1, 0, 3, 7]),
  (30, [0, 5, 1, 4]),
  (11, [0, 1, 4, 6]),
  (13, [0, 1, 7, 4]),
  (13, [0, 1, 5, 6]),
  (11, [1, 0, 5, 7]),
  (13, [0, 1, 7, 6]),
  (13, [0, 2, 3, 4]),
  (3, [2, 0, 3, 5]),
  (13, [0, 2, 3, 6]),
  (3, [2, 0, 3, 7]),
  (13, [0, 4, 5, 2]),
  (11, [0, 2, 4, 6]),
  (3, [0, 2, 4, 7]),
  (3, [0, 2, 6, 5]),
  (1, [0, 2, 5, 7]),
  (3, [0, 2, 6, 7]),
  (3, [4, 0, 5, 3]),
  (3, [0, 4, 6, 3]),
  (1, [0, 4, 3, 7]),
  (1, [0, 6, 3, 5]),
  (0, [0, 3, 5, 7]),
  (1, [0, 6, 3, 7]),
  (13, [0, 4, 5, 6]),
  (3, [4, 0, 5, 7]),
  (3, [0, 4, 6, 7]),
  (1, [0, 6, 5, 7]),
  (3, [3, 1, 2, 4]),
  (13, [1, 3, 2, 5]),
  (3, [3, 1, 2, 6]),
  (13, [1, 3, 2, 7]),
  (3, [5, 1, 4, 2]),
  (0, [1, 2, 4, 6]),
  (1, [1, 7, 2, 4]),
  (1, [1, 5, 2, 6]),
  (3, [1, 5, 7, 2]),
  (1, [1, 7, 2, 6]),
  (13, [1, 5, 4, 3]),
  (1, [1, 3, 4, 6]),
  (3, [1, 3, 7, 4]),
  (3, [1, 3, 5, 6]),
  (11, [1, 3, 5, 7]),
  (3, [1, 3, 7, 6]),
  (3, [5, 1, 4, 6]),
  (13, [1, 5, 4, 7]),
  (1, [1, 7, 4, 6]),
  (3, [1, 5, 7, 6]),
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
theorem tagsOK263_4 : checkFootprintTags host263 4 tags263_4 = true := by decide +kernel
theorem tagLabelsOK263_4 : checkTagLabels models4 tags263_4 = true := by decide +kernel

def tags263_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [1, 2, 0, 3, 5]),
  (94, [0, 3, 1, 2, 6]),
  (94, [1, 2, 0, 3, 7]),
  (94, [0, 5, 1, 4, 2]),
  (75, [0, 1, 2, 4, 6]),
  (77, [0, 1, 7, 2, 4]),
  (77, [0, 1, 5, 2, 6]),
  (77, [1, 0, 2, 5, 7]),
  (77, [0, 1, 7, 2, 6]),
  (94, [1, 4, 0, 5, 3]),
  (77, [0, 1, 3, 4, 6]),
  (77, [1, 0, 4, 3, 7]),
  (77, [1, 0, 6, 3, 5]),
  (75, [1, 0, 3, 5, 7]),
  (77, [1, 0, 6, 3, 7]),
  (94, [0, 5, 1, 4, 6]),
  (94, [1, 4, 0, 5, 7]),
  (77, [0, 1, 7, 4, 6]),
  (77, [1, 0, 6, 5, 7]),
  (86, [2, 4, 0, 5, 3]),
  (77, [0, 2, 3, 4, 6]),
  (13, [0, 2, 3, 4, 7]),
  (13, [0, 2, 3, 6, 5]),
  (3, [2, 0, 3, 5, 7]),
  (13, [0, 2, 3, 6, 7]),
  (77, [0, 4, 5, 2, 6]),
  (13, [0, 4, 5, 2, 7]),
  (11, [0, 2, 4, 6, 7]),
  (3, [0, 2, 6, 5, 7]),
  (13, [0, 4, 5, 6, 3]),
  (3, [4, 0, 5, 3, 7]),
  (3, [0, 4, 6, 3, 7]),
  (1, [0, 6, 3, 5, 7]),
  (13, [0, 4, 5, 6, 7]),
  (86, [3, 5, 1, 4, 2]),
  (3, [3, 1, 2, 4, 6]),
  (13, [1, 3, 2, 7, 4]),
  (13, [1, 3, 2, 5, 6]),
  (77, [1, 3, 2, 5, 7]),
  (13, [1, 3, 2, 7, 6]),
  (3, [5, 1, 4, 2, 6]),
  (13, [1, 5, 4, 7, 2]),
  (1, [1, 7, 2, 4, 6]),
  (3, [1, 5, 7, 2, 6]),
  (13, [1, 5, 4, 3, 6]),
  (77, [1, 5, 4, 3, 7]),
  (3, [1, 3, 7, 4, 6]),
  (11, [1, 3, 5, 7, 6]),
  (13, [1, 5, 4, 7, 6]),
  (12, [2, 4, 5, 3, 6]),
  (12, [2, 4, 5, 3, 7]),
  (1, [2, 3, 4, 6, 7]),
  (1, [2, 3, 5, 6, 7]),
  (1, [4, 5, 2, 6, 7]),
  (1, [4, 5, 3, 6, 7])
]
theorem tagsOK263_5 : checkFootprintTags host263 5 tags263_5 = true := by decide +kernel
theorem tagLabelsOK263_5 : checkTagLabels models5 tags263_5 = true := by decide +kernel

def tags263_6 : List (RootTag 8) := [
  (3448, [0, 3, 5, 1, 4, 2]),
  (1118, [0, 3, 1, 2, 4, 6]),
  (1197, [0, 1, 3, 2, 7, 4]),
  (1197, [0, 1, 3, 2, 5, 6]),
  (1118, [1, 2, 0, 3, 5, 7]),
  (1197, [0, 1, 3, 2, 7, 6]),
  (1118, [0, 5, 1, 4, 2, 6]),
  (1197, [0, 1, 5, 4, 7, 2]),
  (1101, [0, 1, 7, 2, 4, 6]),
  (1109, [0, 1, 5, 7, 2, 6]),
  (1197, [0, 1, 5, 4, 3, 6]),
  (1118, [1, 4, 0, 5, 3, 7]),
  (1109, [0, 1, 3, 7, 4, 6]),
  (1101, [1, 0, 6, 3, 5, 7]),
  (1197, [0, 1, 5, 4, 7, 6]),
  (1187, [0, 2, 4, 5, 3, 6]),
  (86, [2, 4, 0, 5, 3, 7]),
  (77, [0, 2, 3, 4, 6, 7]),
  (13, [0, 2, 3, 6, 5, 7]),
  (77, [0, 4, 5, 2, 6, 7]),
  (13, [0, 4, 5, 6, 3, 7]),
  (86, [3, 5, 1, 4, 2, 6]),
  (1187, [1, 3, 5, 4, 2, 7]),
  (13, [1, 3, 2, 7, 4, 6]),
  (77, [1, 3, 2, 5, 7, 6]),
  (13, [1, 5, 4, 7, 2, 6]),
  (77, [1, 5, 4, 3, 7, 6]),
  (12, [2, 4, 5, 3, 6, 7])
]
theorem tagsOK263_6 : checkFootprintTags host263 6 tags263_6 = true := by decide +kernel
theorem tagLabelsOK263_6 : checkTagLabels models6 tags263_6 = true := by decide +kernel

theorem valueTagged263_0 : bTagged0 host263 tags263_4 tags263_5 tags263_6 = 4068742183603200000000000 := by decide +kernel
theorem valueTagged263_1 : bTagged1 host263 tags263_4 tags263_5 tags263_6 = 0 := by decide +kernel
theorem valueTagged263_2 : bTagged2 host263 tags263_4 tags263_5 tags263_6 = 1435484512512000000000000 := by decide +kernel
theorem valueTagged263_3 : bTagged3 host263 tags263_4 tags263_5 tags263_6 = 0 := by decide +kernel
theorem valueTagged263_4 : bTagged4 host263 tags263_4 tags263_5 tags263_6 = 0 := by decide +kernel
theorem valueTagged263_5 : bTagged5 host263 tags263_4 tags263_5 tags263_6 = 0 := by decide +kernel
theorem valueTagged263_6 : bTagged6 host263 tags263_4 tags263_5 tags263_6 = -3557164589141386423564800 := by decide +kernel
theorem valueTagged263_7 : bTagged7 host263 tags263_4 tags263_5 tags263_6 = -1145519383288343635756800 := by decide +kernel
theorem valueTagged263_8 : bTagged8 host263 tags263_4 tags263_5 tags263_6 = 4693167295054770511180800 := by decide +kernel
theorem valueTagged263_9 : bTagged9 host263 tags263_4 tags263_5 tags263_6 = -4573281402785978452108800 := by decide +kernel
theorem valueTagged263_10 : bTagged10 host263 tags263_4 tags263_5 tags263_6 = 0 := by decide +kernel
theorem valueTagged263_11 : bTagged11 host263 tags263_4 tags263_5 tags263_6 = -1863556299066838185561600 := by decide +kernel
theorem valueTagged263_12 : bTagged12 host263 tags263_4 tags263_5 tags263_6 = 0 := by decide +kernel
theorem valueTagged263_13 : bTagged13 host263 tags263_4 tags263_5 tags263_6 = 0 := by decide +kernel
theorem valueTagged263_14 : bTagged14 host263 tags263_4 tags263_5 tags263_6 = -3063776139808491721766400 := by decide +kernel
theorem valueTagged263_15 : bTagged15 host263 tags263_4 tags263_5 tags263_6 = 6907722452290093321209600 := by decide +kernel
theorem valueTagged263_16 : bTagged16 host263 tags263_4 tags263_5 tags263_6 = 0 := by decide +kernel
theorem valueTagged263_17 : bTagged17 host263 tags263_4 tags263_5 tags263_6 = -859106263610438834363520 := by decide +kernel
theorem valueTagged263_18 : bTagged18 host263 tags263_4 tags263_5 tags263_6 = 671187356971539409984320 := by decide +kernel
theorem valueTagged263_19 : bTagged19 host263 tags263_4 tags263_5 tags263_6 = -2772197179059724958459520 := by decide +kernel
end Erdos23Certificate103R1H8Core
