import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags327_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (30, [0, 4, 1, 2]),
  (30, [0, 5, 1, 2]),
  (11, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (11, [1, 0, 3, 4]),
  (11, [1, 0, 3, 5]),
  (13, [0, 1, 3, 6]),
  (3, [1, 0, 3, 7]),
  (11, [1, 0, 4, 5]),
  (13, [0, 1, 4, 6]),
  (3, [1, 0, 4, 7]),
  (13, [0, 1, 5, 6]),
  (3, [1, 0, 5, 7]),
  (3, [0, 1, 6, 7]),
  (11, [2, 0, 3, 4]),
  (11, [2, 0, 3, 5]),
  (13, [0, 2, 3, 6]),
  (3, [2, 0, 3, 7]),
  (11, [2, 0, 4, 5]),
  (13, [0, 2, 4, 6]),
  (3, [2, 0, 4, 7]),
  (13, [0, 2, 5, 6]),
  (3, [2, 0, 5, 7]),
  (3, [0, 2, 6, 7]),
  (0, [0, 3, 4, 5]),
  (1, [0, 6, 3, 4]),
  (0, [0, 3, 4, 7]),
  (1, [0, 6, 3, 5]),
  (0, [0, 3, 5, 7]),
  (1, [0, 6, 3, 7]),
  (1, [0, 6, 4, 5]),
  (0, [0, 4, 5, 7]),
  (1, [0, 6, 4, 7]),
  (1, [0, 6, 5, 7]),
  (30, [1, 2, 3, 4]),
  (30, [1, 2, 3, 5]),
  (3, [3, 1, 2, 6]),
  (3, [3, 1, 2, 7]),
  (30, [1, 2, 4, 5]),
  (3, [4, 1, 2, 6]),
  (3, [4, 1, 2, 7]),
  (3, [5, 1, 2, 6]),
  (3, [5, 1, 2, 7]),
  (0, [1, 2, 6, 7]),
  (11, [1, 3, 4, 5]),
  (3, [1, 3, 4, 6]),
  (3, [1, 3, 4, 7]),
  (3, [1, 3, 5, 6]),
  (3, [1, 3, 5, 7]),
  (1, [1, 3, 6, 7]),
  (3, [1, 4, 5, 6]),
  (3, [1, 4, 5, 7]),
  (1, [1, 4, 6, 7]),
  (1, [1, 5, 6, 7]),
  (11, [2, 3, 4, 5]),
  (3, [2, 3, 4, 6]),
  (3, [2, 3, 4, 7]),
  (3, [2, 3, 5, 6]),
  (3, [2, 3, 5, 7]),
  (1, [2, 3, 6, 7]),
  (3, [2, 4, 5, 6]),
  (3, [2, 4, 5, 7]),
  (1, [2, 4, 6, 7]),
  (1, [2, 5, 6, 7]),
  (0, [3, 4, 5, 6]),
  (0, [3, 4, 5, 7]),
  (0, [3, 4, 6, 7]),
  (0, [3, 5, 6, 7]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK327_4 : checkFootprintTags host327 4 tags327_4 = true := by decide +kernel
theorem tagLabelsOK327_4 : checkTagLabels models4 tags327_4 = true := by decide +kernel

def tags327_5 : List (RootTag 8) := [
  (222, [1, 2, 0, 3, 4]),
  (222, [1, 2, 0, 3, 5]),
  (94, [0, 3, 1, 2, 6]),
  (30, [0, 3, 1, 2, 7]),
  (222, [1, 2, 0, 4, 5]),
  (94, [0, 4, 1, 2, 6]),
  (30, [0, 4, 1, 2, 7]),
  (94, [0, 5, 1, 2, 6]),
  (30, [0, 5, 1, 2, 7]),
  (11, [0, 1, 2, 6, 7]),
  (75, [1, 0, 3, 4, 5]),
  (77, [1, 0, 6, 3, 4]),
  (11, [1, 0, 3, 4, 7]),
  (77, [1, 0, 6, 3, 5]),
  (11, [1, 0, 3, 5, 7]),
  (13, [0, 1, 3, 6, 7]),
  (77, [1, 0, 6, 4, 5]),
  (11, [1, 0, 4, 5, 7]),
  (13, [0, 1, 4, 6, 7]),
  (13, [0, 1, 5, 6, 7]),
  (75, [2, 0, 3, 4, 5]),
  (77, [2, 0, 6, 3, 4]),
  (11, [2, 0, 3, 4, 7]),
  (77, [2, 0, 6, 3, 5]),
  (11, [2, 0, 3, 5, 7]),
  (13, [0, 2, 3, 6, 7]),
  (77, [2, 0, 6, 4, 5]),
  (11, [2, 0, 4, 5, 7]),
  (13, [0, 2, 4, 6, 7]),
  (13, [0, 2, 5, 6, 7]),
  (1, [0, 6, 3, 4, 5]),
  (0, [0, 3, 4, 5, 7]),
  (1, [0, 6, 3, 4, 7]),
  (1, [0, 6, 3, 5, 7]),
  (1, [0, 6, 4, 5, 7]),
  (222, [1, 2, 3, 4, 5]),
  (30, [1, 2, 3, 4, 6]),
  (30, [1, 2, 3, 4, 7]),
  (30, [1, 2, 3, 5, 6]),
  (30, [1, 2, 3, 5, 7]),
  (3, [3, 1, 2, 6, 7]),
  (30, [1, 2, 4, 5, 6]),
  (30, [1, 2, 4, 5, 7]),
  (3, [4, 1, 2, 6, 7]),
  (3, [5, 1, 2, 6, 7]),
  (11, [1, 3, 4, 5, 6]),
  (11, [1, 3, 4, 5, 7]),
  (3, [1, 3, 4, 6, 7]),
  (3, [1, 3, 5, 6, 7]),
  (3, [1, 4, 5, 6, 7]),
  (11, [2, 3, 4, 5, 6]),
  (11, [2, 3, 4, 5, 7]),
  (3, [2, 3, 4, 6, 7]),
  (3, [2, 3, 5, 6, 7]),
  (3, [2, 4, 5, 6, 7]),
  (0, [3, 4, 5, 6, 7])
]
theorem tagsOK327_5 : checkFootprintTags host327 5 tags327_5 = true := by decide +kernel
theorem tagLabelsOK327_5 : checkTagLabels models5 tags327_5 = true := by decide +kernel

def tags327_6 : List (RootTag 8) := [
  (3294, [1, 2, 0, 3, 4, 5]),
  (3302, [1, 2, 0, 6, 3, 4]),
  (222, [1, 2, 0, 3, 4, 7]),
  (3302, [1, 2, 0, 6, 3, 5]),
  (222, [1, 2, 0, 3, 5, 7]),
  (94, [0, 3, 1, 2, 6, 7]),
  (3302, [1, 2, 0, 6, 4, 5]),
  (222, [1, 2, 0, 4, 5, 7]),
  (94, [0, 4, 1, 2, 6, 7]),
  (94, [0, 5, 1, 2, 6, 7]),
  (1101, [1, 0, 6, 3, 4, 5]),
  (75, [1, 0, 3, 4, 5, 7]),
  (77, [1, 0, 6, 3, 4, 7]),
  (77, [1, 0, 6, 3, 5, 7]),
  (77, [1, 0, 6, 4, 5, 7]),
  (1101, [2, 0, 6, 3, 4, 5]),
  (75, [2, 0, 3, 4, 5, 7]),
  (77, [2, 0, 6, 3, 4, 7]),
  (77, [2, 0, 6, 3, 5, 7]),
  (77, [2, 0, 6, 4, 5, 7]),
  (1, [0, 6, 3, 4, 5, 7]),
  (222, [1, 2, 3, 4, 5, 6]),
  (222, [1, 2, 3, 4, 5, 7]),
  (30, [1, 2, 3, 4, 6, 7]),
  (30, [1, 2, 3, 5, 6, 7]),
  (30, [1, 2, 4, 5, 6, 7]),
  (11, [1, 3, 4, 5, 6, 7]),
  (11, [2, 3, 4, 5, 6, 7])
]
theorem tagsOK327_6 : checkFootprintTags host327 6 tags327_6 = true := by decide +kernel
theorem tagLabelsOK327_6 : checkTagLabels models6 tags327_6 = true := by decide +kernel

theorem valueTagged327_0 : bTagged0 host327 tags327_4 tags327_5 tags327_6 = 7128378611251200000000000 := by decide +kernel
theorem valueTagged327_1 : bTagged1 host327 tags327_4 tags327_5 tags327_6 = -180419690496000000000000 := by decide +kernel
theorem valueTagged327_2 : bTagged2 host327 tags327_4 tags327_5 tags327_6 = 1169791585344000000000000 := by decide +kernel
theorem valueTagged327_3 : bTagged3 host327 tags327_4 tags327_5 tags327_6 = 5126162240533683716814720 := by decide +kernel
theorem valueTagged327_4 : bTagged4 host327 tags327_4 tags327_5 tags327_6 = 0 := by decide +kernel
theorem valueTagged327_5 : bTagged5 host327 tags327_4 tags327_5 tags327_6 = -2568179652833200156588800 := by decide +kernel
theorem valueTagged327_6 : bTagged6 host327 tags327_4 tags327_5 tags327_6 = -25830623559256959782361600 := by decide +kernel
theorem valueTagged327_7 : bTagged7 host327 tags327_4 tags327_5 tags327_6 = 8424297419459633909740800 := by decide +kernel
theorem valueTagged327_8 : bTagged8 host327 tags327_4 tags327_5 tags327_6 = 0 := by decide +kernel
theorem valueTagged327_9 : bTagged9 host327 tags327_4 tags327_5 tags327_6 = 0 := by decide +kernel
theorem valueTagged327_10 : bTagged10 host327 tags327_4 tags327_5 tags327_6 = -3629511746765597902694400 := by decide +kernel
theorem valueTagged327_11 : bTagged11 host327 tags327_4 tags327_5 tags327_6 = 0 := by decide +kernel
theorem valueTagged327_12 : bTagged12 host327 tags327_4 tags327_5 tags327_6 = -15434575224696726830409600 := by decide +kernel
theorem valueTagged327_13 : bTagged13 host327 tags327_4 tags327_5 tags327_6 = 1173082588416000000000000 := by decide +kernel
theorem valueTagged327_14 : bTagged14 host327 tags327_4 tags327_5 tags327_6 = 12093541146019140053342400 := by decide +kernel
theorem valueTagged327_15 : bTagged15 host327 tags327_4 tags327_5 tags327_6 = 11509903973674300660473600 := by decide +kernel
theorem valueTagged327_16 : bTagged16 host327 tags327_4 tags327_5 tags327_6 = 0 := by decide +kernel
theorem valueTagged327_17 : bTagged17 host327 tags327_4 tags327_5 tags327_6 = -353088155559644402846400 := by decide +kernel
theorem valueTagged327_18 : bTagged18 host327 tags327_4 tags327_5 tags327_6 = -1137161385268879101451200 := by decide +kernel
theorem valueTagged327_19 : bTagged19 host327 tags327_4 tags327_5 tags327_6 = 2450066943303898777512960 := by decide +kernel
end Erdos23Certificate103R1H8Core
