import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags300_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (30, [0, 4, 1, 2]),
  (11, [0, 1, 2, 5]),
  (11, [0, 1, 2, 6]),
  (13, [0, 1, 7, 2]),
  (11, [1, 0, 3, 4]),
  (13, [0, 1, 3, 5]),
  (13, [0, 1, 3, 6]),
  (11, [1, 0, 3, 7]),
  (13, [0, 1, 4, 5]),
  (13, [0, 1, 4, 6]),
  (11, [1, 0, 4, 7]),
  (11, [0, 1, 5, 6]),
  (13, [0, 1, 7, 5]),
  (13, [0, 1, 7, 6]),
  (11, [2, 0, 3, 4]),
  (13, [0, 2, 3, 5]),
  (13, [0, 2, 3, 6]),
  (3, [2, 0, 3, 7]),
  (13, [0, 2, 4, 5]),
  (13, [0, 2, 4, 6]),
  (3, [2, 0, 4, 7]),
  (11, [0, 2, 5, 6]),
  (3, [0, 2, 5, 7]),
  (3, [0, 2, 6, 7]),
  (1, [0, 5, 3, 4]),
  (1, [0, 6, 3, 4]),
  (0, [0, 3, 4, 7]),
  (3, [0, 5, 6, 3]),
  (1, [0, 5, 3, 7]),
  (1, [0, 6, 3, 7]),
  (3, [0, 5, 6, 4]),
  (1, [0, 5, 4, 7]),
  (1, [0, 6, 4, 7]),
  (3, [0, 5, 6, 7]),
  (30, [1, 2, 3, 4]),
  (3, [3, 1, 2, 5]),
  (3, [3, 1, 2, 6]),
  (13, [1, 3, 2, 7]),
  (3, [4, 1, 2, 5]),
  (3, [4, 1, 2, 6]),
  (13, [1, 4, 2, 7]),
  (0, [1, 2, 5, 6]),
  (1, [1, 7, 2, 5]),
  (1, [1, 7, 2, 6]),
  (3, [1, 3, 4, 5]),
  (3, [1, 3, 4, 6]),
  (11, [1, 3, 4, 7]),
  (1, [1, 3, 5, 6]),
  (3, [1, 3, 7, 5]),
  (3, [1, 3, 7, 6]),
  (1, [1, 4, 5, 6]),
  (3, [1, 4, 7, 5]),
  (3, [1, 4, 7, 6]),
  (1, [1, 7, 5, 6]),
  (3, [2, 3, 4, 5]),
  (3, [2, 3, 4, 6]),
  (3, [2, 3, 4, 7]),
  (1, [2, 3, 5, 6]),
  (1, [2, 3, 5, 7]),
  (1, [2, 3, 6, 7]),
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
theorem tagsOK300_4 : checkFootprintTags host300 4 tags300_4 = true := by decide +kernel
theorem tagLabelsOK300_4 : checkTagLabels models4 tags300_4 = true := by decide +kernel

def tags300_5 : List (RootTag 8) := [
  (222, [1, 2, 0, 3, 4]),
  (94, [0, 3, 1, 2, 5]),
  (94, [0, 3, 1, 2, 6]),
  (94, [1, 2, 0, 3, 7]),
  (94, [0, 4, 1, 2, 5]),
  (94, [0, 4, 1, 2, 6]),
  (94, [1, 2, 0, 4, 7]),
  (75, [0, 1, 2, 5, 6]),
  (77, [0, 1, 7, 2, 5]),
  (77, [0, 1, 7, 2, 6]),
  (77, [1, 0, 5, 3, 4]),
  (77, [1, 0, 6, 3, 4]),
  (75, [1, 0, 3, 4, 7]),
  (77, [0, 1, 3, 5, 6]),
  (77, [1, 0, 5, 3, 7]),
  (77, [1, 0, 6, 3, 7]),
  (77, [0, 1, 4, 5, 6]),
  (77, [1, 0, 5, 4, 7]),
  (77, [1, 0, 6, 4, 7]),
  (77, [0, 1, 7, 5, 6]),
  (77, [2, 0, 5, 3, 4]),
  (77, [2, 0, 6, 3, 4]),
  (11, [2, 0, 3, 4, 7]),
  (77, [0, 2, 3, 5, 6]),
  (13, [0, 2, 3, 5, 7]),
  (13, [0, 2, 3, 6, 7]),
  (77, [0, 2, 4, 5, 6]),
  (13, [0, 2, 4, 5, 7]),
  (13, [0, 2, 4, 6, 7]),
  (11, [0, 2, 5, 6, 7]),
  (3, [0, 5, 6, 3, 4]),
  (1, [0, 5, 3, 4, 7]),
  (1, [0, 6, 3, 4, 7]),
  (3, [0, 5, 6, 3, 7]),
  (3, [0, 5, 6, 4, 7]),
  (30, [1, 2, 3, 4, 5]),
  (30, [1, 2, 3, 4, 6]),
  (94, [1, 2, 3, 4, 7]),
  (3, [3, 1, 2, 5, 6]),
  (13, [1, 3, 2, 7, 5]),
  (13, [1, 3, 2, 7, 6]),
  (3, [4, 1, 2, 5, 6]),
  (13, [1, 4, 2, 7, 5]),
  (13, [1, 4, 2, 7, 6]),
  (1, [1, 7, 2, 5, 6]),
  (3, [1, 3, 4, 5, 6]),
  (11, [1, 3, 4, 7, 5]),
  (11, [1, 3, 4, 7, 6]),
  (3, [1, 3, 7, 5, 6]),
  (3, [1, 4, 7, 5, 6]),
  (3, [2, 3, 4, 5, 6]),
  (3, [2, 3, 4, 5, 7]),
  (3, [2, 3, 4, 6, 7]),
  (1, [2, 3, 5, 6, 7]),
  (1, [2, 4, 5, 6, 7]),
  (0, [3, 4, 5, 6, 7])
]
theorem tagsOK300_5 : checkFootprintTags host300 5 tags300_5 = true := by decide +kernel
theorem tagLabelsOK300_5 : checkTagLabels models5 tags300_5 = true := by decide +kernel

def tags300_6 : List (RootTag 8) := [
  (3302, [1, 2, 0, 5, 3, 4]),
  (3302, [1, 2, 0, 6, 3, 4]),
  (1246, [1, 2, 0, 3, 4, 7]),
  (1118, [0, 3, 1, 2, 5, 6]),
  (1197, [0, 1, 3, 2, 7, 5]),
  (1197, [0, 1, 3, 2, 7, 6]),
  (1118, [0, 4, 1, 2, 5, 6]),
  (1197, [0, 1, 4, 2, 7, 5]),
  (1197, [0, 1, 4, 2, 7, 6]),
  (1101, [0, 1, 7, 2, 5, 6]),
  (1109, [0, 1, 3, 4, 5, 6]),
  (1101, [1, 0, 5, 3, 4, 7]),
  (1101, [1, 0, 6, 3, 4, 7]),
  (1109, [0, 1, 3, 7, 5, 6]),
  (1109, [0, 1, 4, 7, 5, 6]),
  (1109, [0, 2, 3, 4, 5, 6]),
  (77, [2, 0, 5, 3, 4, 7]),
  (77, [2, 0, 6, 3, 4, 7]),
  (77, [0, 2, 3, 5, 6, 7]),
  (77, [0, 2, 4, 5, 6, 7]),
  (3, [0, 5, 6, 3, 4, 7]),
  (30, [1, 2, 3, 4, 5, 6]),
  (94, [1, 2, 3, 4, 7, 5]),
  (94, [1, 2, 3, 4, 7, 6]),
  (13, [1, 3, 2, 7, 5, 6]),
  (13, [1, 4, 2, 7, 5, 6]),
  (11, [1, 3, 4, 7, 5, 6]),
  (3, [2, 3, 4, 5, 6, 7])
]
theorem tagsOK300_6 : checkFootprintTags host300 6 tags300_6 = true := by decide +kernel
theorem tagLabelsOK300_6 : checkTagLabels models6 tags300_6 = true := by decide +kernel

theorem valueTagged300_0 : bTagged0 host300 tags300_4 tags300_5 tags300_6 = 3278371251110400000000000 := by decide +kernel
theorem valueTagged300_1 : bTagged1 host300 tags300_4 tags300_5 tags300_6 = -464250667008000000000000 := by decide +kernel
theorem valueTagged300_2 : bTagged2 host300 tags300_4 tags300_5 tags300_6 = 1169791585344000000000000 := by decide +kernel
theorem valueTagged300_3 : bTagged3 host300 tags300_4 tags300_5 tags300_6 = 1623908757523460019590880 := by decide +kernel
theorem valueTagged300_4 : bTagged4 host300 tags300_4 tags300_5 tags300_6 = 0 := by decide +kernel
theorem valueTagged300_5 : bTagged5 host300 tags300_4 tags300_5 tags300_6 = 5052656057462727808972800 := by decide +kernel
theorem valueTagged300_6 : bTagged6 host300 tags300_4 tags300_5 tags300_6 = -14714594061141163256064000 := by decide +kernel
theorem valueTagged300_7 : bTagged7 host300 tags300_4 tags300_5 tags300_6 = 5406790050485976754944000 := by decide +kernel
theorem valueTagged300_8 : bTagged8 host300 tags300_4 tags300_5 tags300_6 = 15152975777900105366227200 := by decide +kernel
theorem valueTagged300_9 : bTagged9 host300 tags300_4 tags300_5 tags300_6 = 0 := by decide +kernel
theorem valueTagged300_10 : bTagged10 host300 tags300_4 tags300_5 tags300_6 = 1623058379712000000000000 := by decide +kernel
theorem valueTagged300_11 : bTagged11 host300 tags300_4 tags300_5 tags300_6 = -12994488798200371971648000 := by decide +kernel
theorem valueTagged300_12 : bTagged12 host300 tags300_4 tags300_5 tags300_6 = -3071296693488814802150400 := by decide +kernel
theorem valueTagged300_13 : bTagged13 host300 tags300_4 tags300_5 tags300_6 = 0 := by decide +kernel
theorem valueTagged300_14 : bTagged14 host300 tags300_4 tags300_5 tags300_6 = 0 := by decide +kernel
theorem valueTagged300_15 : bTagged15 host300 tags300_4 tags300_5 tags300_6 = 1322364825736032461875200 := by decide +kernel
theorem valueTagged300_16 : bTagged16 host300 tags300_4 tags300_5 tags300_6 = 0 := by decide +kernel
theorem valueTagged300_17 : bTagged17 host300 tags300_4 tags300_5 tags300_6 = 764961614936156689584000 := by decide +kernel
theorem valueTagged300_18 : bTagged18 host300 tags300_4 tags300_5 tags300_6 = -1465301544675973300560000 := by decide +kernel
theorem valueTagged300_19 : bTagged19 host300 tags300_4 tags300_5 tags300_6 = -2743249217979488697841920 := by decide +kernel
end Erdos23Certificate103R1H8Core
