import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags214_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (11, [0, 1, 2, 5]),
  (11, [0, 1, 2, 6]),
  (13, [0, 1, 7, 2]),
  (13, [0, 1, 3, 4]),
  (13, [0, 1, 3, 5]),
  (13, [0, 1, 3, 6]),
  (11, [1, 0, 3, 7]),
  (11, [0, 1, 4, 5]),
  (11, [0, 1, 4, 6]),
  (13, [0, 1, 7, 4]),
  (11, [0, 1, 5, 6]),
  (13, [0, 1, 7, 5]),
  (13, [0, 1, 7, 6]),
  (13, [0, 2, 3, 4]),
  (13, [0, 2, 3, 5]),
  (13, [0, 2, 3, 6]),
  (3, [2, 0, 3, 7]),
  (11, [0, 2, 4, 5]),
  (11, [0, 2, 4, 6]),
  (3, [0, 2, 4, 7]),
  (11, [0, 2, 5, 6]),
  (3, [0, 2, 5, 7]),
  (3, [0, 2, 6, 7]),
  (3, [0, 4, 5, 3]),
  (3, [0, 4, 6, 3]),
  (1, [0, 4, 3, 7]),
  (3, [0, 5, 6, 3]),
  (1, [0, 5, 3, 7]),
  (1, [0, 6, 3, 7]),
  (11, [0, 4, 5, 6]),
  (3, [0, 4, 5, 7]),
  (3, [0, 4, 6, 7]),
  (3, [0, 5, 6, 7]),
  (3, [3, 1, 2, 4]),
  (3, [3, 1, 2, 5]),
  (3, [3, 1, 2, 6]),
  (13, [1, 3, 2, 7]),
  (0, [1, 2, 4, 5]),
  (0, [1, 2, 4, 6]),
  (1, [1, 7, 2, 4]),
  (0, [1, 2, 5, 6]),
  (1, [1, 7, 2, 5]),
  (1, [1, 7, 2, 6]),
  (1, [1, 3, 4, 5]),
  (1, [1, 3, 4, 6]),
  (3, [1, 3, 7, 4]),
  (1, [1, 3, 5, 6]),
  (3, [1, 3, 7, 5]),
  (3, [1, 3, 7, 6]),
  (0, [1, 4, 5, 6]),
  (1, [1, 7, 4, 5]),
  (1, [1, 7, 4, 6]),
  (1, [1, 7, 5, 6]),
  (1, [2, 3, 4, 5]),
  (1, [2, 3, 4, 6]),
  (1, [2, 3, 4, 7]),
  (1, [2, 3, 5, 6]),
  (1, [2, 3, 5, 7]),
  (1, [2, 3, 6, 7]),
  (0, [2, 4, 5, 6]),
  (0, [2, 4, 5, 7]),
  (0, [2, 4, 6, 7]),
  (0, [2, 5, 6, 7]),
  (0, [3, 4, 5, 6]),
  (0, [3, 4, 5, 7]),
  (0, [3, 4, 6, 7]),
  (0, [3, 5, 6, 7]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK214_4 : checkFootprintTags host214 4 tags214_4 = true := by decide +kernel
theorem tagLabelsOK214_4 : checkTagLabels models4 tags214_4 = true := by decide +kernel

def tags214_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [0, 3, 1, 2, 5]),
  (94, [0, 3, 1, 2, 6]),
  (94, [1, 2, 0, 3, 7]),
  (75, [0, 1, 2, 4, 5]),
  (75, [0, 1, 2, 4, 6]),
  (77, [0, 1, 7, 2, 4]),
  (75, [0, 1, 2, 5, 6]),
  (77, [0, 1, 7, 2, 5]),
  (77, [0, 1, 7, 2, 6]),
  (77, [0, 1, 3, 4, 5]),
  (77, [0, 1, 3, 4, 6]),
  (77, [1, 0, 4, 3, 7]),
  (77, [0, 1, 3, 5, 6]),
  (77, [1, 0, 5, 3, 7]),
  (77, [1, 0, 6, 3, 7]),
  (75, [0, 1, 4, 5, 6]),
  (77, [0, 1, 7, 4, 5]),
  (77, [0, 1, 7, 4, 6]),
  (77, [0, 1, 7, 5, 6]),
  (77, [0, 2, 3, 4, 5]),
  (77, [0, 2, 3, 4, 6]),
  (13, [0, 2, 3, 4, 7]),
  (77, [0, 2, 3, 5, 6]),
  (13, [0, 2, 3, 5, 7]),
  (13, [0, 2, 3, 6, 7]),
  (75, [0, 2, 4, 5, 6]),
  (11, [0, 2, 4, 5, 7]),
  (11, [0, 2, 4, 6, 7]),
  (11, [0, 2, 5, 6, 7]),
  (11, [0, 4, 5, 6, 3]),
  (3, [0, 4, 5, 3, 7]),
  (3, [0, 4, 6, 3, 7]),
  (3, [0, 5, 6, 3, 7]),
  (11, [0, 4, 5, 6, 7]),
  (3, [3, 1, 2, 4, 5]),
  (3, [3, 1, 2, 4, 6]),
  (13, [1, 3, 2, 7, 4]),
  (3, [3, 1, 2, 5, 6]),
  (13, [1, 3, 2, 7, 5]),
  (13, [1, 3, 2, 7, 6]),
  (0, [1, 2, 4, 5, 6]),
  (1, [1, 7, 2, 4, 5]),
  (1, [1, 7, 2, 4, 6]),
  (1, [1, 7, 2, 5, 6]),
  (1, [1, 3, 4, 5, 6]),
  (3, [1, 3, 7, 4, 5]),
  (3, [1, 3, 7, 4, 6]),
  (3, [1, 3, 7, 5, 6]),
  (1, [1, 7, 4, 5, 6]),
  (1, [2, 3, 4, 5, 6]),
  (1, [2, 3, 4, 5, 7]),
  (1, [2, 3, 4, 6, 7]),
  (1, [2, 3, 5, 6, 7]),
  (0, [2, 4, 5, 6, 7]),
  (0, [3, 4, 5, 6, 7])
]
theorem tagsOK214_5 : checkFootprintTags host214 5 tags214_5 = true := by decide +kernel
theorem tagLabelsOK214_5 : checkTagLabels models5 tags214_5 = true := by decide +kernel

def tags214_6 : List (RootTag 8) := [
  (1118, [0, 3, 1, 2, 4, 5]),
  (1118, [0, 3, 1, 2, 4, 6]),
  (1197, [0, 1, 3, 2, 7, 4]),
  (1118, [0, 3, 1, 2, 5, 6]),
  (1197, [0, 1, 3, 2, 7, 5]),
  (1197, [0, 1, 3, 2, 7, 6]),
  (1099, [0, 1, 2, 4, 5, 6]),
  (1101, [0, 1, 7, 2, 4, 5]),
  (1101, [0, 1, 7, 2, 4, 6]),
  (1101, [0, 1, 7, 2, 5, 6]),
  (1101, [0, 1, 3, 4, 5, 6]),
  (1109, [0, 1, 3, 7, 4, 5]),
  (1109, [0, 1, 3, 7, 4, 6]),
  (1109, [0, 1, 3, 7, 5, 6]),
  (1101, [0, 1, 7, 4, 5, 6]),
  (1101, [0, 2, 3, 4, 5, 6]),
  (77, [0, 2, 3, 4, 5, 7]),
  (77, [0, 2, 3, 4, 6, 7]),
  (77, [0, 2, 3, 5, 6, 7]),
  (75, [0, 2, 4, 5, 6, 7]),
  (11, [0, 4, 5, 6, 3, 7]),
  (3, [3, 1, 2, 4, 5, 6]),
  (13, [1, 3, 2, 7, 4, 5]),
  (13, [1, 3, 2, 7, 4, 6]),
  (13, [1, 3, 2, 7, 5, 6]),
  (1, [1, 7, 2, 4, 5, 6]),
  (3, [1, 3, 7, 4, 5, 6]),
  (1, [2, 3, 4, 5, 6, 7])
]
theorem tagsOK214_6 : checkFootprintTags host214 6 tags214_6 = true := by decide +kernel
theorem tagLabelsOK214_6 : checkTagLabels models6 tags214_6 = true := by decide +kernel

theorem valueTagged214_0 : bTagged0 host214 tags214_4 tags214_5 tags214_6 = 1463290421414400000000000 := by decide +kernel
theorem valueTagged214_1 : bTagged1 host214 tags214_4 tags214_5 tags214_6 = -512655949824000000000000 := by decide +kernel
theorem valueTagged214_2 : bTagged2 host214 tags214_4 tags214_5 tags214_6 = 1707183151200000000000000 := by decide +kernel
theorem valueTagged214_3 : bTagged3 host214 tags214_4 tags214_5 tags214_6 = 0 := by decide +kernel
theorem valueTagged214_4 : bTagged4 host214 tags214_4 tags214_5 tags214_6 = 0 := by decide +kernel
theorem valueTagged214_5 : bTagged5 host214 tags214_4 tags214_5 tags214_6 = 132219311387625361497600 := by decide +kernel
theorem valueTagged214_6 : bTagged6 host214 tags214_4 tags214_5 tags214_6 = -8284645047539975956444800 := by decide +kernel
theorem valueTagged214_7 : bTagged7 host214 tags214_4 tags214_5 tags214_6 = 2283803625121588556784000 := by decide +kernel
theorem valueTagged214_8 : bTagged8 host214 tags214_4 tags214_5 tags214_6 = -7076624757800318785440000 := by decide +kernel
theorem valueTagged214_9 : bTagged9 host214 tags214_4 tags214_5 tags214_6 = 0 := by decide +kernel
theorem valueTagged214_10 : bTagged10 host214 tags214_4 tags214_5 tags214_6 = 0 := by decide +kernel
theorem valueTagged214_11 : bTagged11 host214 tags214_4 tags214_5 tags214_6 = 16122542508190135926374400 := by decide +kernel
theorem valueTagged214_12 : bTagged12 host214 tags214_4 tags214_5 tags214_6 = 0 := by decide +kernel
theorem valueTagged214_13 : bTagged13 host214 tags214_4 tags214_5 tags214_6 = 0 := by decide +kernel
theorem valueTagged214_14 : bTagged14 host214 tags214_4 tags214_5 tags214_6 = -2984101392724004739232800 := by decide +kernel
theorem valueTagged214_15 : bTagged15 host214 tags214_4 tags214_5 tags214_6 = 0 := by decide +kernel
theorem valueTagged214_16 : bTagged16 host214 tags214_4 tags214_5 tags214_6 = -774261631526400000000000 := by decide +kernel
theorem valueTagged214_17 : bTagged17 host214 tags214_4 tags214_5 tags214_6 = 65538884215501198332480 := by decide +kernel
theorem valueTagged214_18 : bTagged18 host214 tags214_4 tags214_5 tags214_6 = -311081611384934149132800 := by decide +kernel
theorem valueTagged214_19 : bTagged19 host214 tags214_4 tags214_5 tags214_6 = -1889465273878011323254080 := by decide +kernel
end Erdos23Certificate103R1H8Core
