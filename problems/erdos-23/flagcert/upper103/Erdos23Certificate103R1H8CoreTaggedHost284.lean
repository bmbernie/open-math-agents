import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags284_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (13, [0, 1, 5, 2]),
  (30, [0, 6, 1, 2]),
  (3, [0, 1, 2, 7]),
  (13, [0, 1, 3, 4]),
  (11, [1, 0, 3, 5]),
  (11, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (30, [0, 5, 1, 4]),
  (13, [0, 1, 6, 4]),
  (3, [0, 1, 4, 7]),
  (11, [1, 0, 5, 6]),
  (13, [1, 5, 7, 0]),
  (3, [1, 0, 6, 7]),
  (13, [0, 2, 3, 4]),
  (3, [2, 0, 3, 5]),
  (11, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (13, [0, 4, 5, 2]),
  (13, [0, 2, 6, 4]),
  (3, [0, 2, 4, 7]),
  (3, [2, 0, 6, 5]),
  (12, [0, 5, 7, 2]),
  (3, [2, 0, 6, 7]),
  (3, [4, 0, 5, 3]),
  (1, [0, 4, 3, 6]),
  (1, [0, 4, 3, 7]),
  (0, [0, 3, 5, 6]),
  (1, [5, 7, 0, 3]),
  (0, [0, 3, 6, 7]),
  (3, [4, 0, 5, 6]),
  (13, [4, 5, 7, 0]),
  (1, [0, 4, 6, 7]),
  (1, [5, 7, 0, 6]),
  (3, [3, 1, 2, 4]),
  (13, [1, 3, 2, 5]),
  (30, [1, 2, 3, 6]),
  (3, [3, 1, 2, 7]),
  (3, [5, 1, 4, 2]),
  (3, [6, 1, 2, 4]),
  (0, [1, 2, 4, 7]),
  (13, [1, 6, 2, 5]),
  (3, [5, 1, 7, 2]),
  (3, [6, 1, 2, 7]),
  (13, [1, 5, 4, 3]),
  (3, [1, 3, 6, 4]),
  (1, [1, 3, 4, 7]),
  (11, [1, 3, 5, 6]),
  (13, [1, 5, 7, 3]),
  (3, [1, 3, 6, 7]),
  (13, [1, 5, 4, 6]),
  (11, [5, 1, 4, 7]),
  (1, [1, 6, 4, 7]),
  (13, [1, 5, 7, 6]),
  (12, [2, 4, 5, 3]),
  (3, [2, 3, 6, 4]),
  (1, [2, 3, 4, 7]),
  (3, [2, 3, 6, 5]),
  (12, [2, 5, 7, 3]),
  (3, [2, 3, 6, 7]),
  (12, [2, 4, 5, 6]),
  (3, [5, 4, 7, 2]),
  (1, [2, 6, 4, 7]),
  (12, [2, 5, 7, 6]),
  (1, [4, 5, 3, 6]),
  (3, [5, 4, 7, 3]),
  (0, [3, 4, 6, 7]),
  (1, [5, 7, 3, 6]),
  (3, [5, 4, 7, 6])
]
theorem tagsOK284_4 : checkFootprintTags host284 4 tags284_4 = true := by decide +kernel
theorem tagLabelsOK284_4 : checkTagLabels models4 tags284_4 = true := by decide +kernel

def tags284_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [1, 2, 0, 3, 5]),
  (222, [1, 2, 0, 3, 6]),
  (30, [0, 3, 1, 2, 7]),
  (94, [0, 5, 1, 4, 2]),
  (94, [0, 6, 1, 2, 4]),
  (11, [0, 1, 2, 4, 7]),
  (94, [1, 2, 0, 6, 5]),
  (86, [0, 5, 1, 7, 2]),
  (30, [0, 6, 1, 2, 7]),
  (94, [1, 4, 0, 5, 3]),
  (77, [1, 0, 4, 3, 6]),
  (13, [0, 1, 3, 4, 7]),
  (75, [1, 0, 3, 5, 6]),
  (77, [1, 5, 7, 0, 3]),
  (11, [1, 0, 3, 6, 7]),
  (94, [1, 4, 0, 5, 6]),
  (94, [5, 0, 1, 4, 7]),
  (13, [0, 1, 6, 4, 7]),
  (77, [1, 5, 7, 0, 6]),
  (86, [2, 4, 0, 5, 3]),
  (77, [2, 0, 4, 3, 6]),
  (13, [0, 2, 3, 4, 7]),
  (11, [2, 0, 3, 6, 5]),
  (76, [2, 5, 7, 0, 3]),
  (11, [2, 0, 3, 6, 7]),
  (86, [2, 4, 0, 5, 6]),
  (86, [0, 5, 4, 7, 2]),
  (13, [0, 2, 6, 4, 7]),
  (76, [2, 5, 7, 0, 6]),
  (3, [4, 0, 5, 3, 6]),
  (13, [4, 5, 7, 0, 3]),
  (1, [0, 4, 3, 6, 7]),
  (1, [5, 7, 0, 3, 6]),
  (13, [4, 5, 7, 0, 6]),
  (86, [3, 5, 1, 4, 2]),
  (30, [1, 2, 3, 6, 4]),
  (3, [3, 1, 2, 4, 7]),
  (94, [1, 2, 3, 6, 5]),
  (86, [3, 5, 1, 7, 2]),
  (30, [1, 2, 3, 6, 7]),
  (86, [5, 6, 1, 2, 4]),
  (11, [5, 1, 4, 7, 2]),
  (3, [6, 1, 2, 4, 7]),
  (86, [5, 6, 1, 2, 7]),
  (77, [1, 5, 4, 3, 6]),
  (77, [5, 1, 3, 4, 7]),
  (3, [1, 3, 6, 4, 7]),
  (77, [1, 5, 7, 3, 6]),
  (77, [5, 1, 6, 4, 7]),
  (76, [2, 4, 5, 3, 6]),
  (76, [5, 2, 3, 4, 7]),
  (3, [2, 3, 6, 4, 7]),
  (76, [2, 5, 7, 3, 6]),
  (76, [5, 2, 6, 4, 7]),
  (3, [5, 4, 7, 3, 6])
]
theorem tagsOK284_5 : checkFootprintTags host284 5 tags284_5 = true := by decide +kernel
theorem tagLabelsOK284_5 : checkTagLabels models5 tags284_5 = true := by decide +kernel

def tags284_6 : List (RootTag 8) := [
  (3448, [0, 3, 5, 1, 4, 2]),
  (3302, [1, 2, 0, 4, 3, 6]),
  (94, [0, 3, 1, 2, 4, 7]),
  (1246, [1, 2, 0, 3, 6, 5]),
  (3298, [1, 2, 5, 7, 0, 3]),
  (222, [1, 2, 0, 3, 6, 7]),
  (3448, [0, 5, 6, 1, 2, 4]),
  (1182, [0, 5, 1, 4, 7, 2]),
  (94, [0, 6, 1, 2, 4, 7]),
  (3298, [1, 2, 5, 7, 0, 6]),
  (1118, [1, 4, 0, 5, 3, 6]),
  (1197, [1, 5, 4, 0, 7, 3]),
  (77, [1, 0, 4, 3, 6, 7]),
  (1101, [1, 5, 7, 0, 3, 6]),
  (1197, [1, 5, 4, 0, 7, 6]),
  (1110, [2, 4, 0, 5, 3, 6]),
  (1196, [2, 5, 4, 0, 7, 3]),
  (77, [2, 0, 4, 3, 6, 7]),
  (1100, [2, 5, 7, 0, 3, 6]),
  (1196, [2, 5, 4, 0, 7, 6]),
  (13, [4, 5, 7, 0, 3, 6]),
  (3298, [1, 2, 5, 4, 3, 6]),
  (1110, [5, 3, 1, 2, 4, 7]),
  (30, [1, 2, 3, 6, 4, 7]),
  (3298, [1, 2, 5, 7, 3, 6]),
  (1110, [5, 6, 1, 2, 4, 7]),
  (1109, [1, 5, 4, 7, 3, 6]),
  (1108, [2, 5, 4, 7, 3, 6])
]
theorem tagsOK284_6 : checkFootprintTags host284 6 tags284_6 = true := by decide +kernel
theorem tagLabelsOK284_6 : checkTagLabels models6 tags284_6 = true := by decide +kernel

theorem valueTagged284_0 : bTagged0 host284 tags284_4 tags284_5 tags284_6 = 4168963925452800000000000 := by decide +kernel
theorem valueTagged284_1 : bTagged1 host284 tags284_4 tags284_5 tags284_6 = 0 := by decide +kernel
theorem valueTagged284_2 : bTagged2 host284 tags284_4 tags284_5 tags284_6 = -400251951648000000000000 := by decide +kernel
theorem valueTagged284_3 : bTagged3 host284 tags284_4 tags284_5 tags284_6 = -833067216370827908657760 := by decide +kernel
theorem valueTagged284_4 : bTagged4 host284 tags284_4 tags284_5 tags284_6 = 0 := by decide +kernel
theorem valueTagged284_5 : bTagged5 host284 tags284_4 tags284_5 tags284_6 = 0 := by decide +kernel
theorem valueTagged284_6 : bTagged6 host284 tags284_4 tags284_5 tags284_6 = -435502212450135261120000 := by decide +kernel
theorem valueTagged284_7 : bTagged7 host284 tags284_4 tags284_5 tags284_6 = -1334021961846942524131200 := by decide +kernel
theorem valueTagged284_8 : bTagged8 host284 tags284_4 tags284_5 tags284_6 = 322803811959224791276800 := by decide +kernel
theorem valueTagged284_9 : bTagged9 host284 tags284_4 tags284_5 tags284_6 = 657966284397923235379200 := by decide +kernel
theorem valueTagged284_10 : bTagged10 host284 tags284_4 tags284_5 tags284_6 = -7355801992587451502112000 := by decide +kernel
theorem valueTagged284_11 : bTagged11 host284 tags284_4 tags284_5 tags284_6 = -4016395881776059008307200 := by decide +kernel
theorem valueTagged284_12 : bTagged12 host284 tags284_4 tags284_5 tags284_6 = 9360811809556172962876800 := by decide +kernel
theorem valueTagged284_13 : bTagged13 host284 tags284_4 tags284_5 tags284_6 = 0 := by decide +kernel
theorem valueTagged284_14 : bTagged14 host284 tags284_4 tags284_5 tags284_6 = -1971151941981479259340800 := by decide +kernel
theorem valueTagged284_15 : bTagged15 host284 tags284_4 tags284_5 tags284_6 = -778790725606091224886400 := by decide +kernel
theorem valueTagged284_16 : bTagged16 host284 tags284_4 tags284_5 tags284_6 = 4357927182169020866457600 := by decide +kernel
theorem valueTagged284_17 : bTagged17 host284 tags284_4 tags284_5 tags284_6 = -117598988134005606882240 := by decide +kernel
theorem valueTagged284_18 : bTagged18 host284 tags284_4 tags284_5 tags284_6 = -171271893918959034120960 := by decide +kernel
theorem valueTagged284_19 : bTagged19 host284 tags284_4 tags284_5 tags284_6 = -1512870311278465152578880 := by decide +kernel
end Erdos23Certificate103R1H8Core
