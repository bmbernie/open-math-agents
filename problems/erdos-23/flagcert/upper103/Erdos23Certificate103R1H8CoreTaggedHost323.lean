import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags323_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (30, [0, 4, 1, 2]),
  (13, [0, 1, 5, 2]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (11, [1, 0, 3, 4]),
  (11, [1, 0, 3, 5]),
  (3, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (11, [1, 0, 4, 5]),
  (3, [1, 0, 4, 6]),
  (3, [1, 0, 4, 7]),
  (13, [1, 5, 6, 0]),
  (13, [1, 5, 7, 0]),
  (1, [0, 1, 6, 7]),
  (11, [2, 0, 3, 4]),
  (3, [2, 0, 3, 5]),
  (3, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (3, [2, 0, 4, 5]),
  (3, [2, 0, 4, 6]),
  (3, [2, 0, 4, 7]),
  (12, [0, 5, 6, 2]),
  (12, [0, 5, 7, 2]),
  (1, [0, 2, 6, 7]),
  (0, [0, 3, 4, 5]),
  (0, [0, 3, 4, 6]),
  (0, [0, 3, 4, 7]),
  (1, [5, 6, 0, 3]),
  (1, [5, 7, 0, 3]),
  (0, [0, 3, 6, 7]),
  (1, [5, 6, 0, 4]),
  (1, [5, 7, 0, 4]),
  (0, [0, 4, 6, 7]),
  (3, [5, 6, 7, 0]),
  (30, [1, 2, 3, 4]),
  (13, [1, 3, 2, 5]),
  (3, [3, 1, 2, 6]),
  (3, [3, 1, 2, 7]),
  (13, [1, 4, 2, 5]),
  (3, [4, 1, 2, 6]),
  (3, [4, 1, 2, 7]),
  (3, [5, 1, 6, 2]),
  (3, [5, 1, 7, 2]),
  (0, [1, 2, 6, 7]),
  (11, [1, 3, 4, 5]),
  (3, [1, 3, 4, 6]),
  (3, [1, 3, 4, 7]),
  (13, [1, 5, 6, 3]),
  (13, [1, 5, 7, 3]),
  (1, [1, 3, 6, 7]),
  (13, [1, 5, 6, 4]),
  (13, [1, 5, 7, 4]),
  (1, [1, 4, 6, 7]),
  (11, [5, 1, 6, 7]),
  (3, [2, 3, 4, 5]),
  (3, [2, 3, 4, 6]),
  (3, [2, 3, 4, 7]),
  (12, [2, 5, 6, 3]),
  (12, [2, 5, 7, 3]),
  (1, [2, 3, 6, 7]),
  (12, [2, 5, 6, 4]),
  (12, [2, 5, 7, 4]),
  (1, [2, 4, 6, 7]),
  (3, [5, 6, 7, 2]),
  (1, [5, 6, 3, 4]),
  (1, [5, 7, 3, 4]),
  (0, [3, 4, 6, 7]),
  (3, [5, 6, 7, 3]),
  (3, [5, 6, 7, 4])
]
theorem tagsOK323_4 : checkFootprintTags host323 4 tags323_4 = true := by decide +kernel
theorem tagLabelsOK323_4 : checkTagLabels models4 tags323_4 = true := by decide +kernel

def tags323_5 : List (RootTag 8) := [
  (222, [1, 2, 0, 3, 4]),
  (94, [1, 2, 0, 3, 5]),
  (30, [0, 3, 1, 2, 6]),
  (30, [0, 3, 1, 2, 7]),
  (94, [1, 2, 0, 4, 5]),
  (30, [0, 4, 1, 2, 6]),
  (30, [0, 4, 1, 2, 7]),
  (86, [0, 5, 1, 6, 2]),
  (86, [0, 5, 1, 7, 2]),
  (3, [0, 1, 2, 6, 7]),
  (75, [1, 0, 3, 4, 5]),
  (11, [1, 0, 3, 4, 6]),
  (11, [1, 0, 3, 4, 7]),
  (77, [1, 5, 6, 0, 3]),
  (77, [1, 5, 7, 0, 3]),
  (3, [1, 0, 3, 6, 7]),
  (77, [1, 5, 6, 0, 4]),
  (77, [1, 5, 7, 0, 4]),
  (3, [1, 0, 4, 6, 7]),
  (77, [5, 1, 0, 6, 7]),
  (11, [2, 0, 3, 4, 5]),
  (11, [2, 0, 3, 4, 6]),
  (11, [2, 0, 3, 4, 7]),
  (76, [2, 5, 6, 0, 3]),
  (76, [2, 5, 7, 0, 3]),
  (3, [2, 0, 3, 6, 7]),
  (76, [2, 5, 6, 0, 4]),
  (76, [2, 5, 7, 0, 4]),
  (3, [2, 0, 4, 6, 7]),
  (76, [5, 0, 2, 6, 7]),
  (1, [5, 6, 0, 3, 4]),
  (1, [5, 7, 0, 3, 4]),
  (0, [0, 3, 4, 6, 7]),
  (3, [5, 6, 7, 0, 3]),
  (3, [5, 6, 7, 0, 4]),
  (94, [1, 2, 3, 4, 5]),
  (30, [1, 2, 3, 4, 6]),
  (30, [1, 2, 3, 4, 7]),
  (86, [3, 5, 1, 6, 2]),
  (86, [3, 5, 1, 7, 2]),
  (3, [3, 1, 2, 6, 7]),
  (86, [4, 5, 1, 6, 2]),
  (86, [4, 5, 1, 7, 2]),
  (3, [4, 1, 2, 6, 7]),
  (11, [5, 1, 6, 7, 2]),
  (77, [1, 5, 6, 3, 4]),
  (77, [1, 5, 7, 3, 4]),
  (3, [1, 3, 4, 6, 7]),
  (77, [5, 1, 3, 6, 7]),
  (77, [5, 1, 4, 6, 7]),
  (76, [2, 5, 6, 3, 4]),
  (76, [2, 5, 7, 3, 4]),
  (3, [2, 3, 4, 6, 7]),
  (76, [5, 2, 3, 6, 7]),
  (76, [5, 2, 4, 6, 7]),
  (3, [5, 6, 7, 3, 4])
]
theorem tagsOK323_5 : checkFootprintTags host323 5 tags323_5 = true := by decide +kernel
theorem tagLabelsOK323_5 : checkTagLabels models5 tags323_5 = true := by decide +kernel

def tags323_6 : List (RootTag 8) := [
  (1246, [1, 2, 0, 3, 4, 5]),
  (222, [1, 2, 0, 3, 4, 6]),
  (222, [1, 2, 0, 3, 4, 7]),
  (3298, [1, 2, 5, 6, 0, 3]),
  (3298, [1, 2, 5, 7, 0, 3]),
  (30, [0, 3, 1, 2, 6, 7]),
  (3298, [1, 2, 5, 6, 0, 4]),
  (3298, [1, 2, 5, 7, 0, 4]),
  (30, [0, 4, 1, 2, 6, 7]),
  (1110, [5, 0, 1, 2, 6, 7]),
  (1101, [1, 5, 6, 0, 3, 4]),
  (1101, [1, 5, 7, 0, 3, 4]),
  (11, [1, 0, 3, 4, 6, 7]),
  (1109, [1, 5, 6, 7, 0, 3]),
  (1109, [1, 5, 6, 7, 0, 4]),
  (1100, [2, 5, 6, 0, 3, 4]),
  (1100, [2, 5, 7, 0, 3, 4]),
  (11, [2, 0, 3, 4, 6, 7]),
  (1108, [2, 5, 6, 7, 0, 3]),
  (1108, [2, 5, 6, 7, 0, 4]),
  (3, [5, 6, 7, 0, 3, 4]),
  (3298, [1, 2, 5, 6, 3, 4]),
  (3298, [1, 2, 5, 7, 3, 4]),
  (30, [1, 2, 3, 4, 6, 7]),
  (1110, [5, 3, 1, 2, 6, 7]),
  (1110, [5, 4, 1, 2, 6, 7]),
  (1109, [1, 5, 6, 7, 3, 4]),
  (1108, [2, 5, 6, 7, 3, 4])
]
theorem tagsOK323_6 : checkFootprintTags host323 6 tags323_6 = true := by decide +kernel
theorem tagLabelsOK323_6 : checkTagLabels models6 tags323_6 = true := by decide +kernel

theorem valueTagged323_0 : bTagged0 host323 tags323_4 tags323_5 tags323_6 = 1485664418188800000000000 := by decide +kernel
theorem valueTagged323_1 : bTagged1 host323 tags323_4 tags323_5 tags323_6 = -90209845248000000000000 := by decide +kernel
theorem valueTagged323_2 : bTagged2 host323 tags323_4 tags323_5 tags323_6 = -97248652128000000000000 := by decide +kernel
theorem valueTagged323_3 : bTagged3 host323 tags323_4 tags323_5 tags323_6 = -687747759466194035093280 := by decide +kernel
theorem valueTagged323_4 : bTagged4 host323 tags323_4 tags323_5 tags323_6 = 0 := by decide +kernel
theorem valueTagged323_5 : bTagged5 host323 tags323_4 tags323_5 tags323_6 = 2208498595893964412812800 := by decide +kernel
theorem valueTagged323_6 : bTagged6 host323 tags323_4 tags323_5 tags323_6 = 0 := by decide +kernel
theorem valueTagged323_7 : bTagged7 host323 tags323_4 tags323_5 tags323_6 = -2939765142115145829312000 := by decide +kernel
theorem valueTagged323_8 : bTagged8 host323 tags323_4 tags323_5 tags323_6 = -7902315187235993914588800 := by decide +kernel
theorem valueTagged323_9 : bTagged9 host323 tags323_4 tags323_5 tags323_6 = 0 := by decide +kernel
theorem valueTagged323_10 : bTagged10 host323 tags323_4 tags323_5 tags323_6 = 9140723105462218260979200 := by decide +kernel
theorem valueTagged323_11 : bTagged11 host323 tags323_4 tags323_5 tags323_6 = 0 := by decide +kernel
theorem valueTagged323_12 : bTagged12 host323 tags323_4 tags323_5 tags323_6 = -8984116344263867669664000 := by decide +kernel
theorem valueTagged323_13 : bTagged13 host323 tags323_4 tags323_5 tags323_6 = 0 := by decide +kernel
theorem valueTagged323_14 : bTagged14 host323 tags323_4 tags323_5 tags323_6 = 0 := by decide +kernel
theorem valueTagged323_15 : bTagged15 host323 tags323_4 tags323_5 tags323_6 = -765803080913382904982400 := by decide +kernel
theorem valueTagged323_16 : bTagged16 host323 tags323_4 tags323_5 tags323_6 = 798123867858721392998400 := by decide +kernel
theorem valueTagged323_17 : bTagged17 host323 tags323_4 tags323_5 tags323_6 = 680526434249571569212800 := by decide +kernel
theorem valueTagged323_18 : bTagged18 host323 tags323_4 tags323_5 tags323_6 = 6370273261365182998093440 := by decide +kernel
theorem valueTagged323_19 : bTagged19 host323 tags323_4 tags323_5 tags323_6 = 725153796283038380728320 := by decide +kernel
end Erdos23Certificate103R1H8Core
