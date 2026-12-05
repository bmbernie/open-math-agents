import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags121_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (11, [0, 1, 2, 5]),
  (11, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (13, [1, 3, 4, 0]),
  (13, [0, 1, 3, 5]),
  (13, [0, 1, 3, 6]),
  (3, [1, 0, 3, 7]),
  (3, [0, 1, 5, 4]),
  (3, [0, 1, 6, 4]),
  (1, [0, 1, 4, 7]),
  (11, [0, 1, 5, 6]),
  (13, [0, 5, 7, 1]),
  (13, [0, 6, 7, 1]),
  (13, [2, 4, 3, 0]),
  (3, [0, 2, 5, 3]),
  (3, [0, 2, 6, 3]),
  (1, [0, 2, 3, 7]),
  (13, [0, 2, 4, 5]),
  (13, [0, 2, 4, 6]),
  (3, [2, 0, 4, 7]),
  (11, [0, 2, 5, 6]),
  (13, [0, 5, 7, 2]),
  (13, [0, 6, 7, 2]),
  (12, [0, 3, 4, 5]),
  (12, [0, 3, 4, 6]),
  (1, [3, 4, 0, 7]),
  (3, [0, 5, 6, 3]),
  (3, [5, 0, 7, 3]),
  (3, [6, 0, 7, 3]),
  (3, [0, 5, 6, 4]),
  (3, [5, 0, 7, 4]),
  (3, [6, 0, 7, 4]),
  (30, [0, 7, 5, 6]),
  (13, [3, 4, 2, 1]),
  (1, [1, 3, 2, 5]),
  (1, [1, 3, 2, 6]),
  (1, [1, 3, 2, 7]),
  (1, [2, 4, 1, 5]),
  (1, [2, 4, 1, 6]),
  (1, [2, 4, 1, 7]),
  (0, [1, 2, 5, 6]),
  (1, [5, 7, 1, 2]),
  (1, [6, 7, 1, 2]),
  (3, [3, 1, 4, 5]),
  (3, [3, 1, 4, 6]),
  (3, [3, 1, 4, 7]),
  (1, [1, 3, 5, 6]),
  (12, [1, 5, 7, 3]),
  (12, [1, 6, 7, 3]),
  (0, [1, 4, 5, 6]),
  (1, [5, 7, 1, 4]),
  (1, [6, 7, 1, 4]),
  (3, [7, 5, 6, 1]),
  (3, [4, 2, 3, 5]),
  (3, [4, 2, 3, 6]),
  (3, [4, 2, 3, 7]),
  (0, [2, 3, 5, 6]),
  (1, [5, 7, 2, 3]),
  (1, [6, 7, 2, 3]),
  (1, [2, 4, 5, 6]),
  (12, [2, 5, 7, 4]),
  (12, [2, 6, 7, 4]),
  (3, [7, 5, 6, 2]),
  (1, [3, 4, 5, 6]),
  (12, [3, 5, 7, 4]),
  (12, [3, 6, 7, 4]),
  (3, [7, 5, 6, 3]),
  (3, [7, 5, 6, 4])
]
theorem tagsOK121_4 : checkFootprintTags host121 4 tags121_4 = true := by decide +kernel
theorem tagLabelsOK121_4 : checkTagLabels models4 tags121_4 = true := by decide +kernel

def tags121_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (77, [0, 1, 3, 2, 5]),
  (77, [0, 1, 3, 2, 6]),
  (13, [0, 1, 3, 2, 7]),
  (77, [0, 2, 4, 1, 5]),
  (77, [0, 2, 4, 1, 6]),
  (13, [0, 2, 4, 1, 7]),
  (75, [0, 1, 2, 5, 6]),
  (77, [0, 5, 7, 1, 2]),
  (77, [0, 6, 7, 1, 2]),
  (86, [0, 3, 1, 4, 5]),
  (86, [0, 3, 1, 4, 6]),
  (13, [1, 3, 4, 0, 7]),
  (77, [0, 1, 3, 5, 6]),
  (86, [1, 5, 0, 7, 3]),
  (86, [1, 6, 0, 7, 3]),
  (11, [0, 1, 5, 6, 4]),
  (13, [0, 5, 7, 1, 4]),
  (13, [0, 6, 7, 1, 4]),
  (94, [0, 7, 5, 6, 1]),
  (86, [0, 4, 2, 3, 5]),
  (86, [0, 4, 2, 3, 6]),
  (13, [2, 4, 3, 0, 7]),
  (11, [0, 2, 5, 6, 3]),
  (13, [0, 5, 7, 2, 3]),
  (13, [0, 6, 7, 2, 3]),
  (77, [0, 2, 4, 5, 6]),
  (86, [2, 5, 0, 7, 4]),
  (86, [2, 6, 0, 7, 4]),
  (94, [0, 7, 5, 6, 2]),
  (76, [0, 3, 4, 5, 6]),
  (76, [5, 3, 4, 0, 7]),
  (76, [6, 3, 4, 0, 7]),
  (30, [0, 7, 5, 6, 3]),
  (30, [0, 7, 5, 6, 4]),
  (13, [3, 4, 2, 1, 5]),
  (13, [3, 4, 2, 1, 6]),
  (13, [3, 4, 2, 1, 7]),
  (1, [1, 3, 2, 5, 6]),
  (12, [1, 5, 7, 3, 2]),
  (12, [1, 6, 7, 3, 2]),
  (1, [2, 4, 1, 5, 6]),
  (12, [2, 5, 7, 4, 1]),
  (12, [2, 6, 7, 4, 1]),
  (3, [7, 5, 6, 1, 2]),
  (3, [3, 1, 4, 5, 6]),
  (76, [3, 5, 7, 1, 4]),
  (76, [3, 6, 7, 1, 4]),
  (76, [7, 1, 3, 5, 6]),
  (3, [7, 5, 6, 1, 4]),
  (3, [4, 2, 3, 5, 6]),
  (76, [4, 5, 7, 2, 3]),
  (76, [4, 6, 7, 2, 3]),
  (3, [7, 5, 6, 2, 3]),
  (76, [7, 2, 4, 5, 6]),
  (76, [7, 3, 4, 5, 6])
]
theorem tagsOK121_5 : checkFootprintTags host121 5 tags121_5 = true := by decide +kernel
theorem tagLabelsOK121_5 : checkTagLabels models5 tags121_5 = true := by decide +kernel

def tags121_6 : List (RootTag 8) := [
  (1260, [0, 3, 4, 2, 1, 5]),
  (1260, [0, 3, 4, 2, 1, 6]),
  (236, [0, 3, 4, 2, 1, 7]),
  (1101, [0, 1, 3, 2, 5, 6]),
  (1187, [0, 1, 5, 7, 3, 2]),
  (1187, [0, 1, 6, 7, 3, 2]),
  (1101, [0, 2, 4, 1, 5, 6]),
  (1187, [0, 2, 5, 7, 4, 1]),
  (1187, [0, 2, 6, 7, 4, 1]),
  (1118, [0, 7, 5, 6, 1, 2]),
  (1110, [0, 3, 1, 4, 5, 6]),
  (1196, [3, 5, 0, 1, 7, 4]),
  (1196, [3, 6, 0, 1, 7, 4]),
  (3298, [0, 7, 1, 3, 5, 6]),
  (94, [0, 7, 5, 6, 1, 4]),
  (1110, [0, 4, 2, 3, 5, 6]),
  (1196, [4, 5, 0, 2, 7, 3]),
  (1196, [4, 6, 0, 2, 7, 3]),
  (94, [0, 7, 5, 6, 2, 3]),
  (3298, [0, 7, 2, 4, 5, 6]),
  (3296, [0, 7, 3, 4, 5, 6]),
  (13, [3, 4, 2, 1, 5, 6]),
  (1185, [3, 4, 5, 7, 2, 1]),
  (1185, [3, 4, 6, 7, 2, 1]),
  (76, [7, 1, 3, 5, 6, 2]),
  (76, [7, 2, 4, 5, 6, 1]),
  (1108, [3, 7, 5, 6, 1, 4]),
  (1108, [4, 7, 5, 6, 2, 3])
]
theorem tagsOK121_6 : checkFootprintTags host121 6 tags121_6 = true := by decide +kernel
theorem tagLabelsOK121_6 : checkTagLabels models6 tags121_6 = true := by decide +kernel

theorem valueTagged121_0 : bTagged0 host121 tags121_4 tags121_5 tags121_6 = -3610365902668800000000000 := by decide +kernel
theorem valueTagged121_1 : bTagged1 host121 tags121_4 tags121_5 tags121_6 = 0 := by decide +kernel
theorem valueTagged121_2 : bTagged2 host121 tags121_4 tags121_5 tags121_6 = -840830352672000000000000 := by decide +kernel
theorem valueTagged121_3 : bTagged3 host121 tags121_4 tags121_5 tags121_6 = 0 := by decide +kernel
theorem valueTagged121_4 : bTagged4 host121 tags121_4 tags121_5 tags121_6 = 0 := by decide +kernel
theorem valueTagged121_5 : bTagged5 host121 tags121_4 tags121_5 tags121_6 = 0 := by decide +kernel
theorem valueTagged121_6 : bTagged6 host121 tags121_4 tags121_5 tags121_6 = -10585675914357119742201600 := by decide +kernel
theorem valueTagged121_7 : bTagged7 host121 tags121_4 tags121_5 tags121_6 = -4551165177159594866515200 := by decide +kernel
theorem valueTagged121_8 : bTagged8 host121 tags121_4 tags121_5 tags121_6 = 13006072249709683464115200 := by decide +kernel
theorem valueTagged121_9 : bTagged9 host121 tags121_4 tags121_5 tags121_6 = -12973835801923022557843200 := by decide +kernel
theorem valueTagged121_10 : bTagged10 host121 tags121_4 tags121_5 tags121_6 = 8770127822239014506304000 := by decide +kernel
theorem valueTagged121_11 : bTagged11 host121 tags121_4 tags121_5 tags121_6 = 2854899295466090549656320 := by decide +kernel
theorem valueTagged121_12 : bTagged12 host121 tags121_4 tags121_5 tags121_6 = 11926357776483042986438400 := by decide +kernel
theorem valueTagged121_13 : bTagged13 host121 tags121_4 tags121_5 tags121_6 = 0 := by decide +kernel
theorem valueTagged121_14 : bTagged14 host121 tags121_4 tags121_5 tags121_6 = 0 := by decide +kernel
theorem valueTagged121_15 : bTagged15 host121 tags121_4 tags121_5 tags121_6 = 0 := by decide +kernel
theorem valueTagged121_16 : bTagged16 host121 tags121_4 tags121_5 tags121_6 = -2375436258307931659545600 := by decide +kernel
theorem valueTagged121_17 : bTagged17 host121 tags121_4 tags121_5 tags121_6 = -597719516973978600382080 := by decide +kernel
theorem valueTagged121_18 : bTagged18 host121 tags121_4 tags121_5 tags121_6 = -223827305501780402283840 := by decide +kernel
theorem valueTagged121_19 : bTagged19 host121 tags121_4 tags121_5 tags121_6 = -856847925860513005884480 := by decide +kernel
end Erdos23Certificate103R1H8Core
