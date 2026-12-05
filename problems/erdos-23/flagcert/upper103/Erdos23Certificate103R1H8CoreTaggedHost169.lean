import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags169_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (30, [0, 5, 1, 2]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (13, [1, 3, 4, 0]),
  (11, [1, 0, 3, 5]),
  (13, [1, 3, 6, 0]),
  (3, [1, 0, 3, 7]),
  (3, [1, 0, 5, 4]),
  (1, [0, 1, 4, 6]),
  (12, [0, 4, 7, 1]),
  (3, [1, 0, 5, 6]),
  (3, [1, 0, 5, 7]),
  (1, [0, 1, 6, 7]),
  (13, [2, 4, 3, 0]),
  (3, [2, 0, 5, 3]),
  (12, [0, 3, 6, 2]),
  (1, [0, 2, 3, 7]),
  (11, [2, 0, 4, 5]),
  (3, [2, 0, 4, 6]),
  (13, [2, 4, 7, 0]),
  (3, [2, 0, 5, 6]),
  (3, [2, 0, 5, 7]),
  (1, [0, 2, 6, 7]),
  (1, [3, 4, 0, 5]),
  (3, [3, 4, 6, 0]),
  (3, [4, 3, 7, 0]),
  (1, [3, 6, 0, 5]),
  (0, [0, 3, 5, 7]),
  (1, [3, 6, 0, 7]),
  (0, [0, 4, 5, 6]),
  (1, [4, 7, 0, 5]),
  (1, [4, 7, 0, 6]),
  (0, [0, 5, 6, 7]),
  (13, [3, 4, 2, 1]),
  (13, [1, 5, 2, 3]),
  (3, [3, 1, 6, 2]),
  (1, [1, 3, 2, 7]),
  (13, [2, 5, 1, 4]),
  (1, [2, 4, 1, 6]),
  (3, [4, 2, 7, 1]),
  (3, [5, 1, 2, 6]),
  (3, [5, 1, 2, 7]),
  (0, [1, 2, 6, 7]),
  (13, [1, 3, 4, 5]),
  (11, [3, 1, 4, 6]),
  (13, [3, 4, 7, 1]),
  (13, [1, 3, 6, 5]),
  (3, [1, 3, 5, 7]),
  (3, [3, 1, 6, 7]),
  (1, [1, 5, 4, 6]),
  (12, [1, 4, 7, 5]),
  (1, [4, 7, 1, 6]),
  (1, [1, 5, 6, 7]),
  (13, [2, 4, 3, 5]),
  (13, [3, 4, 2, 6]),
  (11, [4, 2, 3, 7]),
  (12, [2, 3, 6, 5]),
  (1, [2, 5, 3, 7]),
  (1, [3, 6, 2, 7]),
  (3, [2, 4, 5, 6]),
  (13, [2, 4, 7, 5]),
  (3, [4, 2, 7, 6]),
  (1, [2, 5, 6, 7]),
  (3, [3, 4, 6, 5]),
  (3, [4, 3, 7, 5]),
  (13, [3, 4, 7, 6]),
  (1, [3, 6, 5, 7]),
  (1, [4, 7, 5, 6])
]
theorem tagsOK169_4 : checkFootprintTags host169 4 tags169_4 = true := by decide +kernel
theorem tagLabelsOK169_4 : checkTagLabels models4 tags169_4 = true := by decide +kernel

def tags169_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (94, [1, 2, 0, 5, 3]),
  (86, [0, 3, 1, 6, 2]),
  (13, [0, 1, 3, 2, 7]),
  (94, [2, 1, 0, 5, 4]),
  (13, [0, 2, 4, 1, 6]),
  (86, [0, 4, 2, 7, 1]),
  (30, [0, 5, 1, 2, 6]),
  (30, [0, 5, 1, 2, 7]),
  (3, [0, 1, 2, 6, 7]),
  (77, [1, 3, 4, 0, 5]),
  (77, [3, 1, 0, 4, 6]),
  (86, [1, 4, 3, 7, 0]),
  (77, [1, 3, 6, 0, 5]),
  (11, [1, 0, 3, 5, 7]),
  (13, [1, 3, 6, 0, 7]),
  (3, [1, 0, 5, 4, 6]),
  (76, [1, 4, 7, 0, 5]),
  (12, [0, 4, 7, 1, 6]),
  (3, [1, 0, 5, 6, 7]),
  (77, [2, 4, 3, 0, 5]),
  (86, [2, 3, 4, 6, 0]),
  (77, [4, 2, 0, 3, 7]),
  (76, [2, 3, 6, 0, 5]),
  (3, [2, 0, 5, 3, 7]),
  (12, [0, 3, 6, 2, 7]),
  (11, [2, 0, 4, 5, 6]),
  (77, [2, 4, 7, 0, 5]),
  (13, [2, 4, 7, 0, 6]),
  (3, [2, 0, 5, 6, 7]),
  (3, [3, 4, 6, 0, 5]),
  (3, [4, 3, 7, 0, 5]),
  (13, [3, 4, 7, 6, 0]),
  (1, [3, 6, 0, 5, 7]),
  (1, [4, 7, 0, 5, 6]),
  (236, [1, 2, 4, 3, 5]),
  (77, [3, 4, 2, 1, 6]),
  (77, [4, 3, 1, 2, 7]),
  (86, [3, 5, 1, 2, 6]),
  (13, [1, 5, 2, 3, 7]),
  (3, [3, 1, 6, 2, 7]),
  (13, [2, 5, 1, 4, 6]),
  (86, [4, 5, 2, 1, 7]),
  (3, [4, 2, 7, 1, 6]),
  (3, [5, 1, 2, 6, 7]),
  (77, [3, 1, 5, 4, 6]),
  (86, [1, 4, 3, 7, 5]),
  (77, [3, 4, 7, 1, 6]),
  (13, [1, 3, 6, 5, 7]),
  (12, [1, 4, 7, 5, 6]),
  (86, [2, 3, 4, 6, 5]),
  (77, [4, 2, 5, 3, 7]),
  (77, [4, 3, 6, 2, 7]),
  (12, [2, 3, 6, 5, 7]),
  (13, [2, 4, 7, 5, 6]),
  (13, [3, 4, 7, 6, 5])
]
theorem tagsOK169_5 : checkFootprintTags host169 5 tags169_5 = true := by decide +kernel
theorem tagLabelsOK169_5 : checkTagLabels models5 tags169_5 = true := by decide +kernel

def tags169_6 : List (RootTag 8) := [
  (3308, [1, 2, 4, 3, 0, 5]),
  (1260, [3, 0, 2, 4, 1, 6]),
  (1260, [4, 0, 1, 3, 2, 7]),
  (3298, [1, 2, 3, 6, 0, 5]),
  (94, [1, 2, 0, 5, 3, 7]),
  (86, [0, 3, 1, 6, 2, 7]),
  (94, [2, 1, 0, 5, 4, 6]),
  (3298, [2, 1, 4, 7, 0, 5]),
  (86, [0, 4, 2, 7, 1, 6]),
  (30, [0, 5, 1, 2, 6, 7]),
  (1109, [1, 3, 4, 6, 0, 5]),
  (1110, [1, 4, 3, 7, 0, 5]),
  (1187, [3, 1, 4, 7, 0, 6]),
  (77, [1, 3, 6, 0, 5, 7]),
  (76, [1, 4, 7, 0, 5, 6]),
  (1110, [2, 3, 4, 6, 0, 5]),
  (1109, [2, 4, 3, 7, 0, 5]),
  (1187, [4, 2, 3, 6, 0, 7]),
  (76, [2, 3, 6, 0, 5, 7]),
  (77, [2, 4, 7, 0, 5, 6]),
  (13, [3, 4, 7, 6, 0, 5]),
  (1260, [3, 2, 5, 1, 4, 6]),
  (1260, [4, 1, 5, 2, 3, 7]),
  (1109, [3, 4, 2, 7, 1, 6]),
  (86, [3, 5, 1, 2, 6, 7]),
  (86, [4, 5, 2, 1, 7, 6]),
  (1187, [3, 1, 4, 7, 5, 6]),
  (1187, [4, 2, 3, 6, 5, 7])
]
theorem tagsOK169_6 : checkFootprintTags host169 6 tags169_6 = true := by decide +kernel
theorem tagLabelsOK169_6 : checkTagLabels models6 tags169_6 = true := by decide +kernel

theorem valueTagged169_0 : bTagged0 host169 tags169_4 tags169_5 tags169_6 = -1099331847936000000000000 := by decide +kernel
theorem valueTagged169_1 : bTagged1 host169 tags169_4 tags169_5 tags169_6 = 0 := by decide +kernel
theorem valueTagged169_2 : bTagged2 host169 tags169_4 tags169_5 tags169_6 = 53498328576000000000000 := by decide +kernel
theorem valueTagged169_3 : bTagged3 host169 tags169_4 tags169_5 tags169_6 = 0 := by decide +kernel
theorem valueTagged169_4 : bTagged4 host169 tags169_4 tags169_5 tags169_6 = 0 := by decide +kernel
theorem valueTagged169_5 : bTagged5 host169 tags169_4 tags169_5 tags169_6 = 0 := by decide +kernel
theorem valueTagged169_6 : bTagged6 host169 tags169_4 tags169_5 tags169_6 = 419230692814489570598400 := by decide +kernel
theorem valueTagged169_7 : bTagged7 host169 tags169_4 tags169_5 tags169_6 = 2339673261034145015462400 := by decide +kernel
theorem valueTagged169_8 : bTagged8 host169 tags169_4 tags169_5 tags169_6 = 9215154185887262174860800 := by decide +kernel
theorem valueTagged169_9 : bTagged9 host169 tags169_4 tags169_5 tags169_6 = -16269550643334802750502400 := by decide +kernel
theorem valueTagged169_10 : bTagged10 host169 tags169_4 tags169_5 tags169_6 = 0 := by decide +kernel
theorem valueTagged169_11 : bTagged11 host169 tags169_4 tags169_5 tags169_6 = -1251288119354504080550400 := by decide +kernel
theorem valueTagged169_12 : bTagged12 host169 tags169_4 tags169_5 tags169_6 = 972436089652099697145600 := by decide +kernel
theorem valueTagged169_13 : bTagged13 host169 tags169_4 tags169_5 tags169_6 = 518920707031410210048000 := by decide +kernel
theorem valueTagged169_14 : bTagged14 host169 tags169_4 tags169_5 tags169_6 = 0 := by decide +kernel
theorem valueTagged169_15 : bTagged15 host169 tags169_4 tags169_5 tags169_6 = 2143294361010571801651200 := by decide +kernel
theorem valueTagged169_16 : bTagged16 host169 tags169_4 tags169_5 tags169_6 = -304948563684850290470400 := by decide +kernel
theorem valueTagged169_17 : bTagged17 host169 tags169_4 tags169_5 tags169_6 = 3462209164809361138479360 := by decide +kernel
theorem valueTagged169_18 : bTagged18 host169 tags169_4 tags169_5 tags169_6 = 332535454414576326476160 := by decide +kernel
theorem valueTagged169_19 : bTagged19 host169 tags169_4 tags169_5 tags169_6 = -590156699404471611859200 := by decide +kernel
end Erdos23Certificate103R1H8Core
