import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags197_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (30, [0, 5, 1, 2]),
  (11, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (13, [1, 3, 4, 0]),
  (11, [1, 0, 3, 5]),
  (13, [0, 1, 3, 6]),
  (13, [1, 3, 7, 0]),
  (3, [1, 0, 5, 4]),
  (3, [0, 1, 6, 4]),
  (1, [0, 1, 4, 7]),
  (30, [0, 5, 1, 6]),
  (3, [1, 0, 5, 7]),
  (13, [0, 6, 7, 1]),
  (13, [2, 4, 3, 0]),
  (3, [2, 0, 5, 3]),
  (3, [0, 2, 6, 3]),
  (12, [0, 3, 7, 2]),
  (11, [2, 0, 4, 5]),
  (13, [0, 2, 4, 6]),
  (3, [2, 0, 4, 7]),
  (30, [0, 5, 2, 6]),
  (3, [2, 0, 5, 7]),
  (13, [0, 6, 7, 2]),
  (1, [3, 4, 0, 5]),
  (12, [0, 3, 4, 6]),
  (3, [3, 4, 7, 0]),
  (3, [6, 0, 5, 3]),
  (1, [3, 7, 0, 5]),
  (13, [6, 7, 3, 0]),
  (3, [6, 0, 5, 4]),
  (0, [0, 4, 5, 7]),
  (3, [6, 0, 7, 4]),
  (11, [6, 0, 5, 7]),
  (13, [3, 4, 2, 1]),
  (13, [1, 5, 2, 3]),
  (1, [1, 3, 2, 6]),
  (3, [3, 1, 7, 2]),
  (13, [2, 5, 1, 4]),
  (1, [2, 4, 1, 6]),
  (1, [2, 4, 1, 7]),
  (11, [5, 1, 2, 6]),
  (3, [5, 1, 2, 7]),
  (1, [6, 7, 1, 2]),
  (13, [1, 3, 4, 5]),
  (3, [3, 1, 4, 6]),
  (11, [3, 1, 4, 7]),
  (13, [1, 5, 6, 3]),
  (13, [1, 3, 7, 5]),
  (13, [3, 7, 6, 1]),
  (3, [5, 1, 6, 4]),
  (1, [1, 5, 4, 7]),
  (1, [6, 7, 1, 4]),
  (13, [5, 6, 7, 1]),
  (13, [2, 4, 3, 5]),
  (3, [4, 2, 3, 6]),
  (13, [3, 4, 2, 7]),
  (3, [5, 2, 6, 3]),
  (12, [2, 3, 7, 5]),
  (3, [7, 3, 6, 2]),
  (13, [2, 5, 6, 4]),
  (3, [2, 4, 5, 7]),
  (12, [2, 6, 7, 4]),
  (13, [5, 6, 7, 2]),
  (12, [3, 5, 6, 4]),
  (3, [3, 4, 7, 5]),
  (13, [3, 7, 6, 4]),
  (13, [6, 7, 3, 5]),
  (3, [6, 5, 7, 4])
]
theorem tagsOK197_4 : checkFootprintTags host197 4 tags197_4 = true := by decide +kernel
theorem tagLabelsOK197_4 : checkTagLabels models4 tags197_4 = true := by decide +kernel

def tags197_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (94, [1, 2, 0, 5, 3]),
  (77, [0, 1, 3, 2, 6]),
  (86, [0, 3, 1, 7, 2]),
  (94, [2, 1, 0, 5, 4]),
  (77, [0, 2, 4, 1, 6]),
  (13, [0, 2, 4, 1, 7]),
  (222, [0, 5, 1, 2, 6]),
  (30, [0, 5, 1, 2, 7]),
  (77, [0, 6, 7, 1, 2]),
  (77, [1, 3, 4, 0, 5]),
  (86, [0, 3, 1, 4, 6]),
  (77, [3, 1, 0, 4, 7]),
  (94, [1, 6, 0, 5, 3]),
  (77, [1, 3, 7, 0, 5]),
  (236, [0, 3, 7, 6, 1]),
  (30, [0, 5, 1, 6, 4]),
  (3, [1, 0, 5, 4, 7]),
  (13, [0, 6, 7, 1, 4]),
  (94, [6, 1, 0, 5, 7]),
  (77, [2, 4, 3, 0, 5]),
  (86, [0, 4, 2, 3, 6]),
  (86, [2, 3, 4, 7, 0]),
  (30, [0, 5, 2, 6, 3]),
  (76, [2, 3, 7, 0, 5]),
  (86, [0, 7, 6, 3, 2]),
  (94, [2, 6, 0, 5, 4]),
  (11, [2, 0, 4, 5, 7]),
  (86, [2, 6, 0, 7, 4]),
  (94, [6, 2, 0, 5, 7]),
  (76, [6, 3, 4, 0, 5]),
  (3, [3, 4, 7, 0, 5]),
  (86, [3, 6, 7, 0, 4]),
  (77, [6, 7, 3, 0, 5]),
  (11, [6, 0, 5, 7, 4]),
  (236, [1, 2, 4, 3, 5]),
  (13, [3, 4, 2, 1, 6]),
  (77, [3, 4, 2, 1, 7]),
  (77, [5, 1, 3, 2, 6]),
  (86, [3, 5, 1, 2, 7]),
  (13, [3, 7, 6, 1, 2]),
  (77, [5, 2, 4, 1, 6]),
  (13, [2, 5, 1, 4, 7]),
  (12, [2, 6, 7, 4, 1]),
  (77, [5, 6, 7, 1, 2]),
  (86, [3, 5, 1, 6, 4]),
  (77, [3, 1, 5, 4, 7]),
  (77, [3, 7, 6, 1, 4]),
  (236, [1, 6, 7, 3, 5]),
  (13, [5, 6, 7, 1, 4]),
  (86, [4, 5, 2, 6, 3]),
  (86, [2, 3, 4, 7, 5]),
  (86, [4, 7, 3, 6, 2]),
  (86, [5, 7, 6, 3, 2]),
  (86, [2, 6, 5, 7, 4]),
  (86, [3, 6, 7, 5, 4])
]
theorem tagsOK197_5 : checkFootprintTags host197 5 tags197_5 = true := by decide +kernel
theorem tagLabelsOK197_5 : checkTagLabels models5 tags197_5 = true := by decide +kernel

def tags197_6 : List (RootTag 8) := [
  (3308, [1, 2, 4, 3, 0, 5]),
  (1260, [0, 3, 4, 2, 1, 6]),
  (1260, [3, 0, 2, 4, 1, 7]),
  (3302, [0, 5, 1, 3, 2, 6]),
  (3298, [1, 2, 3, 7, 0, 5]),
  (1260, [0, 3, 7, 6, 1, 2]),
  (3302, [0, 5, 2, 4, 1, 6]),
  (94, [2, 1, 0, 5, 4, 7]),
  (1187, [0, 2, 6, 7, 4, 1]),
  (3302, [0, 5, 6, 7, 1, 2]),
  (3298, [1, 6, 3, 4, 0, 5]),
  (1109, [1, 3, 4, 7, 0, 5]),
  (1260, [3, 0, 6, 7, 1, 4]),
  (3308, [1, 6, 7, 3, 0, 5]),
  (94, [6, 1, 0, 5, 7, 4]),
  (3298, [2, 6, 4, 3, 0, 5]),
  (1110, [2, 3, 4, 7, 0, 5]),
  (3440, [0, 4, 7, 3, 6, 2]),
  (3298, [6, 2, 7, 3, 0, 5]),
  (1182, [2, 6, 0, 5, 7, 4]),
  (1110, [6, 3, 7, 4, 0, 5]),
  (1260, [5, 3, 4, 2, 1, 6]),
  (1260, [3, 2, 5, 1, 4, 7]),
  (1187, [3, 4, 7, 6, 2, 1]),
  (1260, [5, 3, 7, 6, 1, 2]),
  (1187, [5, 2, 6, 7, 4, 1]),
  (1260, [3, 5, 6, 7, 1, 4]),
  (3440, [2, 3, 6, 7, 5, 4])
]
theorem tagsOK197_6 : checkFootprintTags host197 6 tags197_6 = true := by decide +kernel
theorem tagLabelsOK197_6 : checkTagLabels models6 tags197_6 = true := by decide +kernel

theorem valueTagged197_0 : bTagged0 host197 tags197_4 tags197_5 tags197_6 = -1648894136601600000000000 := by decide +kernel
theorem valueTagged197_1 : bTagged1 host197 tags197_4 tags197_5 tags197_6 = 0 := by decide +kernel
theorem valueTagged197_2 : bTagged2 host197 tags197_4 tags197_5 tags197_6 = 362445929184000000000000 := by decide +kernel
theorem valueTagged197_3 : bTagged3 host197 tags197_4 tags197_5 tags197_6 = -903124124900025838627200 := by decide +kernel
theorem valueTagged197_4 : bTagged4 host197 tags197_4 tags197_5 tags197_6 = 0 := by decide +kernel
theorem valueTagged197_5 : bTagged5 host197 tags197_4 tags197_5 tags197_6 = 0 := by decide +kernel
theorem valueTagged197_6 : bTagged6 host197 tags197_4 tags197_5 tags197_6 = 0 := by decide +kernel
theorem valueTagged197_7 : bTagged7 host197 tags197_4 tags197_5 tags197_6 = -5340120010537985163072000 := by decide +kernel
theorem valueTagged197_8 : bTagged8 host197 tags197_4 tags197_5 tags197_6 = -18884123322962428080000 := by decide +kernel
theorem valueTagged197_9 : bTagged9 host197 tags197_4 tags197_5 tags197_6 = 9333728490976564015526400 := by decide +kernel
theorem valueTagged197_10 : bTagged10 host197 tags197_4 tags197_5 tags197_6 = 0 := by decide +kernel
theorem valueTagged197_11 : bTagged11 host197 tags197_4 tags197_5 tags197_6 = -3178147172803750327334400 := by decide +kernel
theorem valueTagged197_12 : bTagged12 host197 tags197_4 tags197_5 tags197_6 = -9341833062090239657049600 := by decide +kernel
theorem valueTagged197_13 : bTagged13 host197 tags197_4 tags197_5 tags197_6 = 3993261860864272637740800 := by decide +kernel
theorem valueTagged197_14 : bTagged14 host197 tags197_4 tags197_5 tags197_6 = 0 := by decide +kernel
theorem valueTagged197_15 : bTagged15 host197 tags197_4 tags197_5 tags197_6 = 0 := by decide +kernel
theorem valueTagged197_16 : bTagged16 host197 tags197_4 tags197_5 tags197_6 = -1575410206464961949145600 := by decide +kernel
theorem valueTagged197_17 : bTagged17 host197 tags197_4 tags197_5 tags197_6 = 6818167968040785627605760 := by decide +kernel
theorem valueTagged197_18 : bTagged18 host197 tags197_4 tags197_5 tags197_6 = -795750216826065613724160 := by decide +kernel
theorem valueTagged197_19 : bTagged19 host197 tags197_4 tags197_5 tags197_6 = 2236511954176245672518400 := by decide +kernel
end Erdos23Certificate103R1H8Core
