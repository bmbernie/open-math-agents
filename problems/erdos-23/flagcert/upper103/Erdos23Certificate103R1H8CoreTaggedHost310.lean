import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags310_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (30, [0, 4, 1, 2]),
  (11, [0, 1, 2, 5]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (11, [1, 0, 3, 4]),
  (13, [0, 1, 3, 5]),
  (13, [1, 3, 6, 0]),
  (3, [1, 0, 3, 7]),
  (13, [0, 1, 4, 5]),
  (3, [1, 0, 4, 6]),
  (13, [1, 4, 7, 0]),
  (3, [0, 1, 5, 6]),
  (3, [0, 1, 5, 7]),
  (1, [0, 1, 6, 7]),
  (11, [2, 0, 3, 4]),
  (13, [0, 2, 3, 5]),
  (13, [2, 3, 6, 0]),
  (3, [2, 0, 3, 7]),
  (13, [0, 2, 4, 5]),
  (3, [2, 0, 4, 6]),
  (13, [2, 4, 7, 0]),
  (3, [0, 2, 5, 6]),
  (3, [0, 2, 5, 7]),
  (1, [0, 2, 6, 7]),
  (1, [0, 5, 3, 4]),
  (1, [3, 6, 0, 4]),
  (1, [4, 7, 0, 3]),
  (12, [0, 3, 6, 5]),
  (1, [0, 5, 3, 7]),
  (1, [3, 6, 0, 7]),
  (1, [0, 5, 4, 6]),
  (12, [0, 4, 7, 5]),
  (1, [4, 7, 0, 6]),
  (1, [0, 5, 6, 7]),
  (30, [1, 2, 3, 4]),
  (3, [3, 1, 2, 5]),
  (11, [3, 1, 2, 6]),
  (3, [3, 1, 2, 7]),
  (3, [4, 1, 2, 5]),
  (3, [4, 1, 2, 6]),
  (11, [4, 1, 2, 7]),
  (0, [1, 2, 5, 6]),
  (0, [1, 2, 5, 7]),
  (0, [1, 2, 6, 7]),
  (3, [1, 3, 4, 5]),
  (13, [1, 3, 6, 4]),
  (13, [1, 4, 7, 3]),
  (3, [3, 1, 6, 5]),
  (1, [1, 3, 5, 7]),
  (3, [3, 1, 6, 7]),
  (1, [1, 4, 5, 6]),
  (3, [4, 1, 7, 5]),
  (3, [4, 1, 7, 6]),
  (0, [1, 5, 6, 7]),
  (3, [2, 3, 4, 5]),
  (13, [2, 3, 6, 4]),
  (13, [2, 4, 7, 3]),
  (3, [3, 2, 6, 5]),
  (1, [2, 3, 5, 7]),
  (3, [3, 2, 6, 7]),
  (1, [2, 4, 5, 6]),
  (3, [4, 2, 7, 5]),
  (3, [4, 2, 7, 6]),
  (0, [2, 5, 6, 7]),
  (1, [3, 6, 4, 5]),
  (1, [4, 7, 3, 5]),
  (12, [3, 4, 7, 6]),
  (1, [3, 6, 5, 7]),
  (1, [4, 7, 5, 6])
]
theorem tagsOK310_4 : checkFootprintTags host310 4 tags310_4 = true := by decide +kernel
theorem tagLabelsOK310_4 : checkTagLabels models4 tags310_4 = true := by decide +kernel

def tags310_5 : List (RootTag 8) := [
  (222, [1, 2, 0, 3, 4]),
  (94, [0, 3, 1, 2, 5]),
  (94, [3, 0, 1, 2, 6]),
  (30, [0, 3, 1, 2, 7]),
  (94, [0, 4, 1, 2, 5]),
  (30, [0, 4, 1, 2, 6]),
  (94, [4, 0, 1, 2, 7]),
  (11, [0, 1, 2, 5, 6]),
  (11, [0, 1, 2, 5, 7]),
  (3, [0, 1, 2, 6, 7]),
  (77, [1, 0, 5, 3, 4]),
  (77, [1, 3, 6, 0, 4]),
  (77, [1, 4, 7, 0, 3]),
  (86, [0, 3, 1, 6, 5]),
  (13, [0, 1, 3, 5, 7]),
  (13, [1, 3, 6, 0, 7]),
  (13, [0, 1, 4, 5, 6]),
  (86, [0, 4, 1, 7, 5]),
  (13, [1, 4, 7, 0, 6]),
  (3, [0, 1, 5, 6, 7]),
  (77, [2, 0, 5, 3, 4]),
  (77, [2, 3, 6, 0, 4]),
  (77, [2, 4, 7, 0, 3]),
  (86, [0, 3, 2, 6, 5]),
  (13, [0, 2, 3, 5, 7]),
  (13, [2, 3, 6, 0, 7]),
  (13, [0, 2, 4, 5, 6]),
  (86, [0, 4, 2, 7, 5]),
  (13, [2, 4, 7, 0, 6]),
  (3, [0, 2, 5, 6, 7]),
  (12, [0, 3, 6, 5, 4]),
  (12, [0, 4, 7, 5, 3]),
  (12, [3, 4, 7, 6, 0]),
  (12, [0, 3, 6, 5, 7]),
  (12, [0, 4, 7, 5, 6]),
  (30, [1, 2, 3, 4, 5]),
  (94, [3, 4, 1, 2, 6]),
  (94, [4, 3, 1, 2, 7]),
  (11, [3, 1, 2, 6, 5]),
  (3, [3, 1, 2, 5, 7]),
  (11, [3, 1, 2, 6, 7]),
  (3, [4, 1, 2, 5, 6]),
  (11, [4, 1, 2, 7, 5]),
  (11, [4, 1, 2, 7, 6]),
  (0, [1, 2, 5, 6, 7]),
  (13, [1, 3, 6, 4, 5]),
  (13, [1, 4, 7, 3, 5]),
  (86, [3, 4, 1, 7, 6]),
  (3, [3, 1, 6, 5, 7]),
  (3, [4, 1, 7, 5, 6]),
  (13, [2, 3, 6, 4, 5]),
  (13, [2, 4, 7, 3, 5]),
  (86, [3, 4, 2, 7, 6]),
  (3, [3, 2, 6, 5, 7]),
  (3, [4, 2, 7, 5, 6]),
  (12, [3, 4, 7, 6, 5])
]
theorem tagsOK310_5 : checkFootprintTags host310 5 tags310_5 = true := by decide +kernel
theorem tagLabelsOK310_5 : checkTagLabels models5 tags310_5 = true := by decide +kernel

def tags310_6 : List (RootTag 8) := [
  (3302, [1, 2, 0, 5, 3, 4]),
  (3302, [1, 2, 3, 6, 0, 4]),
  (3302, [1, 2, 4, 7, 0, 3]),
  (1182, [0, 3, 1, 2, 6, 5]),
  (94, [0, 3, 1, 2, 5, 7]),
  (94, [3, 0, 1, 2, 6, 7]),
  (94, [0, 4, 1, 2, 5, 6]),
  (1182, [0, 4, 1, 2, 7, 5]),
  (94, [4, 0, 1, 2, 7, 6]),
  (11, [0, 1, 2, 5, 6, 7]),
  (1187, [1, 0, 3, 6, 5, 4]),
  (1187, [1, 0, 4, 7, 5, 3]),
  (1187, [1, 3, 4, 7, 6, 0]),
  (86, [0, 3, 1, 6, 5, 7]),
  (86, [0, 4, 1, 7, 5, 6]),
  (1187, [2, 0, 3, 6, 5, 4]),
  (1187, [2, 0, 4, 7, 5, 3]),
  (1187, [2, 3, 4, 7, 6, 0]),
  (86, [0, 3, 2, 6, 5, 7]),
  (86, [0, 4, 2, 7, 5, 6]),
  (1184, [0, 3, 4, 7, 6, 5]),
  (94, [3, 4, 1, 2, 6, 5]),
  (94, [4, 3, 1, 2, 7, 5]),
  (1182, [3, 4, 1, 2, 7, 6]),
  (11, [3, 1, 2, 6, 5, 7]),
  (11, [4, 1, 2, 7, 5, 6]),
  (86, [3, 4, 1, 7, 6, 5]),
  (86, [3, 4, 2, 7, 6, 5])
]
theorem tagsOK310_6 : checkFootprintTags host310 6 tags310_6 = true := by decide +kernel
theorem tagLabelsOK310_6 : checkTagLabels models6 tags310_6 = true := by decide +kernel

theorem valueTagged310_0 : bTagged0 host310 tags310_4 tags310_5 tags310_6 = 454753204070400000000000 := by decide +kernel
theorem valueTagged310_1 : bTagged1 host310 tags310_4 tags310_5 tags310_6 = 283830976512000000000000 := by decide +kernel
theorem valueTagged310_2 : bTagged2 host310 tags310_4 tags310_5 tags310_6 = 31522889664000000000000 := by decide +kernel
theorem valueTagged310_3 : bTagged3 host310 tags310_4 tags310_5 tags310_6 = 1698058891419974161372800 := by decide +kernel
theorem valueTagged310_4 : bTagged4 host310 tags310_4 tags310_5 tags310_6 = 0 := by decide +kernel
theorem valueTagged310_5 : bTagged5 host310 tags310_4 tags310_5 tags310_6 = 2185568919104198261875200 := by decide +kernel
theorem valueTagged310_6 : bTagged6 host310 tags310_4 tags310_5 tags310_6 = 0 := by decide +kernel
theorem valueTagged310_7 : bTagged7 host310 tags310_4 tags310_5 tags310_6 = -26916132670759769483635200 := by decide +kernel
theorem valueTagged310_8 : bTagged8 host310 tags310_4 tags310_5 tags310_6 = 0 := by decide +kernel
theorem valueTagged310_9 : bTagged9 host310 tags310_4 tags310_5 tags310_6 = 19152362081678438114380800 := by decide +kernel
theorem valueTagged310_10 : bTagged10 host310 tags310_4 tags310_5 tags310_6 = 0 := by decide +kernel
theorem valueTagged310_11 : bTagged11 host310 tags310_4 tags310_5 tags310_6 = 0 := by decide +kernel
theorem valueTagged310_12 : bTagged12 host310 tags310_4 tags310_5 tags310_6 = -9652584922457526002822400 := by decide +kernel
theorem valueTagged310_13 : bTagged13 host310 tags310_4 tags310_5 tags310_6 = 0 := by decide +kernel
theorem valueTagged310_14 : bTagged14 host310 tags310_4 tags310_5 tags310_6 = 0 := by decide +kernel
theorem valueTagged310_15 : bTagged15 host310 tags310_4 tags310_5 tags310_6 = 0 := by decide +kernel
theorem valueTagged310_16 : bTagged16 host310 tags310_4 tags310_5 tags310_6 = 10328233795815451137062400 := by decide +kernel
theorem valueTagged310_17 : bTagged17 host310 tags310_4 tags310_5 tags310_6 = 2023585366036176073267200 := by decide +kernel
theorem valueTagged310_18 : bTagged18 host310 tags310_4 tags310_5 tags310_6 = 883445715398973683577600 := by decide +kernel
theorem valueTagged310_19 : bTagged19 host310 tags310_4 tags310_5 tags310_6 = -530820165624945929089920 := by decide +kernel
end Erdos23Certificate103R1H8Core
