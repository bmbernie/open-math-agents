import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags299_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (30, [0, 4, 1, 2]),
  (11, [0, 1, 2, 5]),
  (11, [0, 1, 2, 6]),
  (11, [0, 1, 2, 7]),
  (11, [1, 0, 3, 4]),
  (13, [0, 1, 3, 5]),
  (13, [0, 1, 3, 6]),
  (13, [0, 1, 3, 7]),
  (13, [0, 1, 4, 5]),
  (13, [0, 1, 4, 6]),
  (13, [0, 1, 4, 7]),
  (11, [0, 1, 5, 6]),
  (11, [0, 1, 5, 7]),
  (11, [0, 1, 6, 7]),
  (11, [2, 0, 3, 4]),
  (13, [0, 2, 3, 5]),
  (13, [0, 2, 3, 6]),
  (13, [0, 2, 3, 7]),
  (13, [0, 2, 4, 5]),
  (13, [0, 2, 4, 6]),
  (13, [0, 2, 4, 7]),
  (11, [0, 2, 5, 6]),
  (11, [0, 2, 5, 7]),
  (11, [0, 2, 6, 7]),
  (1, [0, 5, 3, 4]),
  (1, [0, 6, 3, 4]),
  (1, [0, 7, 3, 4]),
  (3, [0, 5, 6, 3]),
  (3, [0, 5, 7, 3]),
  (3, [0, 6, 7, 3]),
  (3, [0, 5, 6, 4]),
  (3, [0, 5, 7, 4]),
  (3, [0, 6, 7, 4]),
  (11, [0, 5, 6, 7]),
  (30, [1, 2, 3, 4]),
  (3, [3, 1, 2, 5]),
  (3, [3, 1, 2, 6]),
  (3, [3, 1, 2, 7]),
  (3, [4, 1, 2, 5]),
  (3, [4, 1, 2, 6]),
  (3, [4, 1, 2, 7]),
  (0, [1, 2, 5, 6]),
  (0, [1, 2, 5, 7]),
  (0, [1, 2, 6, 7]),
  (3, [1, 3, 4, 5]),
  (3, [1, 3, 4, 6]),
  (3, [1, 3, 4, 7]),
  (1, [1, 3, 5, 6]),
  (1, [1, 3, 5, 7]),
  (1, [1, 3, 6, 7]),
  (1, [1, 4, 5, 6]),
  (1, [1, 4, 5, 7]),
  (1, [1, 4, 6, 7]),
  (0, [1, 5, 6, 7]),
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
theorem tagsOK299_4 : checkFootprintTags host299 4 tags299_4 = true := by decide +kernel
theorem tagLabelsOK299_4 : checkTagLabels models4 tags299_4 = true := by decide +kernel

def tags299_5 : List (RootTag 8) := [
  (222, [1, 2, 0, 3, 4]),
  (94, [0, 3, 1, 2, 5]),
  (94, [0, 3, 1, 2, 6]),
  (94, [0, 3, 1, 2, 7]),
  (94, [0, 4, 1, 2, 5]),
  (94, [0, 4, 1, 2, 6]),
  (94, [0, 4, 1, 2, 7]),
  (75, [0, 1, 2, 5, 6]),
  (75, [0, 1, 2, 5, 7]),
  (75, [0, 1, 2, 6, 7]),
  (77, [1, 0, 5, 3, 4]),
  (77, [1, 0, 6, 3, 4]),
  (77, [1, 0, 7, 3, 4]),
  (77, [0, 1, 3, 5, 6]),
  (77, [0, 1, 3, 5, 7]),
  (77, [0, 1, 3, 6, 7]),
  (77, [0, 1, 4, 5, 6]),
  (77, [0, 1, 4, 5, 7]),
  (77, [0, 1, 4, 6, 7]),
  (75, [0, 1, 5, 6, 7]),
  (77, [2, 0, 5, 3, 4]),
  (77, [2, 0, 6, 3, 4]),
  (77, [2, 0, 7, 3, 4]),
  (77, [0, 2, 3, 5, 6]),
  (77, [0, 2, 3, 5, 7]),
  (77, [0, 2, 3, 6, 7]),
  (77, [0, 2, 4, 5, 6]),
  (77, [0, 2, 4, 5, 7]),
  (77, [0, 2, 4, 6, 7]),
  (75, [0, 2, 5, 6, 7]),
  (3, [0, 5, 6, 3, 4]),
  (3, [0, 5, 7, 3, 4]),
  (3, [0, 6, 7, 3, 4]),
  (11, [0, 5, 6, 7, 3]),
  (11, [0, 5, 6, 7, 4]),
  (30, [1, 2, 3, 4, 5]),
  (30, [1, 2, 3, 4, 6]),
  (30, [1, 2, 3, 4, 7]),
  (3, [3, 1, 2, 5, 6]),
  (3, [3, 1, 2, 5, 7]),
  (3, [3, 1, 2, 6, 7]),
  (3, [4, 1, 2, 5, 6]),
  (3, [4, 1, 2, 5, 7]),
  (3, [4, 1, 2, 6, 7]),
  (0, [1, 2, 5, 6, 7]),
  (3, [1, 3, 4, 5, 6]),
  (3, [1, 3, 4, 5, 7]),
  (3, [1, 3, 4, 6, 7]),
  (1, [1, 3, 5, 6, 7]),
  (1, [1, 4, 5, 6, 7]),
  (3, [2, 3, 4, 5, 6]),
  (3, [2, 3, 4, 5, 7]),
  (3, [2, 3, 4, 6, 7]),
  (1, [2, 3, 5, 6, 7]),
  (1, [2, 4, 5, 6, 7]),
  (0, [3, 4, 5, 6, 7])
]
theorem tagsOK299_5 : checkFootprintTags host299 5 tags299_5 = true := by decide +kernel
theorem tagLabelsOK299_5 : checkTagLabels models5 tags299_5 = true := by decide +kernel

def tags299_6 : List (RootTag 8) := [
  (3302, [1, 2, 0, 5, 3, 4]),
  (3302, [1, 2, 0, 6, 3, 4]),
  (3302, [1, 2, 0, 7, 3, 4]),
  (1118, [0, 3, 1, 2, 5, 6]),
  (1118, [0, 3, 1, 2, 5, 7]),
  (1118, [0, 3, 1, 2, 6, 7]),
  (1118, [0, 4, 1, 2, 5, 6]),
  (1118, [0, 4, 1, 2, 5, 7]),
  (1118, [0, 4, 1, 2, 6, 7]),
  (1099, [0, 1, 2, 5, 6, 7]),
  (1109, [0, 1, 3, 4, 5, 6]),
  (1109, [0, 1, 3, 4, 5, 7]),
  (1109, [0, 1, 3, 4, 6, 7]),
  (1101, [0, 1, 3, 5, 6, 7]),
  (1101, [0, 1, 4, 5, 6, 7]),
  (1109, [0, 2, 3, 4, 5, 6]),
  (1109, [0, 2, 3, 4, 5, 7]),
  (1109, [0, 2, 3, 4, 6, 7]),
  (1101, [0, 2, 3, 5, 6, 7]),
  (1101, [0, 2, 4, 5, 6, 7]),
  (11, [0, 5, 6, 7, 3, 4]),
  (30, [1, 2, 3, 4, 5, 6]),
  (30, [1, 2, 3, 4, 5, 7]),
  (30, [1, 2, 3, 4, 6, 7]),
  (3, [3, 1, 2, 5, 6, 7]),
  (3, [4, 1, 2, 5, 6, 7]),
  (3, [1, 3, 4, 5, 6, 7]),
  (3, [2, 3, 4, 5, 6, 7])
]
theorem tagsOK299_6 : checkFootprintTags host299 6 tags299_6 = true := by decide +kernel
theorem tagLabelsOK299_6 : checkTagLabels models6 tags299_6 = true := by decide +kernel

theorem valueTagged299_0 : bTagged0 host299 tags299_4 tags299_5 tags299_6 = 5274414248601600000000000 := by decide +kernel
theorem valueTagged299_1 : bTagged1 host299 tags299_4 tags299_5 tags299_6 = -180419690496000000000000 := by decide +kernel
theorem valueTagged299_2 : bTagged2 host299 tags299_4 tags299_5 tags299_6 = 905549323680000000000000 := by decide +kernel
theorem valueTagged299_3 : bTagged3 host299 tags299_4 tags299_5 tags299_6 = 1698058891419974161372800 := by decide +kernel
theorem valueTagged299_4 : bTagged4 host299 tags299_4 tags299_5 tags299_6 = 0 := by decide +kernel
theorem valueTagged299_5 : bTagged5 host299 tags299_4 tags299_5 tags299_6 = -2040358500822422594073600 := by decide +kernel
theorem valueTagged299_6 : bTagged6 host299 tags299_4 tags299_5 tags299_6 = 0 := by decide +kernel
theorem valueTagged299_7 : bTagged7 host299 tags299_4 tags299_5 tags299_6 = 1465287320191136284800000 := by decide +kernel
theorem valueTagged299_8 : bTagged8 host299 tags299_4 tags299_5 tags299_6 = -3174531997103058942086400 := by decide +kernel
theorem valueTagged299_9 : bTagged9 host299 tags299_4 tags299_5 tags299_6 = 0 := by decide +kernel
theorem valueTagged299_10 : bTagged10 host299 tags299_4 tags299_5 tags299_6 = 0 := by decide +kernel
theorem valueTagged299_11 : bTagged11 host299 tags299_4 tags299_5 tags299_6 = 0 := by decide +kernel
theorem valueTagged299_12 : bTagged12 host299 tags299_4 tags299_5 tags299_6 = 2236008841681761172857600 := by decide +kernel
theorem valueTagged299_13 : bTagged13 host299 tags299_4 tags299_5 tags299_6 = 0 := by decide +kernel
theorem valueTagged299_14 : bTagged14 host299 tags299_4 tags299_5 tags299_6 = 0 := by decide +kernel
theorem valueTagged299_15 : bTagged15 host299 tags299_4 tags299_5 tags299_6 = -4592058464643407786188800 := by decide +kernel
theorem valueTagged299_16 : bTagged16 host299 tags299_4 tags299_5 tags299_6 = -939987538444800000000000 := by decide +kernel
theorem valueTagged299_17 : bTagged17 host299 tags299_4 tags299_5 tags299_6 = 1520186062029169934762880 := by decide +kernel
theorem valueTagged299_18 : bTagged18 host299 tags299_4 tags299_5 tags299_6 = -1490280987741252633216000 := by decide +kernel
theorem valueTagged299_19 : bTagged19 host299 tags299_4 tags299_5 tags299_6 = -740150580986951305799040 := by decide +kernel
end Erdos23Certificate103R1H8Core
