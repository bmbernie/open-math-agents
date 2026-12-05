import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags195_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (30, [0, 5, 1, 2]),
  (11, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (13, [1, 3, 4, 0]),
  (11, [1, 0, 3, 5]),
  (13, [0, 1, 3, 6]),
  (3, [1, 0, 3, 7]),
  (3, [1, 0, 5, 4]),
  (3, [0, 1, 6, 4]),
  (1, [0, 1, 4, 7]),
  (30, [0, 5, 1, 6]),
  (3, [1, 0, 5, 7]),
  (13, [0, 6, 7, 1]),
  (13, [2, 4, 3, 0]),
  (3, [2, 0, 5, 3]),
  (3, [0, 2, 6, 3]),
  (1, [0, 2, 3, 7]),
  (11, [2, 0, 4, 5]),
  (13, [0, 2, 4, 6]),
  (3, [2, 0, 4, 7]),
  (30, [0, 5, 2, 6]),
  (3, [2, 0, 5, 7]),
  (13, [0, 6, 7, 2]),
  (1, [3, 4, 0, 5]),
  (12, [0, 3, 4, 6]),
  (1, [3, 4, 0, 7]),
  (3, [6, 0, 5, 3]),
  (0, [0, 3, 5, 7]),
  (3, [6, 0, 7, 3]),
  (3, [6, 0, 5, 4]),
  (0, [0, 4, 5, 7]),
  (3, [6, 0, 7, 4]),
  (11, [6, 0, 5, 7]),
  (13, [3, 4, 2, 1]),
  (13, [1, 5, 2, 3]),
  (1, [1, 3, 2, 6]),
  (1, [1, 3, 2, 7]),
  (13, [2, 5, 1, 4]),
  (1, [2, 4, 1, 6]),
  (1, [2, 4, 1, 7]),
  (11, [5, 1, 2, 6]),
  (3, [5, 1, 2, 7]),
  (1, [6, 7, 1, 2]),
  (13, [1, 3, 4, 5]),
  (3, [3, 1, 4, 6]),
  (3, [3, 1, 4, 7]),
  (13, [1, 5, 6, 3]),
  (3, [1, 3, 5, 7]),
  (12, [1, 6, 7, 3]),
  (3, [5, 1, 6, 4]),
  (1, [1, 5, 4, 7]),
  (1, [6, 7, 1, 4]),
  (13, [5, 6, 7, 1]),
  (13, [2, 4, 3, 5]),
  (3, [4, 2, 3, 6]),
  (3, [4, 2, 3, 7]),
  (3, [5, 2, 6, 3]),
  (1, [2, 5, 3, 7]),
  (1, [6, 7, 2, 3]),
  (13, [2, 5, 6, 4]),
  (3, [2, 4, 5, 7]),
  (12, [2, 6, 7, 4]),
  (13, [5, 6, 7, 2]),
  (12, [3, 5, 6, 4]),
  (1, [3, 4, 5, 7]),
  (12, [3, 6, 7, 4]),
  (3, [6, 5, 7, 3]),
  (3, [6, 5, 7, 4])
]
theorem tagsOK195_4 : checkFootprintTags host195 4 tags195_4 = true := by decide +kernel
theorem tagLabelsOK195_4 : checkTagLabels models4 tags195_4 = true := by decide +kernel

def tags195_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (94, [1, 2, 0, 5, 3]),
  (77, [0, 1, 3, 2, 6]),
  (13, [0, 1, 3, 2, 7]),
  (94, [2, 1, 0, 5, 4]),
  (77, [0, 2, 4, 1, 6]),
  (13, [0, 2, 4, 1, 7]),
  (222, [0, 5, 1, 2, 6]),
  (30, [0, 5, 1, 2, 7]),
  (77, [0, 6, 7, 1, 2]),
  (77, [1, 3, 4, 0, 5]),
  (86, [0, 3, 1, 4, 6]),
  (13, [1, 3, 4, 0, 7]),
  (94, [1, 6, 0, 5, 3]),
  (11, [1, 0, 3, 5, 7]),
  (86, [1, 6, 0, 7, 3]),
  (30, [0, 5, 1, 6, 4]),
  (3, [1, 0, 5, 4, 7]),
  (13, [0, 6, 7, 1, 4]),
  (94, [6, 1, 0, 5, 7]),
  (77, [2, 4, 3, 0, 5]),
  (86, [0, 4, 2, 3, 6]),
  (13, [2, 4, 3, 0, 7]),
  (30, [0, 5, 2, 6, 3]),
  (3, [2, 0, 5, 3, 7]),
  (13, [0, 6, 7, 2, 3]),
  (94, [2, 6, 0, 5, 4]),
  (11, [2, 0, 4, 5, 7]),
  (86, [2, 6, 0, 7, 4]),
  (94, [6, 2, 0, 5, 7]),
  (76, [6, 3, 4, 0, 5]),
  (1, [3, 4, 0, 5, 7]),
  (76, [6, 3, 4, 0, 7]),
  (11, [6, 0, 5, 7, 3]),
  (11, [6, 0, 5, 7, 4]),
  (236, [1, 2, 4, 3, 5]),
  (13, [3, 4, 2, 1, 6]),
  (13, [3, 4, 2, 1, 7]),
  (77, [5, 1, 3, 2, 6]),
  (13, [1, 5, 2, 3, 7]),
  (12, [1, 6, 7, 3, 2]),
  (77, [5, 2, 4, 1, 6]),
  (13, [2, 5, 1, 4, 7]),
  (12, [2, 6, 7, 4, 1]),
  (77, [5, 6, 7, 1, 2]),
  (86, [3, 5, 1, 6, 4]),
  (13, [1, 3, 4, 5, 7]),
  (76, [3, 6, 7, 1, 4]),
  (86, [1, 6, 5, 7, 3]),
  (13, [5, 6, 7, 1, 4]),
  (86, [4, 5, 2, 6, 3]),
  (13, [2, 4, 3, 5, 7]),
  (76, [4, 6, 7, 2, 3]),
  (13, [5, 6, 7, 2, 3]),
  (86, [2, 6, 5, 7, 4]),
  (76, [6, 3, 4, 5, 7])
]
theorem tagsOK195_5 : checkFootprintTags host195 5 tags195_5 = true := by decide +kernel
theorem tagLabelsOK195_5 : checkTagLabels models5 tags195_5 = true := by decide +kernel

def tags195_6 : List (RootTag 8) := [
  (3308, [1, 2, 4, 3, 0, 5]),
  (1260, [0, 3, 4, 2, 1, 6]),
  (236, [0, 3, 4, 2, 1, 7]),
  (3302, [0, 5, 1, 3, 2, 6]),
  (94, [1, 2, 0, 5, 3, 7]),
  (1187, [0, 1, 6, 7, 3, 2]),
  (3302, [0, 5, 2, 4, 1, 6]),
  (94, [2, 1, 0, 5, 4, 7]),
  (1187, [0, 2, 6, 7, 4, 1]),
  (3302, [0, 5, 6, 7, 1, 2]),
  (3298, [1, 6, 3, 4, 0, 5]),
  (77, [1, 3, 4, 0, 5, 7]),
  (1196, [3, 6, 0, 1, 7, 4]),
  (1182, [1, 6, 0, 5, 7, 3]),
  (94, [6, 1, 0, 5, 7, 4]),
  (3298, [2, 6, 4, 3, 0, 5]),
  (77, [2, 4, 3, 0, 5, 7]),
  (1196, [4, 6, 0, 2, 7, 3]),
  (94, [6, 2, 0, 5, 7, 3]),
  (1182, [2, 6, 0, 5, 7, 4]),
  (1100, [6, 3, 4, 0, 5, 7]),
  (1260, [5, 3, 4, 2, 1, 6]),
  (236, [1, 2, 4, 3, 5, 7]),
  (1185, [3, 4, 6, 7, 2, 1]),
  (1187, [5, 1, 6, 7, 3, 2]),
  (1187, [5, 2, 6, 7, 4, 1]),
  (1196, [3, 6, 5, 1, 7, 4]),
  (1196, [4, 6, 5, 2, 7, 3])
]
theorem tagsOK195_6 : checkFootprintTags host195 6 tags195_6 = true := by decide +kernel
theorem tagLabelsOK195_6 : checkTagLabels models6 tags195_6 = true := by decide +kernel

theorem valueTagged195_0 : bTagged0 host195 tags195_4 tags195_5 tags195_6 = -163240655846400000000000 := by decide +kernel
theorem valueTagged195_1 : bTagged1 host195 tags195_4 tags195_5 tags195_6 = 0 := by decide +kernel
theorem valueTagged195_2 : bTagged2 host195 tags195_4 tags195_5 tags195_6 = -1124181794112000000000000 := by decide +kernel
theorem valueTagged195_3 : bTagged3 host195 tags195_4 tags195_5 tags195_6 = 397467383259974161372800 := by decide +kernel
theorem valueTagged195_4 : bTagged4 host195 tags195_4 tags195_5 tags195_6 = 0 := by decide +kernel
theorem valueTagged195_5 : bTagged5 host195 tags195_4 tags195_5 tags195_6 = 0 := by decide +kernel
theorem valueTagged195_6 : bTagged6 host195 tags195_4 tags195_5 tags195_6 = 9245632608373109891040000 := by decide +kernel
theorem valueTagged195_7 : bTagged7 host195 tags195_4 tags195_5 tags195_6 = -11685982274878786546233600 := by decide +kernel
theorem valueTagged195_8 : bTagged8 host195 tags195_4 tags195_5 tags195_6 = 0 := by decide +kernel
theorem valueTagged195_9 : bTagged9 host195 tags195_4 tags195_5 tags195_6 = 20262275394062718579321600 := by decide +kernel
theorem valueTagged195_10 : bTagged10 host195 tags195_4 tags195_5 tags195_6 = -7065947398296229479936000 := by decide +kernel
theorem valueTagged195_11 : bTagged11 host195 tags195_4 tags195_5 tags195_6 = -11024958490088138381905920 := by decide +kernel
theorem valueTagged195_12 : bTagged12 host195 tags195_4 tags195_5 tags195_6 = 3678103152956837179584000 := by decide +kernel
theorem valueTagged195_13 : bTagged13 host195 tags195_4 tags195_5 tags195_6 = -5696748812119328629718400 := by decide +kernel
theorem valueTagged195_14 : bTagged14 host195 tags195_4 tags195_5 tags195_6 = 0 := by decide +kernel
theorem valueTagged195_15 : bTagged15 host195 tags195_4 tags195_5 tags195_6 = -183411856557356534841600 := by decide +kernel
theorem valueTagged195_16 : bTagged16 host195 tags195_4 tags195_5 tags195_6 = 0 := by decide +kernel
theorem valueTagged195_17 : bTagged17 host195 tags195_4 tags195_5 tags195_6 = 3023032733726278928880960 := by decide +kernel
theorem valueTagged195_18 : bTagged18 host195 tags195_4 tags195_5 tags195_6 = -179593146986529090245760 := by decide +kernel
theorem valueTagged195_19 : bTagged19 host195 tags195_4 tags195_5 tags195_6 = 459481100599197650360640 := by decide +kernel
end Erdos23Certificate103R1H8Core
