import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags289_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (13, [0, 1, 5, 2]),
  (13, [0, 2, 6, 1]),
  (11, [0, 1, 2, 7]),
  (13, [0, 1, 3, 4]),
  (11, [1, 0, 3, 5]),
  (3, [1, 0, 3, 6]),
  (13, [0, 1, 3, 7]),
  (30, [0, 5, 1, 4]),
  (13, [0, 4, 6, 1]),
  (11, [0, 1, 4, 7]),
  (3, [1, 0, 5, 6]),
  (13, [0, 1, 5, 7]),
  (3, [0, 1, 7, 6]),
  (13, [0, 2, 3, 4]),
  (3, [2, 0, 3, 5]),
  (11, [2, 0, 3, 6]),
  (13, [0, 2, 3, 7]),
  (13, [0, 4, 5, 2]),
  (30, [0, 6, 2, 4]),
  (11, [0, 2, 4, 7]),
  (3, [2, 0, 6, 5]),
  (3, [0, 2, 7, 5]),
  (13, [0, 2, 6, 7]),
  (3, [4, 0, 5, 3]),
  (3, [4, 0, 6, 3]),
  (3, [0, 4, 7, 3]),
  (0, [0, 3, 5, 6]),
  (1, [0, 7, 3, 5]),
  (1, [0, 7, 3, 6]),
  (11, [4, 0, 5, 6]),
  (13, [0, 4, 5, 7]),
  (13, [0, 4, 6, 7]),
  (1, [0, 7, 5, 6]),
  (3, [3, 1, 2, 4]),
  (13, [1, 3, 2, 5]),
  (13, [2, 3, 1, 6]),
  (3, [3, 1, 2, 7]),
  (3, [5, 1, 4, 2]),
  (3, [6, 2, 4, 1]),
  (0, [1, 2, 4, 7]),
  (12, [1, 2, 6, 5]),
  (1, [1, 5, 2, 7]),
  (1, [2, 6, 1, 7]),
  (13, [1, 5, 4, 3]),
  (12, [1, 4, 6, 3]),
  (1, [1, 3, 4, 7]),
  (3, [1, 3, 5, 6]),
  (3, [1, 3, 5, 7]),
  (1, [1, 3, 6, 7]),
  (13, [4, 5, 1, 6]),
  (3, [5, 1, 4, 7]),
  (1, [4, 6, 1, 7]),
  (1, [1, 5, 6, 7]),
  (12, [2, 4, 5, 3]),
  (13, [2, 6, 4, 3]),
  (1, [2, 3, 4, 7]),
  (3, [2, 3, 6, 5]),
  (1, [2, 3, 5, 7]),
  (3, [2, 3, 6, 7]),
  (13, [4, 6, 2, 5]),
  (1, [4, 5, 2, 7]),
  (3, [6, 2, 4, 7]),
  (1, [2, 6, 5, 7]),
  (3, [4, 5, 6, 3]),
  (1, [4, 5, 3, 7]),
  (1, [4, 6, 3, 7]),
  (0, [3, 5, 6, 7]),
  (3, [4, 5, 6, 7])
]
theorem tagsOK289_4 : checkFootprintTags host289 4 tags289_4 = true := by decide +kernel
theorem tagLabelsOK289_4 : checkTagLabels models4 tags289_4 = true := by decide +kernel

def tags289_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [1, 2, 0, 3, 5]),
  (94, [2, 1, 0, 3, 6]),
  (94, [0, 3, 1, 2, 7]),
  (94, [0, 5, 1, 4, 2]),
  (94, [0, 6, 2, 4, 1]),
  (75, [0, 1, 2, 4, 7]),
  (86, [1, 2, 0, 6, 5]),
  (77, [0, 1, 5, 2, 7]),
  (77, [0, 2, 6, 1, 7]),
  (94, [1, 4, 0, 5, 3]),
  (86, [1, 4, 0, 6, 3]),
  (77, [0, 1, 3, 4, 7]),
  (11, [1, 0, 3, 5, 6]),
  (77, [1, 0, 7, 3, 5]),
  (13, [0, 1, 3, 7, 6]),
  (94, [4, 1, 0, 5, 6]),
  (94, [0, 5, 1, 4, 7]),
  (77, [0, 4, 6, 1, 7]),
  (13, [0, 1, 5, 7, 6]),
  (86, [2, 4, 0, 5, 3]),
  (94, [2, 4, 0, 6, 3]),
  (77, [0, 2, 3, 4, 7]),
  (11, [2, 0, 3, 6, 5]),
  (13, [0, 2, 3, 7, 5]),
  (77, [2, 0, 7, 3, 6]),
  (94, [4, 2, 0, 6, 5]),
  (77, [0, 4, 5, 2, 7]),
  (94, [0, 6, 2, 4, 7]),
  (13, [0, 2, 6, 7, 5]),
  (11, [4, 0, 5, 6, 3]),
  (13, [0, 4, 5, 7, 3]),
  (13, [0, 4, 6, 7, 3]),
  (1, [0, 7, 3, 5, 6]),
  (77, [4, 0, 7, 5, 6]),
  (86, [3, 5, 1, 4, 2]),
  (86, [3, 6, 2, 4, 1]),
  (3, [3, 1, 2, 4, 7]),
  (86, [1, 2, 3, 6, 5]),
  (13, [1, 3, 2, 5, 7]),
  (13, [2, 3, 1, 6, 7]),
  (86, [5, 6, 4, 2, 1]),
  (3, [5, 1, 4, 2, 7]),
  (3, [6, 2, 4, 1, 7]),
  (12, [1, 2, 6, 5, 7]),
  (86, [1, 4, 5, 6, 3]),
  (13, [1, 5, 4, 3, 7]),
  (12, [1, 4, 6, 3, 7]),
  (3, [1, 3, 5, 6, 7]),
  (13, [4, 5, 1, 6, 7]),
  (86, [2, 4, 6, 5, 3]),
  (12, [2, 4, 5, 3, 7]),
  (13, [2, 6, 4, 3, 7]),
  (3, [2, 3, 6, 5, 7]),
  (13, [4, 6, 2, 5, 7]),
  (3, [4, 5, 6, 3, 7])
]
theorem tagsOK289_5 : checkFootprintTags host289 5 tags289_5 = true := by decide +kernel
theorem tagLabelsOK289_5 : checkTagLabels models5 tags289_5 = true := by decide +kernel

def tags289_6 : List (RootTag 8) := [
  (3448, [0, 3, 5, 1, 4, 2]),
  (3448, [0, 3, 6, 2, 4, 1]),
  (1118, [0, 3, 1, 2, 4, 7]),
  (1182, [1, 2, 0, 3, 6, 5]),
  (1197, [0, 1, 3, 2, 5, 7]),
  (1197, [0, 2, 3, 1, 6, 7]),
  (3448, [0, 5, 6, 4, 2, 1]),
  (1118, [0, 5, 1, 4, 2, 7]),
  (1118, [0, 6, 2, 4, 1, 7]),
  (1187, [0, 1, 2, 6, 5, 7]),
  (1182, [1, 4, 0, 5, 6, 3]),
  (1197, [0, 1, 5, 4, 3, 7]),
  (1187, [0, 1, 4, 6, 3, 7]),
  (77, [1, 0, 7, 3, 5, 6]),
  (1197, [0, 4, 5, 1, 6, 7]),
  (1182, [2, 4, 0, 6, 5, 3]),
  (1187, [0, 2, 4, 5, 3, 7]),
  (1197, [0, 2, 6, 4, 3, 7]),
  (77, [2, 0, 7, 3, 6, 5]),
  (1197, [0, 4, 6, 2, 5, 7]),
  (77, [4, 0, 7, 5, 6, 3]),
  (3440, [1, 2, 4, 6, 5, 3]),
  (86, [3, 5, 1, 4, 2, 7]),
  (86, [3, 6, 2, 4, 1, 7]),
  (86, [1, 2, 3, 6, 5, 7]),
  (86, [5, 6, 4, 2, 1, 7]),
  (86, [1, 4, 5, 6, 3, 7]),
  (86, [2, 4, 6, 5, 3, 7])
]
theorem tagsOK289_6 : checkFootprintTags host289 6 tags289_6 = true := by decide +kernel
theorem tagLabelsOK289_6 : checkTagLabels models6 tags289_6 = true := by decide +kernel

theorem valueTagged289_0 : bTagged0 host289 tags289_4 tags289_5 tags289_6 = 5066585751513600000000000 := by decide +kernel
theorem valueTagged289_1 : bTagged1 host289 tags289_4 tags289_5 tags289_6 = 0 := by decide +kernel
theorem valueTagged289_2 : bTagged2 host289 tags289_4 tags289_5 tags289_6 = 586309653504000000000000 := by decide +kernel
theorem valueTagged289_3 : bTagged3 host289 tags289_4 tags289_5 tags289_6 = 0 := by decide +kernel
theorem valueTagged289_4 : bTagged4 host289 tags289_4 tags289_5 tags289_6 = 0 := by decide +kernel
theorem valueTagged289_5 : bTagged5 host289 tags289_4 tags289_5 tags289_6 = 0 := by decide +kernel
theorem valueTagged289_6 : bTagged6 host289 tags289_4 tags289_5 tags289_6 = -11032292696769834404256000 := by decide +kernel
theorem valueTagged289_7 : bTagged7 host289 tags289_4 tags289_5 tags289_6 = 10530287250750722646028800 := by decide +kernel
theorem valueTagged289_8 : bTagged8 host289 tags289_4 tags289_5 tags289_6 = -2357684169701047004563200 := by decide +kernel
theorem valueTagged289_9 : bTagged9 host289 tags289_4 tags289_5 tags289_6 = -656104850089251050332800 := by decide +kernel
theorem valueTagged289_10 : bTagged10 host289 tags289_4 tags289_5 tags289_6 = 0 := by decide +kernel
theorem valueTagged289_11 : bTagged11 host289 tags289_4 tags289_5 tags289_6 = -8602064947308680920051200 := by decide +kernel
theorem valueTagged289_12 : bTagged12 host289 tags289_4 tags289_5 tags289_6 = 0 := by decide +kernel
theorem valueTagged289_13 : bTagged13 host289 tags289_4 tags289_5 tags289_6 = 1105870130721181210348800 := by decide +kernel
theorem valueTagged289_14 : bTagged14 host289 tags289_4 tags289_5 tags289_6 = -10820149102394955187056000 := by decide +kernel
theorem valueTagged289_15 : bTagged15 host289 tags289_4 tags289_5 tags289_6 = 0 := by decide +kernel
theorem valueTagged289_16 : bTagged16 host289 tags289_4 tags289_5 tags289_6 = 0 := by decide +kernel
theorem valueTagged289_17 : bTagged17 host289 tags289_4 tags289_5 tags289_6 = -112450029922486741763520 := by decide +kernel
theorem valueTagged289_18 : bTagged18 host289 tags289_4 tags289_5 tags289_6 = -316142982617578898803200 := by decide +kernel
theorem valueTagged289_19 : bTagged19 host289 tags289_4 tags289_5 tags289_6 = -1567019953108377213940800 := by decide +kernel
end Erdos23Certificate103R1H8Core
