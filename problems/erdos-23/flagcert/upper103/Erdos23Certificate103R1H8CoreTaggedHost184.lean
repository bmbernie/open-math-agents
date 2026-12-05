import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags184_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (13, [0, 1, 5, 2]),
  (13, [0, 2, 6, 1]),
  (3, [0, 1, 2, 7]),
  (13, [0, 1, 3, 4]),
  (11, [1, 0, 3, 5]),
  (3, [1, 0, 3, 6]),
  (13, [1, 3, 7, 0]),
  (30, [0, 5, 1, 4]),
  (13, [0, 4, 6, 1]),
  (3, [0, 1, 4, 7]),
  (3, [1, 0, 5, 6]),
  (13, [1, 5, 7, 0]),
  (12, [0, 6, 7, 1]),
  (13, [0, 2, 3, 4]),
  (3, [2, 0, 3, 5]),
  (11, [2, 0, 3, 6]),
  (13, [2, 3, 7, 0]),
  (13, [0, 4, 5, 2]),
  (30, [0, 6, 2, 4]),
  (3, [0, 2, 4, 7]),
  (3, [2, 0, 6, 5]),
  (12, [0, 5, 7, 2]),
  (13, [2, 6, 7, 0]),
  (3, [4, 0, 5, 3]),
  (3, [4, 0, 6, 3]),
  (12, [0, 3, 7, 4]),
  (0, [0, 3, 5, 6]),
  (3, [7, 3, 5, 0]),
  (3, [7, 3, 6, 0]),
  (11, [4, 0, 5, 6]),
  (13, [4, 5, 7, 0]),
  (13, [4, 6, 7, 0]),
  (3, [7, 5, 6, 0]),
  (3, [3, 1, 2, 4]),
  (13, [1, 3, 2, 5]),
  (13, [2, 3, 1, 6]),
  (11, [3, 1, 2, 7]),
  (3, [5, 1, 4, 2]),
  (3, [6, 2, 4, 1]),
  (0, [1, 2, 4, 7]),
  (12, [1, 2, 6, 5]),
  (3, [5, 1, 7, 2]),
  (3, [6, 2, 7, 1]),
  (13, [1, 5, 4, 3]),
  (12, [1, 4, 6, 3]),
  (3, [3, 1, 7, 4]),
  (3, [1, 3, 5, 6]),
  (30, [1, 7, 3, 5]),
  (13, [3, 7, 6, 1]),
  (13, [4, 5, 1, 6]),
  (11, [5, 1, 4, 7]),
  (3, [6, 4, 7, 1]),
  (13, [5, 7, 6, 1]),
  (12, [2, 4, 5, 3]),
  (13, [2, 6, 4, 3]),
  (3, [3, 2, 7, 4]),
  (3, [2, 3, 6, 5]),
  (13, [3, 7, 5, 2]),
  (30, [2, 7, 3, 6]),
  (13, [4, 6, 2, 5]),
  (3, [5, 4, 7, 2]),
  (11, [6, 2, 4, 7]),
  (13, [6, 7, 5, 2]),
  (3, [4, 5, 6, 3]),
  (13, [5, 7, 3, 4]),
  (13, [6, 7, 3, 4]),
  (11, [7, 3, 5, 6]),
  (30, [4, 7, 5, 6])
]
theorem tagsOK184_4 : checkFootprintTags host184 4 tags184_4 = true := by decide +kernel
theorem tagLabelsOK184_4 : checkTagLabels models4 tags184_4 = true := by decide +kernel

def tags184_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [1, 2, 0, 3, 5]),
  (94, [2, 1, 0, 3, 6]),
  (94, [3, 0, 1, 2, 7]),
  (94, [0, 5, 1, 4, 2]),
  (94, [0, 6, 2, 4, 1]),
  (11, [0, 1, 2, 4, 7]),
  (86, [1, 2, 0, 6, 5]),
  (86, [0, 5, 1, 7, 2]),
  (86, [0, 6, 2, 7, 1]),
  (94, [1, 4, 0, 5, 3]),
  (86, [1, 4, 0, 6, 3]),
  (86, [0, 3, 1, 7, 4]),
  (11, [1, 0, 3, 5, 6]),
  (94, [1, 7, 3, 5, 0]),
  (86, [1, 7, 3, 6, 0]),
  (94, [4, 1, 0, 5, 6]),
  (94, [5, 0, 1, 4, 7]),
  (86, [0, 6, 4, 7, 1]),
  (86, [1, 7, 5, 6, 0]),
  (86, [2, 4, 0, 5, 3]),
  (94, [2, 4, 0, 6, 3]),
  (86, [0, 3, 2, 7, 4]),
  (11, [2, 0, 3, 6, 5]),
  (86, [2, 7, 3, 5, 0]),
  (94, [2, 7, 3, 6, 0]),
  (94, [4, 2, 0, 6, 5]),
  (86, [0, 5, 4, 7, 2]),
  (94, [6, 0, 2, 4, 7]),
  (86, [2, 7, 6, 5, 0]),
  (11, [4, 0, 5, 6, 3]),
  (86, [4, 7, 5, 3, 0]),
  (86, [4, 7, 6, 3, 0]),
  (11, [7, 3, 5, 6, 0]),
  (94, [4, 7, 5, 6, 0]),
  (86, [3, 5, 1, 4, 2]),
  (86, [3, 6, 2, 4, 1]),
  (11, [3, 1, 2, 7, 4]),
  (86, [1, 2, 3, 6, 5]),
  (94, [3, 5, 1, 7, 2]),
  (94, [3, 6, 2, 7, 1]),
  (86, [5, 6, 4, 2, 1]),
  (11, [5, 1, 4, 7, 2]),
  (11, [6, 2, 4, 7, 1]),
  (86, [5, 6, 7, 2, 1]),
  (86, [1, 4, 5, 6, 3]),
  (94, [5, 3, 1, 7, 4]),
  (86, [3, 6, 7, 4, 1]),
  (94, [7, 1, 3, 5, 6]),
  (94, [5, 6, 4, 7, 1]),
  (86, [2, 4, 6, 5, 3]),
  (86, [3, 5, 7, 4, 2]),
  (94, [6, 3, 2, 7, 4]),
  (94, [7, 2, 3, 6, 5]),
  (94, [6, 5, 4, 7, 2]),
  (94, [7, 4, 5, 6, 3])
]
theorem tagsOK184_5 : checkFootprintTags host184 5 tags184_5 = true := by decide +kernel
theorem tagLabelsOK184_5 : checkTagLabels models5 tags184_5 = true := by decide +kernel

def tags184_6 : List (RootTag 8) := [
  (3448, [0, 3, 5, 1, 4, 2]),
  (3448, [0, 3, 6, 2, 4, 1]),
  (1182, [0, 3, 1, 2, 7, 4]),
  (1182, [1, 2, 0, 3, 6, 5]),
  (3448, [1, 2, 7, 3, 5, 0]),
  (3448, [2, 1, 7, 3, 6, 0]),
  (3448, [0, 5, 6, 4, 2, 1]),
  (1182, [0, 5, 1, 4, 7, 2]),
  (1182, [0, 6, 2, 4, 7, 1]),
  (3440, [0, 5, 6, 7, 2, 1]),
  (1182, [1, 4, 0, 5, 6, 3]),
  (3448, [1, 4, 7, 5, 3, 0]),
  (3440, [0, 3, 6, 7, 4, 1]),
  (1182, [1, 7, 3, 5, 6, 0]),
  (3448, [4, 1, 7, 5, 6, 0]),
  (1182, [2, 4, 0, 6, 5, 3]),
  (3440, [0, 3, 5, 7, 4, 2]),
  (3448, [2, 4, 7, 6, 3, 0]),
  (1182, [2, 7, 3, 6, 5, 0]),
  (3448, [4, 2, 7, 6, 5, 0]),
  (1182, [4, 7, 5, 6, 3, 0]),
  (3440, [1, 2, 4, 6, 5, 3]),
  (1182, [3, 5, 1, 7, 4, 2]),
  (1182, [3, 6, 2, 7, 4, 1]),
  (3448, [3, 5, 6, 7, 2, 1]),
  (1182, [5, 6, 4, 7, 2, 1]),
  (3448, [5, 3, 6, 7, 4, 1]),
  (3448, [6, 3, 5, 7, 4, 2])
]
theorem tagsOK184_6 : checkFootprintTags host184 6 tags184_6 = true := by decide +kernel
theorem tagLabelsOK184_6 : checkTagLabels models6 tags184_6 = true := by decide +kernel

theorem valueTagged184_0 : bTagged0 host184 tags184_4 tags184_5 tags184_6 = -878734209024000000000000 := by decide +kernel
theorem valueTagged184_1 : bTagged1 host184 tags184_4 tags184_5 tags184_6 = 0 := by decide +kernel
theorem valueTagged184_2 : bTagged2 host184 tags184_4 tags184_5 tags184_6 = 0 := by decide +kernel
theorem valueTagged184_3 : bTagged3 host184 tags184_4 tags184_5 tags184_6 = 0 := by decide +kernel
theorem valueTagged184_4 : bTagged4 host184 tags184_4 tags184_5 tags184_6 = 0 := by decide +kernel
theorem valueTagged184_5 : bTagged5 host184 tags184_4 tags184_5 tags184_6 = 0 := by decide +kernel
theorem valueTagged184_6 : bTagged6 host184 tags184_4 tags184_5 tags184_6 = 0 := by decide +kernel
theorem valueTagged184_7 : bTagged7 host184 tags184_4 tags184_5 tags184_6 = 0 := by decide +kernel
theorem valueTagged184_8 : bTagged8 host184 tags184_4 tags184_5 tags184_6 = 0 := by decide +kernel
theorem valueTagged184_9 : bTagged9 host184 tags184_4 tags184_5 tags184_6 = -7212144797443982377958400 := by decide +kernel
theorem valueTagged184_10 : bTagged10 host184 tags184_4 tags184_5 tags184_6 = 0 := by decide +kernel
theorem valueTagged184_11 : bTagged11 host184 tags184_4 tags184_5 tags184_6 = 0 := by decide +kernel
theorem valueTagged184_12 : bTagged12 host184 tags184_4 tags184_5 tags184_6 = 0 := by decide +kernel
theorem valueTagged184_13 : bTagged13 host184 tags184_4 tags184_5 tags184_6 = -70220449799305501109299200 := by decide +kernel
theorem valueTagged184_14 : bTagged14 host184 tags184_4 tags184_5 tags184_6 = 78531942635072492623488000 := by decide +kernel
theorem valueTagged184_15 : bTagged15 host184 tags184_4 tags184_5 tags184_6 = 0 := by decide +kernel
theorem valueTagged184_16 : bTagged16 host184 tags184_4 tags184_5 tags184_6 = 0 := by decide +kernel
theorem valueTagged184_17 : bTagged17 host184 tags184_4 tags184_5 tags184_6 = 0 := by decide +kernel
theorem valueTagged184_18 : bTagged18 host184 tags184_4 tags184_5 tags184_6 = -552208222300938459713280 := by decide +kernel
theorem valueTagged184_19 : bTagged19 host184 tags184_4 tags184_5 tags184_6 = 273244433301069570662400 := by decide +kernel
end Erdos23Certificate103R1H8Core
