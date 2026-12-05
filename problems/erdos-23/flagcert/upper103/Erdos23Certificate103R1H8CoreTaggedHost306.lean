import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags306_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (30, [0, 4, 1, 2]),
  (11, [0, 1, 2, 5]),
  (13, [0, 1, 6, 2]),
  (3, [0, 1, 2, 7]),
  (11, [1, 0, 3, 4]),
  (13, [0, 1, 3, 5]),
  (11, [1, 0, 3, 6]),
  (13, [1, 3, 7, 0]),
  (13, [0, 1, 4, 5]),
  (11, [1, 0, 4, 6]),
  (3, [1, 0, 4, 7]),
  (13, [0, 1, 6, 5]),
  (3, [0, 1, 5, 7]),
  (3, [1, 0, 6, 7]),
  (11, [2, 0, 3, 4]),
  (13, [0, 2, 3, 5]),
  (3, [2, 0, 3, 6]),
  (13, [2, 3, 7, 0]),
  (13, [0, 2, 4, 5]),
  (3, [2, 0, 4, 6]),
  (3, [2, 0, 4, 7]),
  (3, [0, 2, 5, 6]),
  (3, [0, 2, 5, 7]),
  (1, [0, 2, 6, 7]),
  (1, [0, 5, 3, 4]),
  (0, [0, 3, 4, 6]),
  (1, [3, 7, 0, 4]),
  (1, [0, 5, 3, 6]),
  (12, [0, 3, 7, 5]),
  (1, [3, 7, 0, 6]),
  (1, [0, 5, 4, 6]),
  (1, [0, 5, 4, 7]),
  (0, [0, 4, 6, 7]),
  (1, [0, 5, 6, 7]),
  (30, [1, 2, 3, 4]),
  (3, [3, 1, 2, 5]),
  (13, [1, 3, 2, 6]),
  (11, [3, 1, 2, 7]),
  (3, [4, 1, 2, 5]),
  (13, [1, 4, 2, 6]),
  (3, [4, 1, 2, 7]),
  (1, [1, 6, 2, 5]),
  (0, [1, 2, 5, 7]),
  (1, [1, 6, 2, 7]),
  (3, [1, 3, 4, 5]),
  (11, [1, 3, 4, 6]),
  (13, [1, 3, 7, 4]),
  (3, [1, 3, 6, 5]),
  (3, [3, 1, 7, 5]),
  (13, [1, 3, 7, 6]),
  (3, [1, 4, 6, 5]),
  (1, [1, 4, 5, 7]),
  (3, [1, 4, 6, 7]),
  (1, [1, 6, 5, 7]),
  (3, [2, 3, 4, 5]),
  (3, [2, 3, 4, 6]),
  (13, [2, 3, 7, 4]),
  (1, [2, 3, 5, 6]),
  (3, [3, 2, 7, 5]),
  (3, [3, 2, 7, 6]),
  (1, [2, 4, 5, 6]),
  (1, [2, 4, 5, 7]),
  (1, [2, 4, 6, 7]),
  (0, [2, 5, 6, 7]),
  (0, [3, 4, 5, 6]),
  (1, [3, 7, 4, 5]),
  (1, [3, 7, 4, 6]),
  (1, [3, 7, 5, 6]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK306_4 : checkFootprintTags host306 4 tags306_4 = true := by decide +kernel
theorem tagLabelsOK306_4 : checkTagLabels models4 tags306_4 = true := by decide +kernel

def tags306_5 : List (RootTag 8) := [
  (222, [1, 2, 0, 3, 4]),
  (94, [0, 3, 1, 2, 5]),
  (94, [1, 2, 0, 3, 6]),
  (94, [3, 0, 1, 2, 7]),
  (94, [0, 4, 1, 2, 5]),
  (94, [1, 2, 0, 4, 6]),
  (30, [0, 4, 1, 2, 7]),
  (77, [0, 1, 6, 2, 5]),
  (11, [0, 1, 2, 5, 7]),
  (13, [0, 1, 6, 2, 7]),
  (77, [1, 0, 5, 3, 4]),
  (75, [1, 0, 3, 4, 6]),
  (77, [1, 3, 7, 0, 4]),
  (77, [1, 0, 5, 3, 6]),
  (86, [0, 3, 1, 7, 5]),
  (77, [1, 3, 7, 0, 6]),
  (77, [1, 0, 5, 4, 6]),
  (13, [0, 1, 4, 5, 7]),
  (11, [1, 0, 4, 6, 7]),
  (13, [0, 1, 6, 5, 7]),
  (77, [2, 0, 5, 3, 4]),
  (11, [2, 0, 3, 4, 6]),
  (77, [2, 3, 7, 0, 4]),
  (13, [0, 2, 3, 5, 6]),
  (86, [0, 3, 2, 7, 5]),
  (13, [2, 3, 7, 0, 6]),
  (13, [0, 2, 4, 5, 6]),
  (13, [0, 2, 4, 5, 7]),
  (3, [2, 0, 4, 6, 7]),
  (3, [0, 2, 5, 6, 7]),
  (1, [0, 5, 3, 4, 6]),
  (12, [0, 3, 7, 5, 4]),
  (1, [3, 7, 0, 4, 6]),
  (12, [0, 3, 7, 5, 6]),
  (1, [0, 5, 4, 6, 7]),
  (30, [1, 2, 3, 4, 5]),
  (94, [1, 2, 3, 4, 6]),
  (94, [3, 4, 1, 2, 7]),
  (13, [1, 3, 2, 6, 5]),
  (11, [3, 1, 2, 7, 5]),
  (77, [3, 1, 6, 2, 7]),
  (13, [1, 4, 2, 6, 5]),
  (3, [4, 1, 2, 5, 7]),
  (13, [1, 4, 2, 6, 7]),
  (1, [1, 6, 2, 5, 7]),
  (11, [1, 3, 4, 6, 5]),
  (13, [1, 3, 7, 4, 5]),
  (77, [1, 3, 7, 4, 6]),
  (13, [1, 3, 7, 6, 5]),
  (3, [1, 4, 6, 5, 7]),
  (3, [2, 3, 4, 5, 6]),
  (13, [2, 3, 7, 4, 5]),
  (13, [2, 3, 7, 4, 6]),
  (3, [3, 2, 7, 5, 6]),
  (1, [2, 4, 5, 6, 7]),
  (1, [3, 7, 4, 5, 6])
]
theorem tagsOK306_5 : checkFootprintTags host306 5 tags306_5 = true := by decide +kernel
theorem tagLabelsOK306_5 : checkTagLabels models5 tags306_5 = true := by decide +kernel

def tags306_6 : List (RootTag 8) := [
  (3302, [1, 2, 0, 5, 3, 4]),
  (1246, [1, 2, 0, 3, 4, 6]),
  (3302, [1, 2, 3, 7, 0, 4]),
  (1197, [0, 1, 3, 2, 6, 5]),
  (1182, [0, 3, 1, 2, 7, 5]),
  (1197, [1, 3, 2, 0, 7, 6]),
  (1197, [0, 1, 4, 2, 6, 5]),
  (94, [0, 4, 1, 2, 5, 7]),
  (94, [1, 2, 0, 4, 6, 7]),
  (77, [0, 1, 6, 2, 5, 7]),
  (1101, [1, 0, 5, 3, 4, 6]),
  (1187, [1, 0, 3, 7, 5, 4]),
  (1101, [1, 3, 7, 0, 4, 6]),
  (1187, [1, 0, 3, 7, 5, 6]),
  (77, [1, 0, 5, 4, 6, 7]),
  (77, [2, 0, 5, 3, 4, 6]),
  (1187, [2, 0, 3, 7, 5, 4]),
  (77, [2, 3, 7, 0, 4, 6]),
  (86, [0, 3, 2, 7, 5, 6]),
  (13, [0, 2, 4, 5, 6, 7]),
  (12, [0, 3, 7, 5, 4, 6]),
  (94, [1, 2, 3, 4, 6, 5]),
  (94, [3, 4, 1, 2, 7, 5]),
  (1197, [1, 3, 2, 4, 7, 6]),
  (77, [3, 1, 6, 2, 7, 5]),
  (13, [1, 4, 2, 6, 5, 7]),
  (77, [1, 3, 7, 4, 6, 5]),
  (13, [2, 3, 7, 4, 5, 6])
]
theorem tagsOK306_6 : checkFootprintTags host306 6 tags306_6 = true := by decide +kernel
theorem tagLabelsOK306_6 : checkTagLabels models6 tags306_6 = true := by decide +kernel

theorem valueTagged306_0 : bTagged0 host306 tags306_4 tags306_5 tags306_6 = 4686730304486400000000000 := by decide +kernel
theorem valueTagged306_1 : bTagged1 host306 tags306_4 tags306_5 tags306_6 = 0 := by decide +kernel
theorem valueTagged306_2 : bTagged2 host306 tags306_4 tags306_5 tags306_6 = 722996071200000000000000 := by decide +kernel
theorem valueTagged306_3 : bTagged3 host306 tags306_4 tags306_5 tags306_6 = 1623908757523460019590880 := by decide +kernel
theorem valueTagged306_4 : bTagged4 host306 tags306_4 tags306_5 tags306_6 = 0 := by decide +kernel
theorem valueTagged306_5 : bTagged5 host306 tags306_4 tags306_5 tags306_6 = 0 := by decide +kernel
theorem valueTagged306_6 : bTagged6 host306 tags306_4 tags306_5 tags306_6 = 7993773016055319006489600 := by decide +kernel
theorem valueTagged306_7 : bTagged7 host306 tags306_4 tags306_5 tags306_6 = -8542586837860995518064000 := by decide +kernel
theorem valueTagged306_8 : bTagged8 host306 tags306_4 tags306_5 tags306_6 = 0 := by decide +kernel
theorem valueTagged306_9 : bTagged9 host306 tags306_4 tags306_5 tags306_6 = 537251413341278640153600 := by decide +kernel
theorem valueTagged306_10 : bTagged10 host306 tags306_4 tags306_5 tags306_6 = 1623058379712000000000000 := by decide +kernel
theorem valueTagged306_11 : bTagged11 host306 tags306_4 tags306_5 tags306_6 = 1946823599953456721683200 := by decide +kernel
theorem valueTagged306_12 : bTagged12 host306 tags306_4 tags306_5 tags306_6 = -3904662151430619607065600 := by decide +kernel
theorem valueTagged306_13 : bTagged13 host306 tags306_4 tags306_5 tags306_6 = 0 := by decide +kernel
theorem valueTagged306_14 : bTagged14 host306 tags306_4 tags306_5 tags306_6 = 0 := by decide +kernel
theorem valueTagged306_15 : bTagged15 host306 tags306_4 tags306_5 tags306_6 = -5204819366310255112368000 := by decide +kernel
theorem valueTagged306_16 : bTagged16 host306 tags306_4 tags306_5 tags306_6 = 0 := by decide +kernel
theorem valueTagged306_17 : bTagged17 host306 tags306_4 tags306_5 tags306_6 = 253252217792157101215680 := by decide +kernel
theorem valueTagged306_18 : bTagged18 host306 tags306_4 tags306_5 tags306_6 = 326113268155521765446400 := by decide +kernel
theorem valueTagged306_19 : bTagged19 host306 tags306_4 tags306_5 tags306_6 = -2120183864662198298819520 := by decide +kernel
end Erdos23Certificate103R1H8Core
