import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags50_4 : List (RootTag 8) := [
  (11, [0, 1, 2, 3]),
  (11, [0, 1, 2, 4]),
  (13, [0, 1, 5, 2]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (11, [0, 1, 3, 4]),
  (13, [0, 1, 5, 3]),
  (3, [0, 1, 3, 6]),
  (3, [0, 1, 3, 7]),
  (13, [0, 1, 5, 4]),
  (3, [0, 1, 4, 6]),
  (3, [0, 1, 4, 7]),
  (13, [1, 5, 6, 0]),
  (13, [1, 5, 7, 0]),
  (1, [0, 1, 6, 7]),
  (11, [0, 2, 3, 4]),
  (3, [0, 2, 3, 5]),
  (3, [0, 2, 3, 6]),
  (3, [0, 2, 3, 7]),
  (3, [0, 2, 4, 5]),
  (3, [0, 2, 4, 6]),
  (3, [0, 2, 4, 7]),
  (12, [0, 5, 6, 2]),
  (12, [0, 5, 7, 2]),
  (1, [0, 2, 6, 7]),
  (3, [0, 3, 4, 5]),
  (3, [0, 3, 4, 6]),
  (3, [0, 3, 4, 7]),
  (12, [0, 5, 6, 3]),
  (12, [0, 5, 7, 3]),
  (1, [0, 3, 6, 7]),
  (12, [0, 5, 6, 4]),
  (12, [0, 5, 7, 4]),
  (1, [0, 4, 6, 7]),
  (3, [5, 6, 7, 0]),
  (0, [1, 2, 3, 4]),
  (1, [1, 5, 2, 3]),
  (0, [1, 2, 3, 6]),
  (0, [1, 2, 3, 7]),
  (1, [1, 5, 2, 4]),
  (0, [1, 2, 4, 6]),
  (0, [1, 2, 4, 7]),
  (3, [5, 1, 6, 2]),
  (3, [5, 1, 7, 2]),
  (0, [1, 2, 6, 7]),
  (1, [1, 5, 3, 4]),
  (0, [1, 3, 4, 6]),
  (0, [1, 3, 4, 7]),
  (3, [5, 1, 6, 3]),
  (3, [5, 1, 7, 3]),
  (0, [1, 3, 6, 7]),
  (3, [5, 1, 6, 4]),
  (3, [5, 1, 7, 4]),
  (0, [1, 4, 6, 7]),
  (11, [5, 1, 6, 7]),
  (0, [2, 3, 4, 5]),
  (0, [2, 3, 4, 6]),
  (0, [2, 3, 4, 7]),
  (1, [5, 6, 2, 3]),
  (1, [5, 7, 2, 3]),
  (0, [2, 3, 6, 7]),
  (1, [5, 6, 2, 4]),
  (1, [5, 7, 2, 4]),
  (0, [2, 4, 6, 7]),
  (3, [5, 6, 7, 2]),
  (1, [5, 6, 3, 4]),
  (1, [5, 7, 3, 4]),
  (0, [3, 4, 6, 7]),
  (3, [5, 6, 7, 3]),
  (3, [5, 6, 7, 4])
]
theorem tagsOK50_4 : checkFootprintTags host50 4 tags50_4 = true := by decide +kernel
theorem tagLabelsOK50_4 : checkTagLabels models4 tags50_4 = true := by decide +kernel

def tags50_5 : List (RootTag 8) := [
  (75, [0, 1, 2, 3, 4]),
  (77, [0, 1, 5, 2, 3]),
  (11, [0, 1, 2, 3, 6]),
  (11, [0, 1, 2, 3, 7]),
  (77, [0, 1, 5, 2, 4]),
  (11, [0, 1, 2, 4, 6]),
  (11, [0, 1, 2, 4, 7]),
  (86, [0, 5, 1, 6, 2]),
  (86, [0, 5, 1, 7, 2]),
  (3, [0, 1, 2, 6, 7]),
  (77, [0, 1, 5, 3, 4]),
  (11, [0, 1, 3, 4, 6]),
  (11, [0, 1, 3, 4, 7]),
  (86, [0, 5, 1, 6, 3]),
  (86, [0, 5, 1, 7, 3]),
  (3, [0, 1, 3, 6, 7]),
  (86, [0, 5, 1, 6, 4]),
  (86, [0, 5, 1, 7, 4]),
  (3, [0, 1, 4, 6, 7]),
  (77, [5, 1, 0, 6, 7]),
  (11, [0, 2, 3, 4, 5]),
  (11, [0, 2, 3, 4, 6]),
  (11, [0, 2, 3, 4, 7]),
  (76, [0, 5, 6, 2, 3]),
  (76, [0, 5, 7, 2, 3]),
  (3, [0, 2, 3, 6, 7]),
  (76, [0, 5, 6, 2, 4]),
  (76, [0, 5, 7, 2, 4]),
  (3, [0, 2, 4, 6, 7]),
  (76, [5, 0, 2, 6, 7]),
  (76, [0, 5, 6, 3, 4]),
  (76, [0, 5, 7, 3, 4]),
  (3, [0, 3, 4, 6, 7]),
  (76, [5, 0, 3, 6, 7]),
  (76, [5, 0, 4, 6, 7]),
  (1, [1, 5, 2, 3, 4]),
  (0, [1, 2, 3, 4, 6]),
  (0, [1, 2, 3, 4, 7]),
  (3, [5, 1, 6, 2, 3]),
  (3, [5, 1, 7, 2, 3]),
  (0, [1, 2, 3, 6, 7]),
  (3, [5, 1, 6, 2, 4]),
  (3, [5, 1, 7, 2, 4]),
  (0, [1, 2, 4, 6, 7]),
  (11, [5, 1, 6, 7, 2]),
  (3, [5, 1, 6, 3, 4]),
  (3, [5, 1, 7, 3, 4]),
  (0, [1, 3, 4, 6, 7]),
  (11, [5, 1, 6, 7, 3]),
  (11, [5, 1, 6, 7, 4]),
  (1, [5, 6, 2, 3, 4]),
  (1, [5, 7, 2, 3, 4]),
  (0, [2, 3, 4, 6, 7]),
  (3, [5, 6, 7, 2, 3]),
  (3, [5, 6, 7, 2, 4]),
  (3, [5, 6, 7, 3, 4])
]
theorem tagsOK50_5 : checkFootprintTags host50 5 tags50_5 = true := by decide +kernel
theorem tagLabelsOK50_5 : checkTagLabels models5 tags50_5 = true := by decide +kernel

def tags50_6 : List (RootTag 8) := [
  (1101, [0, 1, 5, 2, 3, 4]),
  (75, [0, 1, 2, 3, 4, 6]),
  (75, [0, 1, 2, 3, 4, 7]),
  (1110, [0, 5, 1, 6, 2, 3]),
  (1110, [0, 5, 1, 7, 2, 3]),
  (11, [0, 1, 2, 3, 6, 7]),
  (1110, [0, 5, 1, 6, 2, 4]),
  (1110, [0, 5, 1, 7, 2, 4]),
  (11, [0, 1, 2, 4, 6, 7]),
  (1110, [5, 0, 1, 2, 6, 7]),
  (1110, [0, 5, 1, 6, 3, 4]),
  (1110, [0, 5, 1, 7, 3, 4]),
  (11, [0, 1, 3, 4, 6, 7]),
  (1110, [5, 0, 1, 3, 6, 7]),
  (1110, [5, 0, 1, 4, 6, 7]),
  (1100, [0, 5, 6, 2, 3, 4]),
  (1100, [0, 5, 7, 2, 3, 4]),
  (11, [0, 2, 3, 4, 6, 7]),
  (1108, [0, 5, 6, 7, 2, 3]),
  (1108, [0, 5, 6, 7, 2, 4]),
  (1108, [0, 5, 6, 7, 3, 4]),
  (3, [5, 1, 6, 2, 3, 4]),
  (3, [5, 1, 7, 2, 3, 4]),
  (0, [1, 2, 3, 4, 6, 7]),
  (11, [5, 1, 6, 7, 2, 3]),
  (11, [5, 1, 6, 7, 2, 4]),
  (11, [5, 1, 6, 7, 3, 4]),
  (3, [5, 6, 7, 2, 3, 4])
]
theorem tagsOK50_6 : checkFootprintTags host50 6 tags50_6 = true := by decide +kernel
theorem tagLabelsOK50_6 : checkTagLabels models6 tags50_6 = true := by decide +kernel

theorem valueTagged50_0 : bTagged0 host50 tags50_4 tags50_5 tags50_6 = -8556502688409600000000000 := by decide +kernel
theorem valueTagged50_2 : bTagged2 host50 tags50_4 tags50_5 tags50_6 = 2910015351072000000000000 := by decide +kernel
theorem valueTagged50_3 : bTagged3 host50 tags50_4 tags50_5 tags50_6 = 0 := by decide +kernel
theorem valueTagged50_5 : bTagged5 host50 tags50_4 tags50_5 tags50_6 = -10548379997738768892528000 := by decide +kernel
theorem valueTagged50_6 : bTagged6 host50 tags50_4 tags50_5 tags50_6 = 0 := by decide +kernel
theorem valueTagged50_7 : bTagged7 host50 tags50_4 tags50_5 tags50_6 = 574337208207625003008000 := by decide +kernel
theorem valueTagged50_8 : bTagged8 host50 tags50_4 tags50_5 tags50_6 = 3819873745982981213136000 := by decide +kernel
theorem valueTagged50_9 : bTagged9 host50 tags50_4 tags50_5 tags50_6 = 0 := by decide +kernel
theorem valueTagged50_10 : bTagged10 host50 tags50_4 tags50_5 tags50_6 = 0 := by decide +kernel
theorem valueTagged50_11 : bTagged11 host50 tags50_4 tags50_5 tags50_6 = 0 := by decide +kernel
theorem valueTagged50_12 : bTagged12 host50 tags50_4 tags50_5 tags50_6 = 0 := by decide +kernel
theorem valueTagged50_13 : bTagged13 host50 tags50_4 tags50_5 tags50_6 = 0 := by decide +kernel
theorem valueTagged50_14 : bTagged14 host50 tags50_4 tags50_5 tags50_6 = 0 := by decide +kernel
theorem valueTagged50_15 : bTagged15 host50 tags50_4 tags50_5 tags50_6 = -714973445384368558291200 := by decide +kernel
theorem valueTagged50_16 : bTagged16 host50 tags50_4 tags50_5 tags50_6 = 5632796362822675306905600 := by decide +kernel
theorem valueTagged50_17 : bTagged17 host50 tags50_4 tags50_5 tags50_6 = -47865038622688549516800 := by decide +kernel
theorem valueTagged50_18 : bTagged18 host50 tags50_4 tags50_5 tags50_6 = 3416138482668009836256000 := by decide +kernel
theorem valueTagged50_19 : bTagged19 host50 tags50_4 tags50_5 tags50_6 = 5260085506811176453501440 := by decide +kernel
end Erdos23Certificate103R1H8Core
