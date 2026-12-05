import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags216_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (11, [0, 1, 2, 5]),
  (11, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (13, [0, 1, 3, 4]),
  (13, [0, 1, 3, 5]),
  (13, [0, 1, 3, 6]),
  (3, [1, 0, 3, 7]),
  (11, [0, 1, 4, 5]),
  (11, [0, 1, 4, 6]),
  (13, [0, 4, 7, 1]),
  (11, [0, 1, 5, 6]),
  (3, [0, 1, 5, 7]),
  (3, [0, 1, 6, 7]),
  (13, [0, 2, 3, 4]),
  (13, [0, 2, 3, 5]),
  (13, [0, 2, 3, 6]),
  (3, [2, 0, 3, 7]),
  (11, [0, 2, 4, 5]),
  (11, [0, 2, 4, 6]),
  (13, [0, 4, 7, 2]),
  (11, [0, 2, 5, 6]),
  (3, [0, 2, 5, 7]),
  (3, [0, 2, 6, 7]),
  (3, [0, 4, 5, 3]),
  (3, [0, 4, 6, 3]),
  (3, [4, 0, 7, 3]),
  (3, [0, 5, 6, 3]),
  (1, [0, 5, 3, 7]),
  (1, [0, 6, 3, 7]),
  (11, [0, 4, 5, 6]),
  (13, [0, 4, 7, 5]),
  (13, [0, 4, 7, 6]),
  (3, [0, 5, 6, 7]),
  (3, [3, 1, 2, 4]),
  (3, [3, 1, 2, 5]),
  (3, [3, 1, 2, 6]),
  (3, [3, 1, 2, 7]),
  (0, [1, 2, 4, 5]),
  (0, [1, 2, 4, 6]),
  (1, [4, 7, 1, 2]),
  (0, [1, 2, 5, 6]),
  (0, [1, 2, 5, 7]),
  (0, [1, 2, 6, 7]),
  (1, [1, 3, 4, 5]),
  (1, [1, 3, 4, 6]),
  (12, [1, 4, 7, 3]),
  (1, [1, 3, 5, 6]),
  (1, [1, 3, 5, 7]),
  (1, [1, 3, 6, 7]),
  (0, [1, 4, 5, 6]),
  (1, [4, 7, 1, 5]),
  (1, [4, 7, 1, 6]),
  (0, [1, 5, 6, 7]),
  (1, [2, 3, 4, 5]),
  (1, [2, 3, 4, 6]),
  (12, [2, 4, 7, 3]),
  (1, [2, 3, 5, 6]),
  (1, [2, 3, 5, 7]),
  (1, [2, 3, 6, 7]),
  (0, [2, 4, 5, 6]),
  (1, [4, 7, 2, 5]),
  (1, [4, 7, 2, 6]),
  (0, [2, 5, 6, 7]),
  (0, [3, 4, 5, 6]),
  (1, [4, 7, 3, 5]),
  (1, [4, 7, 3, 6]),
  (0, [3, 5, 6, 7]),
  (1, [4, 7, 5, 6])
]
theorem tagsOK216_4 : checkFootprintTags host216 4 tags216_4 = true := by decide +kernel
theorem tagLabelsOK216_4 : checkTagLabels models4 tags216_4 = true := by decide +kernel

def tags216_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [0, 3, 1, 2, 5]),
  (94, [0, 3, 1, 2, 6]),
  (30, [0, 3, 1, 2, 7]),
  (75, [0, 1, 2, 4, 5]),
  (75, [0, 1, 2, 4, 6]),
  (77, [0, 4, 7, 1, 2]),
  (75, [0, 1, 2, 5, 6]),
  (11, [0, 1, 2, 5, 7]),
  (11, [0, 1, 2, 6, 7]),
  (77, [0, 1, 3, 4, 5]),
  (77, [0, 1, 3, 4, 6]),
  (86, [1, 4, 0, 7, 3]),
  (77, [0, 1, 3, 5, 6]),
  (13, [0, 1, 3, 5, 7]),
  (13, [0, 1, 3, 6, 7]),
  (75, [0, 1, 4, 5, 6]),
  (77, [0, 4, 7, 1, 5]),
  (77, [0, 4, 7, 1, 6]),
  (11, [0, 1, 5, 6, 7]),
  (77, [0, 2, 3, 4, 5]),
  (77, [0, 2, 3, 4, 6]),
  (86, [2, 4, 0, 7, 3]),
  (77, [0, 2, 3, 5, 6]),
  (13, [0, 2, 3, 5, 7]),
  (13, [0, 2, 3, 6, 7]),
  (75, [0, 2, 4, 5, 6]),
  (77, [0, 4, 7, 2, 5]),
  (77, [0, 4, 7, 2, 6]),
  (11, [0, 2, 5, 6, 7]),
  (11, [0, 4, 5, 6, 3]),
  (13, [0, 4, 7, 5, 3]),
  (13, [0, 4, 7, 6, 3]),
  (3, [0, 5, 6, 3, 7]),
  (77, [0, 4, 7, 5, 6]),
  (3, [3, 1, 2, 4, 5]),
  (3, [3, 1, 2, 4, 6]),
  (76, [3, 4, 7, 1, 2]),
  (3, [3, 1, 2, 5, 6]),
  (3, [3, 1, 2, 5, 7]),
  (3, [3, 1, 2, 6, 7]),
  (0, [1, 2, 4, 5, 6]),
  (1, [4, 7, 1, 2, 5]),
  (1, [4, 7, 1, 2, 6]),
  (0, [1, 2, 5, 6, 7]),
  (1, [1, 3, 4, 5, 6]),
  (12, [1, 4, 7, 3, 5]),
  (12, [1, 4, 7, 3, 6]),
  (1, [1, 3, 5, 6, 7]),
  (1, [4, 7, 1, 5, 6]),
  (1, [2, 3, 4, 5, 6]),
  (12, [2, 4, 7, 3, 5]),
  (12, [2, 4, 7, 3, 6]),
  (1, [2, 3, 5, 6, 7]),
  (1, [4, 7, 2, 5, 6]),
  (1, [4, 7, 3, 5, 6])
]
theorem tagsOK216_5 : checkFootprintTags host216 5 tags216_5 = true := by decide +kernel
theorem tagLabelsOK216_5 : checkTagLabels models5 tags216_5 = true := by decide +kernel

def tags216_6 : List (RootTag 8) := [
  (1118, [0, 3, 1, 2, 4, 5]),
  (1118, [0, 3, 1, 2, 4, 6]),
  (3298, [0, 3, 4, 7, 1, 2]),
  (1118, [0, 3, 1, 2, 5, 6]),
  (94, [0, 3, 1, 2, 5, 7]),
  (94, [0, 3, 1, 2, 6, 7]),
  (1099, [0, 1, 2, 4, 5, 6]),
  (1101, [0, 4, 7, 1, 2, 5]),
  (1101, [0, 4, 7, 1, 2, 6]),
  (75, [0, 1, 2, 5, 6, 7]),
  (1101, [0, 1, 3, 4, 5, 6]),
  (1187, [0, 1, 4, 7, 3, 5]),
  (1187, [0, 1, 4, 7, 3, 6]),
  (77, [0, 1, 3, 5, 6, 7]),
  (1101, [0, 4, 7, 1, 5, 6]),
  (1101, [0, 2, 3, 4, 5, 6]),
  (1187, [0, 2, 4, 7, 3, 5]),
  (1187, [0, 2, 4, 7, 3, 6]),
  (77, [0, 2, 3, 5, 6, 7]),
  (1101, [0, 4, 7, 2, 5, 6]),
  (77, [0, 4, 7, 5, 6, 3]),
  (3, [3, 1, 2, 4, 5, 6]),
  (76, [3, 4, 7, 1, 2, 5]),
  (76, [3, 4, 7, 1, 2, 6]),
  (3, [3, 1, 2, 5, 6, 7]),
  (1, [4, 7, 1, 2, 5, 6]),
  (12, [1, 4, 7, 3, 5, 6]),
  (12, [2, 4, 7, 3, 5, 6])
]
theorem tagsOK216_6 : checkFootprintTags host216 6 tags216_6 = true := by decide +kernel
theorem tagLabelsOK216_6 : checkTagLabels models6 tags216_6 = true := by decide +kernel

theorem valueTagged216_0 : bTagged0 host216 tags216_4 tags216_5 tags216_6 = 3461331850214400000000000 := by decide +kernel
theorem valueTagged216_1 : bTagged1 host216 tags216_4 tags216_5 tags216_6 = 281630736384000000000000 := by decide +kernel
theorem valueTagged216_2 : bTagged2 host216 tags216_4 tags216_5 tags216_6 = 1951143924576000000000000 := by decide +kernel
theorem valueTagged216_3 : bTagged3 host216 tags216_4 tags216_5 tags216_6 = 0 := by decide +kernel
theorem valueTagged216_4 : bTagged4 host216 tags216_4 tags216_5 tags216_6 = 0 := by decide +kernel
theorem valueTagged216_5 : bTagged5 host216 tags216_4 tags216_5 tags216_6 = -324479970420252659568000 := by decide +kernel
theorem valueTagged216_6 : bTagged6 host216 tags216_4 tags216_5 tags216_6 = -4968418895731029020198400 := by decide +kernel
theorem valueTagged216_7 : bTagged7 host216 tags216_4 tags216_5 tags216_6 = -5856577457005386112838400 := by decide +kernel
theorem valueTagged216_8 : bTagged8 host216 tags216_4 tags216_5 tags216_6 = 882801637309229034988800 := by decide +kernel
theorem valueTagged216_9 : bTagged9 host216 tags216_4 tags216_5 tags216_6 = 12210821131069814364172800 := by decide +kernel
theorem valueTagged216_10 : bTagged10 host216 tags216_4 tags216_5 tags216_6 = 0 := by decide +kernel
theorem valueTagged216_11 : bTagged11 host216 tags216_4 tags216_5 tags216_6 = 0 := by decide +kernel
theorem valueTagged216_12 : bTagged12 host216 tags216_4 tags216_5 tags216_6 = -615011770501500447993600 := by decide +kernel
theorem valueTagged216_13 : bTagged13 host216 tags216_4 tags216_5 tags216_6 = 0 := by decide +kernel
theorem valueTagged216_14 : bTagged14 host216 tags216_4 tags216_5 tags216_6 = -787397196512030013600000 := by decide +kernel
theorem valueTagged216_15 : bTagged15 host216 tags216_4 tags216_5 tags216_6 = -3836584621882050837206400 := by decide +kernel
theorem valueTagged216_16 : bTagged16 host216 tags216_4 tags216_5 tags216_6 = -774261631526400000000000 := by decide +kernel
theorem valueTagged216_17 : bTagged17 host216 tags216_4 tags216_5 tags216_6 = -212087932083429667587840 := by decide +kernel
theorem valueTagged216_18 : bTagged18 host216 tags216_4 tags216_5 tags216_6 = -986508927315351323527680 := by decide +kernel
theorem valueTagged216_19 : bTagged19 host216 tags216_4 tags216_5 tags216_6 = -484609317361094044781760 := by decide +kernel
end Erdos23Certificate103R1H8Core
