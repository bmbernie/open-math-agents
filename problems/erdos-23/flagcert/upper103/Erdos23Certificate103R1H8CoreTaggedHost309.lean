import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags309_4 : List (RootTag 8) := [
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
  (3, [1, 0, 4, 7]),
  (3, [0, 1, 5, 6]),
  (3, [0, 1, 5, 7]),
  (1, [0, 1, 6, 7]),
  (11, [2, 0, 3, 4]),
  (13, [0, 2, 3, 5]),
  (13, [2, 3, 6, 0]),
  (3, [2, 0, 3, 7]),
  (13, [0, 2, 4, 5]),
  (3, [2, 0, 4, 6]),
  (3, [2, 0, 4, 7]),
  (3, [0, 2, 5, 6]),
  (3, [0, 2, 5, 7]),
  (1, [0, 2, 6, 7]),
  (1, [0, 5, 3, 4]),
  (1, [3, 6, 0, 4]),
  (0, [0, 3, 4, 7]),
  (12, [0, 3, 6, 5]),
  (1, [0, 5, 3, 7]),
  (1, [3, 6, 0, 7]),
  (1, [0, 5, 4, 6]),
  (1, [0, 5, 4, 7]),
  (0, [0, 4, 6, 7]),
  (1, [0, 5, 6, 7]),
  (30, [1, 2, 3, 4]),
  (3, [3, 1, 2, 5]),
  (11, [3, 1, 2, 6]),
  (3, [3, 1, 2, 7]),
  (3, [4, 1, 2, 5]),
  (3, [4, 1, 2, 6]),
  (3, [4, 1, 2, 7]),
  (0, [1, 2, 5, 6]),
  (0, [1, 2, 5, 7]),
  (0, [1, 2, 6, 7]),
  (3, [1, 3, 4, 5]),
  (13, [1, 3, 6, 4]),
  (3, [1, 3, 4, 7]),
  (3, [3, 1, 6, 5]),
  (1, [1, 3, 5, 7]),
  (3, [3, 1, 6, 7]),
  (1, [1, 4, 5, 6]),
  (1, [1, 4, 5, 7]),
  (1, [1, 4, 6, 7]),
  (0, [1, 5, 6, 7]),
  (3, [2, 3, 4, 5]),
  (13, [2, 3, 6, 4]),
  (3, [2, 3, 4, 7]),
  (3, [3, 2, 6, 5]),
  (1, [2, 3, 5, 7]),
  (3, [3, 2, 6, 7]),
  (1, [2, 4, 5, 6]),
  (1, [2, 4, 5, 7]),
  (1, [2, 4, 6, 7]),
  (0, [2, 5, 6, 7]),
  (1, [3, 6, 4, 5]),
  (0, [3, 4, 5, 7]),
  (1, [3, 6, 4, 7]),
  (1, [3, 6, 5, 7]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK309_4 : checkFootprintTags host309 4 tags309_4 = true := by decide +kernel
theorem tagLabelsOK309_4 : checkTagLabels models4 tags309_4 = true := by decide +kernel

def tags309_5 : List (RootTag 8) := [
  (222, [1, 2, 0, 3, 4]),
  (94, [0, 3, 1, 2, 5]),
  (94, [3, 0, 1, 2, 6]),
  (30, [0, 3, 1, 2, 7]),
  (94, [0, 4, 1, 2, 5]),
  (30, [0, 4, 1, 2, 6]),
  (30, [0, 4, 1, 2, 7]),
  (11, [0, 1, 2, 5, 6]),
  (11, [0, 1, 2, 5, 7]),
  (3, [0, 1, 2, 6, 7]),
  (77, [1, 0, 5, 3, 4]),
  (77, [1, 3, 6, 0, 4]),
  (11, [1, 0, 3, 4, 7]),
  (86, [0, 3, 1, 6, 5]),
  (13, [0, 1, 3, 5, 7]),
  (13, [1, 3, 6, 0, 7]),
  (13, [0, 1, 4, 5, 6]),
  (13, [0, 1, 4, 5, 7]),
  (3, [1, 0, 4, 6, 7]),
  (3, [0, 1, 5, 6, 7]),
  (77, [2, 0, 5, 3, 4]),
  (77, [2, 3, 6, 0, 4]),
  (11, [2, 0, 3, 4, 7]),
  (86, [0, 3, 2, 6, 5]),
  (13, [0, 2, 3, 5, 7]),
  (13, [2, 3, 6, 0, 7]),
  (13, [0, 2, 4, 5, 6]),
  (13, [0, 2, 4, 5, 7]),
  (3, [2, 0, 4, 6, 7]),
  (3, [0, 2, 5, 6, 7]),
  (12, [0, 3, 6, 5, 4]),
  (1, [0, 5, 3, 4, 7]),
  (1, [3, 6, 0, 4, 7]),
  (12, [0, 3, 6, 5, 7]),
  (1, [0, 5, 4, 6, 7]),
  (30, [1, 2, 3, 4, 5]),
  (94, [3, 4, 1, 2, 6]),
  (30, [1, 2, 3, 4, 7]),
  (11, [3, 1, 2, 6, 5]),
  (3, [3, 1, 2, 5, 7]),
  (11, [3, 1, 2, 6, 7]),
  (3, [4, 1, 2, 5, 6]),
  (3, [4, 1, 2, 5, 7]),
  (3, [4, 1, 2, 6, 7]),
  (0, [1, 2, 5, 6, 7]),
  (13, [1, 3, 6, 4, 5]),
  (3, [1, 3, 4, 5, 7]),
  (13, [1, 3, 6, 4, 7]),
  (3, [3, 1, 6, 5, 7]),
  (1, [1, 4, 5, 6, 7]),
  (13, [2, 3, 6, 4, 5]),
  (3, [2, 3, 4, 5, 7]),
  (13, [2, 3, 6, 4, 7]),
  (3, [3, 2, 6, 5, 7]),
  (1, [2, 4, 5, 6, 7]),
  (1, [3, 6, 4, 5, 7])
]
theorem tagsOK309_5 : checkFootprintTags host309 5 tags309_5 = true := by decide +kernel
theorem tagLabelsOK309_5 : checkTagLabels models5 tags309_5 = true := by decide +kernel

def tags309_6 : List (RootTag 8) := [
  (3302, [1, 2, 0, 5, 3, 4]),
  (3302, [1, 2, 3, 6, 0, 4]),
  (222, [1, 2, 0, 3, 4, 7]),
  (1182, [0, 3, 1, 2, 6, 5]),
  (94, [0, 3, 1, 2, 5, 7]),
  (94, [3, 0, 1, 2, 6, 7]),
  (94, [0, 4, 1, 2, 5, 6]),
  (94, [0, 4, 1, 2, 5, 7]),
  (30, [0, 4, 1, 2, 6, 7]),
  (11, [0, 1, 2, 5, 6, 7]),
  (1187, [1, 0, 3, 6, 5, 4]),
  (77, [1, 0, 5, 3, 4, 7]),
  (77, [1, 3, 6, 0, 4, 7]),
  (86, [0, 3, 1, 6, 5, 7]),
  (13, [0, 1, 4, 5, 6, 7]),
  (1187, [2, 0, 3, 6, 5, 4]),
  (77, [2, 0, 5, 3, 4, 7]),
  (77, [2, 3, 6, 0, 4, 7]),
  (86, [0, 3, 2, 6, 5, 7]),
  (13, [0, 2, 4, 5, 6, 7]),
  (12, [0, 3, 6, 5, 4, 7]),
  (94, [3, 4, 1, 2, 6, 5]),
  (30, [1, 2, 3, 4, 5, 7]),
  (94, [3, 4, 1, 2, 6, 7]),
  (11, [3, 1, 2, 6, 5, 7]),
  (3, [4, 1, 2, 5, 6, 7]),
  (13, [1, 3, 6, 4, 5, 7]),
  (13, [2, 3, 6, 4, 5, 7])
]
theorem tagsOK309_6 : checkFootprintTags host309 6 tags309_6 = true := by decide +kernel
theorem tagLabelsOK309_6 : checkTagLabels models6 tags309_6 = true := by decide +kernel

theorem valueTagged309_0 : bTagged0 host309 tags309_4 tags309_5 tags309_6 = 675515611468800000000000 := by decide +kernel
theorem valueTagged309_1 : bTagged1 host309 tags309_4 tags309_5 tags309_6 = 327835779072000000000000 := by decide +kernel
theorem valueTagged309_2 : bTagged2 host309 tags309_4 tags309_5 tags309_6 = -19514169792000000000000 := by decide +kernel
theorem valueTagged309_3 : bTagged3 host309 tags309_4 tags309_5 tags309_6 = 1848526581043614532462080 := by decide +kernel
theorem valueTagged309_4 : bTagged4 host309 tags309_4 tags309_5 tags309_6 = 0 := by decide +kernel
theorem valueTagged309_5 : bTagged5 host309 tags309_4 tags309_5 tags309_6 = 322632968490051682137600 := by decide +kernel
theorem valueTagged309_6 : bTagged6 host309 tags309_4 tags309_5 tags309_6 = 3886584614216858004134400 := by decide +kernel
theorem valueTagged309_7 : bTagged7 host309 tags309_4 tags309_5 tags309_6 = -12329210394556621880256000 := by decide +kernel
theorem valueTagged309_8 : bTagged8 host309 tags309_4 tags309_5 tags309_6 = 0 := by decide +kernel
theorem valueTagged309_9 : bTagged9 host309 tags309_4 tags309_5 tags309_6 = -394979248715465016000000 := by decide +kernel
theorem valueTagged309_10 : bTagged10 host309 tags309_4 tags309_5 tags309_6 = -1117782373593475667347200 := by decide +kernel
theorem valueTagged309_11 : bTagged11 host309 tags309_4 tags309_5 tags309_6 = 0 := by decide +kernel
theorem valueTagged309_12 : bTagged12 host309 tags309_4 tags309_5 tags309_6 = -2545969016517989634489600 := by decide +kernel
theorem valueTagged309_13 : bTagged13 host309 tags309_4 tags309_5 tags309_6 = 0 := by decide +kernel
theorem valueTagged309_14 : bTagged14 host309 tags309_4 tags309_5 tags309_6 = 0 := by decide +kernel
theorem valueTagged309_15 : bTagged15 host309 tags309_4 tags309_5 tags309_6 = 7905851034162463264320000 := by decide +kernel
theorem valueTagged309_16 : bTagged16 host309 tags309_4 tags309_5 tags309_6 = 0 := by decide +kernel
theorem valueTagged309_17 : bTagged17 host309 tags309_4 tags309_5 tags309_6 = 1699935619724647168176000 := by decide +kernel
theorem valueTagged309_18 : bTagged18 host309 tags309_4 tags309_5 tags309_6 = -1745306179914127034712000 := by decide +kernel
theorem valueTagged309_19 : bTagged19 host309 tags309_4 tags309_5 tags309_6 = 1427729739340254912668160 := by decide +kernel
end Erdos23Certificate103R1H8Core
