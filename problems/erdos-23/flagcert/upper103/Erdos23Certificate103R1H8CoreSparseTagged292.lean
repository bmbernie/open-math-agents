import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags292_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (30, [0, 4, 1, 2]),
  (3, [0, 1, 2, 5]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (11, [1, 0, 3, 4]),
  (3, [1, 0, 3, 5]),
  (3, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (3, [1, 0, 4, 5]),
  (3, [1, 0, 4, 6]),
  (3, [1, 0, 4, 7]),
  (1, [0, 1, 5, 6]),
  (1, [0, 1, 5, 7]),
  (1, [0, 1, 6, 7]),
  (11, [2, 0, 3, 4]),
  (3, [2, 0, 3, 5]),
  (3, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (3, [2, 0, 4, 5]),
  (3, [2, 0, 4, 6]),
  (3, [2, 0, 4, 7]),
  (1, [0, 2, 5, 6]),
  (1, [0, 2, 5, 7]),
  (1, [0, 2, 6, 7]),
  (0, [0, 3, 4, 5]),
  (0, [0, 3, 4, 6]),
  (0, [0, 3, 4, 7]),
  (0, [0, 3, 5, 6]),
  (0, [0, 3, 5, 7]),
  (0, [0, 3, 6, 7]),
  (0, [0, 4, 5, 6]),
  (0, [0, 4, 5, 7]),
  (0, [0, 4, 6, 7]),
  (0, [0, 5, 6, 7]),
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
theorem tagsOK292_4 : checkFootprintTags host292 4 tags292_4 = true := by decide +kernel
theorem tagLabelsOK292_4 : checkTagLabels models4 tags292_4 = true := by decide +kernel

def tags292_5 : List (RootTag 8) := [
  (222, [1, 2, 0, 3, 4]),
  (30, [0, 3, 1, 2, 5]),
  (30, [0, 3, 1, 2, 6]),
  (30, [0, 3, 1, 2, 7]),
  (30, [0, 4, 1, 2, 5]),
  (30, [0, 4, 1, 2, 6]),
  (30, [0, 4, 1, 2, 7]),
  (3, [0, 1, 2, 5, 6]),
  (3, [0, 1, 2, 5, 7]),
  (3, [0, 1, 2, 6, 7]),
  (11, [1, 0, 3, 4, 5]),
  (11, [1, 0, 3, 4, 6]),
  (11, [1, 0, 3, 4, 7]),
  (3, [1, 0, 3, 5, 6]),
  (3, [1, 0, 3, 5, 7]),
  (3, [1, 0, 3, 6, 7]),
  (3, [1, 0, 4, 5, 6]),
  (3, [1, 0, 4, 5, 7]),
  (3, [1, 0, 4, 6, 7]),
  (1, [0, 1, 5, 6, 7]),
  (11, [2, 0, 3, 4, 5]),
  (11, [2, 0, 3, 4, 6]),
  (11, [2, 0, 3, 4, 7]),
  (3, [2, 0, 3, 5, 6]),
  (3, [2, 0, 3, 5, 7]),
  (3, [2, 0, 3, 6, 7]),
  (3, [2, 0, 4, 5, 6]),
  (3, [2, 0, 4, 5, 7]),
  (3, [2, 0, 4, 6, 7]),
  (1, [0, 2, 5, 6, 7]),
  (0, [0, 3, 4, 5, 6]),
  (0, [0, 3, 4, 5, 7]),
  (0, [0, 3, 4, 6, 7]),
  (0, [0, 3, 5, 6, 7]),
  (0, [0, 4, 5, 6, 7]),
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
theorem tagsOK292_5 : checkFootprintTags host292 5 tags292_5 = true := by decide +kernel
theorem tagLabelsOK292_5 : checkTagLabels models5 tags292_5 = true := by decide +kernel

def tags292_6 : List (RootTag 8) := [
  (222, [1, 2, 0, 3, 4, 5]),
  (222, [1, 2, 0, 3, 4, 6]),
  (222, [1, 2, 0, 3, 4, 7]),
  (30, [0, 3, 1, 2, 5, 6]),
  (30, [0, 3, 1, 2, 5, 7]),
  (30, [0, 3, 1, 2, 6, 7]),
  (30, [0, 4, 1, 2, 5, 6]),
  (30, [0, 4, 1, 2, 5, 7]),
  (30, [0, 4, 1, 2, 6, 7]),
  (3, [0, 1, 2, 5, 6, 7]),
  (11, [1, 0, 3, 4, 5, 6]),
  (11, [1, 0, 3, 4, 5, 7]),
  (11, [1, 0, 3, 4, 6, 7]),
  (3, [1, 0, 3, 5, 6, 7]),
  (3, [1, 0, 4, 5, 6, 7]),
  (11, [2, 0, 3, 4, 5, 6]),
  (11, [2, 0, 3, 4, 5, 7]),
  (11, [2, 0, 3, 4, 6, 7]),
  (3, [2, 0, 3, 5, 6, 7]),
  (3, [2, 0, 4, 5, 6, 7]),
  (0, [0, 3, 4, 5, 6, 7]),
  (30, [1, 2, 3, 4, 5, 6]),
  (30, [1, 2, 3, 4, 5, 7]),
  (30, [1, 2, 3, 4, 6, 7]),
  (3, [3, 1, 2, 5, 6, 7]),
  (3, [4, 1, 2, 5, 6, 7]),
  (3, [1, 3, 4, 5, 6, 7]),
  (3, [2, 3, 4, 5, 6, 7])
]
theorem tagsOK292_6 : checkFootprintTags host292 6 tags292_6 = true := by decide +kernel
theorem tagLabelsOK292_6 : checkTagLabels models6 tags292_6 = true := by decide +kernel

theorem valueTagged292_0 : bTagged0 host292 tags292_4 tags292_5 tags292_6 = -9307214944128000000000000 := by decide +kernel
theorem valueTagged292_2 : bTagged2 host292 tags292_4 tags292_5 tags292_6 = 0 := by decide +kernel
theorem valueTagged292_3 : bTagged3 host292 tags292_4 tags292_5 tags292_6 = 2152799203727660680080000 := by decide +kernel
theorem valueTagged292_5 : bTagged5 host292 tags292_4 tags292_5 tags292_6 = -4621666465700435176416000 := by decide +kernel
theorem valueTagged292_6 : bTagged6 host292 tags292_4 tags292_5 tags292_6 = 0 := by decide +kernel
theorem valueTagged292_7 : bTagged7 host292 tags292_4 tags292_5 tags292_6 = 0 := by decide +kernel
theorem valueTagged292_8 : bTagged8 host292 tags292_4 tags292_5 tags292_6 = 0 := by decide +kernel
theorem valueTagged292_9 : bTagged9 host292 tags292_4 tags292_5 tags292_6 = 0 := by decide +kernel
theorem valueTagged292_10 : bTagged10 host292 tags292_4 tags292_5 tags292_6 = 5505094416795674625849600 := by decide +kernel
theorem valueTagged292_11 : bTagged11 host292 tags292_4 tags292_5 tags292_6 = 0 := by decide +kernel
theorem valueTagged292_12 : bTagged12 host292 tags292_4 tags292_5 tags292_6 = 0 := by decide +kernel
theorem valueTagged292_13 : bTagged13 host292 tags292_4 tags292_5 tags292_6 = 0 := by decide +kernel
theorem valueTagged292_14 : bTagged14 host292 tags292_4 tags292_5 tags292_6 = 0 := by decide +kernel
theorem valueTagged292_15 : bTagged15 host292 tags292_4 tags292_5 tags292_6 = -21208647197005877142057600 := by decide +kernel
theorem valueTagged292_16 : bTagged16 host292 tags292_4 tags292_5 tags292_6 = 0 := by decide +kernel
theorem valueTagged292_17 : bTagged17 host292 tags292_4 tags292_5 tags292_6 = -1131067875332844253347840 := by decide +kernel
theorem valueTagged292_18 : bTagged18 host292 tags292_4 tags292_5 tags292_6 = 21800482528906051483449600 := by decide +kernel
theorem valueTagged292_19 : bTagged19 host292 tags292_4 tags292_5 tags292_6 = 7493866711466008407592320 := by decide +kernel
end Erdos23Certificate103R1H8Core
