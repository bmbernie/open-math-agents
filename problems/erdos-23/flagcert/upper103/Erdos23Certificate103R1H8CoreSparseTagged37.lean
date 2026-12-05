import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags37_4 : List (RootTag 8) := [
  (11, [0, 1, 2, 3]),
  (11, [0, 1, 2, 4]),
  (11, [0, 1, 2, 5]),
  (13, [0, 1, 6, 2]),
  (3, [0, 1, 2, 7]),
  (11, [0, 1, 3, 4]),
  (11, [0, 1, 3, 5]),
  (13, [0, 1, 6, 3]),
  (3, [0, 1, 3, 7]),
  (11, [0, 1, 4, 5]),
  (13, [0, 1, 6, 4]),
  (3, [0, 1, 4, 7]),
  (13, [0, 1, 6, 5]),
  (3, [0, 1, 5, 7]),
  (3, [1, 0, 6, 7]),
  (11, [0, 2, 3, 4]),
  (11, [0, 2, 3, 5]),
  (3, [0, 2, 3, 6]),
  (3, [0, 2, 3, 7]),
  (11, [0, 2, 4, 5]),
  (3, [0, 2, 4, 6]),
  (3, [0, 2, 4, 7]),
  (3, [0, 2, 5, 6]),
  (3, [0, 2, 5, 7]),
  (1, [0, 2, 6, 7]),
  (11, [0, 3, 4, 5]),
  (3, [0, 3, 4, 6]),
  (3, [0, 3, 4, 7]),
  (3, [0, 3, 5, 6]),
  (3, [0, 3, 5, 7]),
  (1, [0, 3, 6, 7]),
  (3, [0, 4, 5, 6]),
  (3, [0, 4, 5, 7]),
  (1, [0, 4, 6, 7]),
  (1, [0, 5, 6, 7]),
  (0, [1, 2, 3, 4]),
  (0, [1, 2, 3, 5]),
  (1, [1, 6, 2, 3]),
  (0, [1, 2, 3, 7]),
  (0, [1, 2, 4, 5]),
  (1, [1, 6, 2, 4]),
  (0, [1, 2, 4, 7]),
  (1, [1, 6, 2, 5]),
  (0, [1, 2, 5, 7]),
  (1, [1, 6, 2, 7]),
  (0, [1, 3, 4, 5]),
  (1, [1, 6, 3, 4]),
  (0, [1, 3, 4, 7]),
  (1, [1, 6, 3, 5]),
  (0, [1, 3, 5, 7]),
  (1, [1, 6, 3, 7]),
  (1, [1, 6, 4, 5]),
  (0, [1, 4, 5, 7]),
  (1, [1, 6, 4, 7]),
  (1, [1, 6, 5, 7]),
  (0, [2, 3, 4, 5]),
  (0, [2, 3, 4, 6]),
  (0, [2, 3, 4, 7]),
  (0, [2, 3, 5, 6]),
  (0, [2, 3, 5, 7]),
  (0, [2, 3, 6, 7]),
  (0, [2, 4, 5, 6]),
  (0, [2, 4, 5, 7]),
  (0, [2, 4, 6, 7]),
  (0, [2, 5, 6, 7]),
  (0, [3, 4, 5, 6]),
  (0, [3, 4, 5, 7]),
  (0, [3, 4, 6, 7]),
  (0, [3, 5, 6, 7]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK37_4 : checkFootprintTags host37 4 tags37_4 = true := by decide +kernel
theorem tagLabelsOK37_4 : checkTagLabels models4 tags37_4 = true := by decide +kernel

def tags37_5 : List (RootTag 8) := [
  (75, [0, 1, 2, 3, 4]),
  (75, [0, 1, 2, 3, 5]),
  (77, [0, 1, 6, 2, 3]),
  (11, [0, 1, 2, 3, 7]),
  (75, [0, 1, 2, 4, 5]),
  (77, [0, 1, 6, 2, 4]),
  (11, [0, 1, 2, 4, 7]),
  (77, [0, 1, 6, 2, 5]),
  (11, [0, 1, 2, 5, 7]),
  (13, [0, 1, 6, 2, 7]),
  (75, [0, 1, 3, 4, 5]),
  (77, [0, 1, 6, 3, 4]),
  (11, [0, 1, 3, 4, 7]),
  (77, [0, 1, 6, 3, 5]),
  (11, [0, 1, 3, 5, 7]),
  (13, [0, 1, 6, 3, 7]),
  (77, [0, 1, 6, 4, 5]),
  (11, [0, 1, 4, 5, 7]),
  (13, [0, 1, 6, 4, 7]),
  (13, [0, 1, 6, 5, 7]),
  (75, [0, 2, 3, 4, 5]),
  (11, [0, 2, 3, 4, 6]),
  (11, [0, 2, 3, 4, 7]),
  (11, [0, 2, 3, 5, 6]),
  (11, [0, 2, 3, 5, 7]),
  (3, [0, 2, 3, 6, 7]),
  (11, [0, 2, 4, 5, 6]),
  (11, [0, 2, 4, 5, 7]),
  (3, [0, 2, 4, 6, 7]),
  (3, [0, 2, 5, 6, 7]),
  (11, [0, 3, 4, 5, 6]),
  (11, [0, 3, 4, 5, 7]),
  (3, [0, 3, 4, 6, 7]),
  (3, [0, 3, 5, 6, 7]),
  (3, [0, 4, 5, 6, 7]),
  (0, [1, 2, 3, 4, 5]),
  (1, [1, 6, 2, 3, 4]),
  (0, [1, 2, 3, 4, 7]),
  (1, [1, 6, 2, 3, 5]),
  (0, [1, 2, 3, 5, 7]),
  (1, [1, 6, 2, 3, 7]),
  (1, [1, 6, 2, 4, 5]),
  (0, [1, 2, 4, 5, 7]),
  (1, [1, 6, 2, 4, 7]),
  (1, [1, 6, 2, 5, 7]),
  (1, [1, 6, 3, 4, 5]),
  (0, [1, 3, 4, 5, 7]),
  (1, [1, 6, 3, 4, 7]),
  (1, [1, 6, 3, 5, 7]),
  (1, [1, 6, 4, 5, 7]),
  (0, [2, 3, 4, 5, 6]),
  (0, [2, 3, 4, 5, 7]),
  (0, [2, 3, 4, 6, 7]),
  (0, [2, 3, 5, 6, 7]),
  (0, [2, 4, 5, 6, 7]),
  (0, [3, 4, 5, 6, 7])
]
theorem tagsOK37_5 : checkFootprintTags host37 5 tags37_5 = true := by decide +kernel
theorem tagLabelsOK37_5 : checkTagLabels models5 tags37_5 = true := by decide +kernel

def tags37_6 : List (RootTag 8) := [
  (1099, [0, 1, 2, 3, 4, 5]),
  (1101, [0, 1, 6, 2, 3, 4]),
  (75, [0, 1, 2, 3, 4, 7]),
  (1101, [0, 1, 6, 2, 3, 5]),
  (75, [0, 1, 2, 3, 5, 7]),
  (77, [0, 1, 6, 2, 3, 7]),
  (1101, [0, 1, 6, 2, 4, 5]),
  (75, [0, 1, 2, 4, 5, 7]),
  (77, [0, 1, 6, 2, 4, 7]),
  (77, [0, 1, 6, 2, 5, 7]),
  (1101, [0, 1, 6, 3, 4, 5]),
  (75, [0, 1, 3, 4, 5, 7]),
  (77, [0, 1, 6, 3, 4, 7]),
  (77, [0, 1, 6, 3, 5, 7]),
  (77, [0, 1, 6, 4, 5, 7]),
  (75, [0, 2, 3, 4, 5, 6]),
  (75, [0, 2, 3, 4, 5, 7]),
  (11, [0, 2, 3, 4, 6, 7]),
  (11, [0, 2, 3, 5, 6, 7]),
  (11, [0, 2, 4, 5, 6, 7]),
  (11, [0, 3, 4, 5, 6, 7]),
  (1, [1, 6, 2, 3, 4, 5]),
  (0, [1, 2, 3, 4, 5, 7]),
  (1, [1, 6, 2, 3, 4, 7]),
  (1, [1, 6, 2, 3, 5, 7]),
  (1, [1, 6, 2, 4, 5, 7]),
  (1, [1, 6, 3, 4, 5, 7]),
  (0, [2, 3, 4, 5, 6, 7])
]
theorem tagsOK37_6 : checkFootprintTags host37 6 tags37_6 = true := by decide +kernel
theorem tagLabelsOK37_6 : checkTagLabels models6 tags37_6 = true := by decide +kernel

theorem valueTagged37_0 : bTagged0 host37 tags37_4 tags37_5 tags37_6 = -5424884473420800000000000 := by decide +kernel
theorem valueTagged37_2 : bTagged2 host37 tags37_4 tags37_5 tags37_6 = 3310450806240000000000000 := by decide +kernel
theorem valueTagged37_3 : bTagged3 host37 tags37_4 tags37_5 tags37_6 = 0 := by decide +kernel
theorem valueTagged37_5 : bTagged5 host37 tags37_4 tags37_5 tags37_6 = 2507972681924748919612800 := by decide +kernel
theorem valueTagged37_6 : bTagged6 host37 tags37_4 tags37_5 tags37_6 = 10462974333382326884544000 := by decide +kernel
theorem valueTagged37_7 : bTagged7 host37 tags37_4 tags37_5 tags37_6 = -4417203249123282453312000 := by decide +kernel
theorem valueTagged37_8 : bTagged8 host37 tags37_4 tags37_5 tags37_6 = 0 := by decide +kernel
theorem valueTagged37_9 : bTagged9 host37 tags37_4 tags37_5 tags37_6 = 0 := by decide +kernel
theorem valueTagged37_10 : bTagged10 host37 tags37_4 tags37_5 tags37_6 = 0 := by decide +kernel
theorem valueTagged37_11 : bTagged11 host37 tags37_4 tags37_5 tags37_6 = 0 := by decide +kernel
theorem valueTagged37_12 : bTagged12 host37 tags37_4 tags37_5 tags37_6 = 0 := by decide +kernel
theorem valueTagged37_13 : bTagged13 host37 tags37_4 tags37_5 tags37_6 = 0 := by decide +kernel
theorem valueTagged37_14 : bTagged14 host37 tags37_4 tags37_5 tags37_6 = -4987373598071354450736000 := by decide +kernel
theorem valueTagged37_15 : bTagged15 host37 tags37_4 tags37_5 tags37_6 = 0 := by decide +kernel
theorem valueTagged37_16 : bTagged16 host37 tags37_4 tags37_5 tags37_6 = -840750955776000000000000 := by decide +kernel
theorem valueTagged37_17 : bTagged17 host37 tags37_4 tags37_5 tags37_6 = 132412203092897132062080 := by decide +kernel
theorem valueTagged37_18 : bTagged18 host37 tags37_4 tags37_5 tags37_6 = 704861274353336841945600 := by decide +kernel
theorem valueTagged37_19 : bTagged19 host37 tags37_4 tags37_5 tags37_6 = 1422410300974520060807040 := by decide +kernel
end Erdos23Certificate103R1H8Core
