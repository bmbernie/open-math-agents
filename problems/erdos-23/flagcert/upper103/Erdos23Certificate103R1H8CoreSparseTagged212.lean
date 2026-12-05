import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags212_4 : List (RootTag 8) := [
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
  (3, [0, 1, 4, 7]),
  (11, [0, 1, 5, 6]),
  (3, [0, 1, 5, 7]),
  (3, [0, 1, 6, 7]),
  (13, [0, 2, 3, 4]),
  (13, [0, 2, 3, 5]),
  (13, [0, 2, 3, 6]),
  (3, [2, 0, 3, 7]),
  (11, [0, 2, 4, 5]),
  (11, [0, 2, 4, 6]),
  (3, [0, 2, 4, 7]),
  (11, [0, 2, 5, 6]),
  (3, [0, 2, 5, 7]),
  (3, [0, 2, 6, 7]),
  (3, [0, 4, 5, 3]),
  (3, [0, 4, 6, 3]),
  (1, [0, 4, 3, 7]),
  (3, [0, 5, 6, 3]),
  (1, [0, 5, 3, 7]),
  (1, [0, 6, 3, 7]),
  (11, [0, 4, 5, 6]),
  (3, [0, 4, 5, 7]),
  (3, [0, 4, 6, 7]),
  (3, [0, 5, 6, 7]),
  (3, [3, 1, 2, 4]),
  (3, [3, 1, 2, 5]),
  (3, [3, 1, 2, 6]),
  (3, [3, 1, 2, 7]),
  (0, [1, 2, 4, 5]),
  (0, [1, 2, 4, 6]),
  (0, [1, 2, 4, 7]),
  (0, [1, 2, 5, 6]),
  (0, [1, 2, 5, 7]),
  (0, [1, 2, 6, 7]),
  (1, [1, 3, 4, 5]),
  (1, [1, 3, 4, 6]),
  (1, [1, 3, 4, 7]),
  (1, [1, 3, 5, 6]),
  (1, [1, 3, 5, 7]),
  (1, [1, 3, 6, 7]),
  (0, [1, 4, 5, 6]),
  (0, [1, 4, 5, 7]),
  (0, [1, 4, 6, 7]),
  (0, [1, 5, 6, 7]),
  (1, [2, 3, 4, 5]),
  (1, [2, 3, 4, 6]),
  (1, [2, 3, 4, 7]),
  (1, [2, 3, 5, 6]),
  (1, [2, 3, 5, 7]),
  (1, [2, 3, 6, 7]),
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
theorem tagsOK212_4 : checkFootprintTags host212 4 tags212_4 = true := by decide +kernel
theorem tagLabelsOK212_4 : checkTagLabels models4 tags212_4 = true := by decide +kernel

def tags212_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [0, 3, 1, 2, 5]),
  (94, [0, 3, 1, 2, 6]),
  (30, [0, 3, 1, 2, 7]),
  (75, [0, 1, 2, 4, 5]),
  (75, [0, 1, 2, 4, 6]),
  (11, [0, 1, 2, 4, 7]),
  (75, [0, 1, 2, 5, 6]),
  (11, [0, 1, 2, 5, 7]),
  (11, [0, 1, 2, 6, 7]),
  (77, [0, 1, 3, 4, 5]),
  (77, [0, 1, 3, 4, 6]),
  (13, [0, 1, 3, 4, 7]),
  (77, [0, 1, 3, 5, 6]),
  (13, [0, 1, 3, 5, 7]),
  (13, [0, 1, 3, 6, 7]),
  (75, [0, 1, 4, 5, 6]),
  (11, [0, 1, 4, 5, 7]),
  (11, [0, 1, 4, 6, 7]),
  (11, [0, 1, 5, 6, 7]),
  (77, [0, 2, 3, 4, 5]),
  (77, [0, 2, 3, 4, 6]),
  (13, [0, 2, 3, 4, 7]),
  (77, [0, 2, 3, 5, 6]),
  (13, [0, 2, 3, 5, 7]),
  (13, [0, 2, 3, 6, 7]),
  (75, [0, 2, 4, 5, 6]),
  (11, [0, 2, 4, 5, 7]),
  (11, [0, 2, 4, 6, 7]),
  (11, [0, 2, 5, 6, 7]),
  (11, [0, 4, 5, 6, 3]),
  (3, [0, 4, 5, 3, 7]),
  (3, [0, 4, 6, 3, 7]),
  (3, [0, 5, 6, 3, 7]),
  (11, [0, 4, 5, 6, 7]),
  (3, [3, 1, 2, 4, 5]),
  (3, [3, 1, 2, 4, 6]),
  (3, [3, 1, 2, 4, 7]),
  (3, [3, 1, 2, 5, 6]),
  (3, [3, 1, 2, 5, 7]),
  (3, [3, 1, 2, 6, 7]),
  (0, [1, 2, 4, 5, 6]),
  (0, [1, 2, 4, 5, 7]),
  (0, [1, 2, 4, 6, 7]),
  (0, [1, 2, 5, 6, 7]),
  (1, [1, 3, 4, 5, 6]),
  (1, [1, 3, 4, 5, 7]),
  (1, [1, 3, 4, 6, 7]),
  (1, [1, 3, 5, 6, 7]),
  (0, [1, 4, 5, 6, 7]),
  (1, [2, 3, 4, 5, 6]),
  (1, [2, 3, 4, 5, 7]),
  (1, [2, 3, 4, 6, 7]),
  (1, [2, 3, 5, 6, 7]),
  (0, [2, 4, 5, 6, 7]),
  (0, [3, 4, 5, 6, 7])
]
theorem tagsOK212_5 : checkFootprintTags host212 5 tags212_5 = true := by decide +kernel
theorem tagLabelsOK212_5 : checkTagLabels models5 tags212_5 = true := by decide +kernel

def tags212_6 : List (RootTag 8) := [
  (1118, [0, 3, 1, 2, 4, 5]),
  (1118, [0, 3, 1, 2, 4, 6]),
  (94, [0, 3, 1, 2, 4, 7]),
  (1118, [0, 3, 1, 2, 5, 6]),
  (94, [0, 3, 1, 2, 5, 7]),
  (94, [0, 3, 1, 2, 6, 7]),
  (1099, [0, 1, 2, 4, 5, 6]),
  (75, [0, 1, 2, 4, 5, 7]),
  (75, [0, 1, 2, 4, 6, 7]),
  (75, [0, 1, 2, 5, 6, 7]),
  (1101, [0, 1, 3, 4, 5, 6]),
  (77, [0, 1, 3, 4, 5, 7]),
  (77, [0, 1, 3, 4, 6, 7]),
  (77, [0, 1, 3, 5, 6, 7]),
  (75, [0, 1, 4, 5, 6, 7]),
  (1101, [0, 2, 3, 4, 5, 6]),
  (77, [0, 2, 3, 4, 5, 7]),
  (77, [0, 2, 3, 4, 6, 7]),
  (77, [0, 2, 3, 5, 6, 7]),
  (75, [0, 2, 4, 5, 6, 7]),
  (11, [0, 4, 5, 6, 3, 7]),
  (3, [3, 1, 2, 4, 5, 6]),
  (3, [3, 1, 2, 4, 5, 7]),
  (3, [3, 1, 2, 4, 6, 7]),
  (3, [3, 1, 2, 5, 6, 7]),
  (0, [1, 2, 4, 5, 6, 7]),
  (1, [1, 3, 4, 5, 6, 7]),
  (1, [2, 3, 4, 5, 6, 7])
]
theorem tagsOK212_6 : checkFootprintTags host212 6 tags212_6 = true := by decide +kernel
theorem tagLabelsOK212_6 : checkTagLabels models6 tags212_6 = true := by decide +kernel

theorem valueTagged212_0 : bTagged0 host212 tags212_4 tags212_5 tags212_6 = -2108744018380800000000000 := by decide +kernel
theorem valueTagged212_2 : bTagged2 host212 tags212_4 tags212_5 tags212_6 = 2508816978720000000000000 := by decide +kernel
theorem valueTagged212_3 : bTagged3 host212 tags212_4 tags212_5 tags212_6 = 0 := by decide +kernel
theorem valueTagged212_5 : bTagged5 host212 tags212_4 tags212_5 tags212_6 = 5113140735387857268556800 := by decide +kernel
theorem valueTagged212_6 : bTagged6 host212 tags212_4 tags212_5 tags212_6 = -2549819110431943232640000 := by decide +kernel
theorem valueTagged212_7 : bTagged7 host212 tags212_4 tags212_5 tags212_6 = 879957894658746786796800 := by decide +kernel
theorem valueTagged212_8 : bTagged8 host212 tags212_4 tags212_5 tags212_6 = 2177299021819006257465600 := by decide +kernel
theorem valueTagged212_9 : bTagged9 host212 tags212_4 tags212_5 tags212_6 = 0 := by decide +kernel
theorem valueTagged212_10 : bTagged10 host212 tags212_4 tags212_5 tags212_6 = 0 := by decide +kernel
theorem valueTagged212_11 : bTagged11 host212 tags212_4 tags212_5 tags212_6 = 0 := by decide +kernel
theorem valueTagged212_12 : bTagged12 host212 tags212_4 tags212_5 tags212_6 = 0 := by decide +kernel
theorem valueTagged212_13 : bTagged13 host212 tags212_4 tags212_5 tags212_6 = 0 := by decide +kernel
theorem valueTagged212_14 : bTagged14 host212 tags212_4 tags212_5 tags212_6 = -3107591769650073087211200 := by decide +kernel
theorem valueTagged212_15 : bTagged15 host212 tags212_4 tags212_5 tags212_6 = 0 := by decide +kernel
theorem valueTagged212_16 : bTagged16 host212 tags212_4 tags212_5 tags212_6 = -1006476862694400000000000 := by decide +kernel
theorem valueTagged212_17 : bTagged17 host212 tags212_4 tags212_5 tags212_6 = -238474324151818162314240 := by decide +kernel
theorem valueTagged212_18 : bTagged18 host212 tags212_4 tags212_5 tags212_6 = -935231640721355727273600 := by decide +kernel
theorem valueTagged212_19 : bTagged19 host212 tags212_4 tags212_5 tags212_6 = 1036489330737800619190080 := by decide +kernel
end Erdos23Certificate103R1H8Core
