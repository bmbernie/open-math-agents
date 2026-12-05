import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags304_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (30, [0, 4, 1, 2]),
  (11, [0, 1, 2, 5]),
  (13, [0, 1, 6, 2]),
  (13, [0, 1, 7, 2]),
  (11, [1, 0, 3, 4]),
  (13, [0, 1, 3, 5]),
  (11, [1, 0, 3, 6]),
  (11, [1, 0, 3, 7]),
  (13, [0, 1, 4, 5]),
  (11, [1, 0, 4, 6]),
  (11, [1, 0, 4, 7]),
  (13, [0, 1, 6, 5]),
  (13, [0, 1, 7, 5]),
  (11, [1, 0, 6, 7]),
  (11, [2, 0, 3, 4]),
  (13, [0, 2, 3, 5]),
  (3, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (13, [0, 2, 4, 5]),
  (3, [2, 0, 4, 6]),
  (3, [2, 0, 4, 7]),
  (3, [0, 2, 5, 6]),
  (3, [0, 2, 5, 7]),
  (1, [0, 2, 6, 7]),
  (1, [0, 5, 3, 4]),
  (0, [0, 3, 4, 6]),
  (0, [0, 3, 4, 7]),
  (1, [0, 5, 3, 6]),
  (1, [0, 5, 3, 7]),
  (0, [0, 3, 6, 7]),
  (1, [0, 5, 4, 6]),
  (1, [0, 5, 4, 7]),
  (0, [0, 4, 6, 7]),
  (1, [0, 5, 6, 7]),
  (30, [1, 2, 3, 4]),
  (3, [3, 1, 2, 5]),
  (13, [1, 3, 2, 6]),
  (13, [1, 3, 2, 7]),
  (3, [4, 1, 2, 5]),
  (13, [1, 4, 2, 6]),
  (13, [1, 4, 2, 7]),
  (1, [1, 6, 2, 5]),
  (1, [1, 7, 2, 5]),
  (3, [1, 6, 7, 2]),
  (3, [1, 3, 4, 5]),
  (11, [1, 3, 4, 6]),
  (11, [1, 3, 4, 7]),
  (3, [1, 3, 6, 5]),
  (3, [1, 3, 7, 5]),
  (11, [1, 3, 6, 7]),
  (3, [1, 4, 6, 5]),
  (3, [1, 4, 7, 5]),
  (11, [1, 4, 6, 7]),
  (3, [1, 6, 7, 5]),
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
theorem tagsOK304_4 : checkFootprintTags host304 4 tags304_4 = true := by decide +kernel
theorem tagLabelsOK304_4 : checkTagLabels models4 tags304_4 = true := by decide +kernel

def tags304_5 : List (RootTag 8) := [
  (222, [1, 2, 0, 3, 4]),
  (94, [0, 3, 1, 2, 5]),
  (94, [1, 2, 0, 3, 6]),
  (94, [1, 2, 0, 3, 7]),
  (94, [0, 4, 1, 2, 5]),
  (94, [1, 2, 0, 4, 6]),
  (94, [1, 2, 0, 4, 7]),
  (77, [0, 1, 6, 2, 5]),
  (77, [0, 1, 7, 2, 5]),
  (77, [1, 0, 2, 6, 7]),
  (77, [1, 0, 5, 3, 4]),
  (75, [1, 0, 3, 4, 6]),
  (75, [1, 0, 3, 4, 7]),
  (77, [1, 0, 5, 3, 6]),
  (77, [1, 0, 5, 3, 7]),
  (75, [1, 0, 3, 6, 7]),
  (77, [1, 0, 5, 4, 6]),
  (77, [1, 0, 5, 4, 7]),
  (75, [1, 0, 4, 6, 7]),
  (77, [1, 0, 5, 6, 7]),
  (77, [2, 0, 5, 3, 4]),
  (11, [2, 0, 3, 4, 6]),
  (11, [2, 0, 3, 4, 7]),
  (13, [0, 2, 3, 5, 6]),
  (13, [0, 2, 3, 5, 7]),
  (3, [2, 0, 3, 6, 7]),
  (13, [0, 2, 4, 5, 6]),
  (13, [0, 2, 4, 5, 7]),
  (3, [2, 0, 4, 6, 7]),
  (3, [0, 2, 5, 6, 7]),
  (1, [0, 5, 3, 4, 6]),
  (1, [0, 5, 3, 4, 7]),
  (0, [0, 3, 4, 6, 7]),
  (1, [0, 5, 3, 6, 7]),
  (1, [0, 5, 4, 6, 7]),
  (30, [1, 2, 3, 4, 5]),
  (94, [1, 2, 3, 4, 6]),
  (94, [1, 2, 3, 4, 7]),
  (13, [1, 3, 2, 6, 5]),
  (13, [1, 3, 2, 7, 5]),
  (77, [1, 3, 2, 6, 7]),
  (13, [1, 4, 2, 6, 5]),
  (13, [1, 4, 2, 7, 5]),
  (77, [1, 4, 2, 6, 7]),
  (3, [1, 6, 7, 2, 5]),
  (11, [1, 3, 4, 6, 5]),
  (11, [1, 3, 4, 7, 5]),
  (75, [1, 3, 4, 6, 7]),
  (11, [1, 3, 6, 7, 5]),
  (11, [1, 4, 6, 7, 5]),
  (3, [2, 3, 4, 5, 6]),
  (3, [2, 3, 4, 5, 7]),
  (3, [2, 3, 4, 6, 7]),
  (1, [2, 3, 5, 6, 7]),
  (1, [2, 4, 5, 6, 7]),
  (0, [3, 4, 5, 6, 7])
]
theorem tagsOK304_5 : checkFootprintTags host304 5 tags304_5 = true := by decide +kernel
theorem tagLabelsOK304_5 : checkTagLabels models5 tags304_5 = true := by decide +kernel

def tags304_6 : List (RootTag 8) := [
  (3302, [1, 2, 0, 5, 3, 4]),
  (1246, [1, 2, 0, 3, 4, 6]),
  (1246, [1, 2, 0, 3, 4, 7]),
  (1197, [0, 1, 3, 2, 6, 5]),
  (1197, [0, 1, 3, 2, 7, 5]),
  (1118, [1, 2, 0, 3, 6, 7]),
  (1197, [0, 1, 4, 2, 6, 5]),
  (1197, [0, 1, 4, 2, 7, 5]),
  (1118, [1, 2, 0, 4, 6, 7]),
  (1109, [0, 1, 6, 7, 2, 5]),
  (1101, [1, 0, 5, 3, 4, 6]),
  (1101, [1, 0, 5, 3, 4, 7]),
  (1099, [1, 0, 3, 4, 6, 7]),
  (1101, [1, 0, 5, 3, 6, 7]),
  (1101, [1, 0, 5, 4, 6, 7]),
  (77, [2, 0, 5, 3, 4, 6]),
  (77, [2, 0, 5, 3, 4, 7]),
  (11, [2, 0, 3, 4, 6, 7]),
  (13, [0, 2, 3, 5, 6, 7]),
  (13, [0, 2, 4, 5, 6, 7]),
  (1, [0, 5, 3, 4, 6, 7]),
  (94, [1, 2, 3, 4, 6, 5]),
  (94, [1, 2, 3, 4, 7, 5]),
  (1118, [1, 2, 3, 4, 6, 7]),
  (77, [1, 3, 2, 6, 7, 5]),
  (77, [1, 4, 2, 6, 7, 5]),
  (75, [1, 3, 4, 6, 7, 5]),
  (3, [2, 3, 4, 5, 6, 7])
]
theorem tagsOK304_6 : checkFootprintTags host304 6 tags304_6 = true := by decide +kernel
theorem tagLabelsOK304_6 : checkTagLabels models6 tags304_6 = true := by decide +kernel

theorem valueTagged304_0 : bTagged0 host304 tags304_4 tags304_5 tags304_6 = 5332880279116800000000000 := by decide +kernel
theorem valueTagged304_1 : bTagged1 host304 tags304_4 tags304_5 tags304_6 = -180419690496000000000000 := by decide +kernel
theorem valueTagged304_2 : bTagged2 host304 tags304_4 tags304_5 tags304_6 = 905549323680000000000000 := by decide +kernel
theorem valueTagged304_3 : bTagged3 host304 tags304_4 tags304_5 tags304_6 = 1584993425114712888163680 := by decide +kernel
theorem valueTagged304_4 : bTagged4 host304 tags304_4 tags304_5 tags304_6 = 0 := by decide +kernel
theorem valueTagged304_5 : bTagged5 host304 tags304_4 tags304_5 tags304_6 = -1088068943747819058931200 := by decide +kernel
theorem valueTagged304_6 : bTagged6 host304 tags304_4 tags304_5 tags304_6 = -13803355758930958437465600 := by decide +kernel
theorem valueTagged304_7 : bTagged7 host304 tags304_4 tags304_5 tags304_6 = -297122150535164303904000 := by decide +kernel
theorem valueTagged304_8 : bTagged8 host304 tags304_4 tags304_5 tags304_6 = 1117220974770724592140800 := by decide +kernel
theorem valueTagged304_9 : bTagged9 host304 tags304_4 tags304_5 tags304_6 = 0 := by decide +kernel
theorem valueTagged304_10 : bTagged10 host304 tags304_4 tags304_5 tags304_6 = 2191115203200000000000000 := by decide +kernel
theorem valueTagged304_11 : bTagged11 host304 tags304_4 tags304_5 tags304_6 = 277080008691036428121600 := by decide +kernel
theorem valueTagged304_12 : bTagged12 host304 tags304_4 tags304_5 tags304_6 = 4880299398759168613804800 := by decide +kernel
theorem valueTagged304_13 : bTagged13 host304 tags304_4 tags304_5 tags304_6 = 0 := by decide +kernel
theorem valueTagged304_14 : bTagged14 host304 tags304_4 tags304_5 tags304_6 = 1942443353608818599424000 := by decide +kernel
theorem valueTagged304_15 : bTagged15 host304 tags304_4 tags304_5 tags304_6 = 0 := by decide +kernel
theorem valueTagged304_16 : bTagged16 host304 tags304_4 tags304_5 tags304_6 = -641282983027200000000000 := by decide +kernel
theorem valueTagged304_17 : bTagged17 host304 tags304_4 tags304_5 tags304_6 = 1055280329875971688948800 := by decide +kernel
theorem valueTagged304_18 : bTagged18 host304 tags304_4 tags304_5 tags304_6 = -585892067395407727876800 := by decide +kernel
theorem valueTagged304_19 : bTagged19 host304 tags304_4 tags304_5 tags304_6 = -2749002513519469615958400 := by decide +kernel
end Erdos23Certificate103R1H8Core
