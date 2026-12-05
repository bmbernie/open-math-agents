import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags275_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (13, [0, 1, 5, 2]),
  (30, [0, 6, 1, 2]),
  (11, [0, 1, 2, 7]),
  (13, [0, 1, 3, 4]),
  (11, [1, 0, 3, 5]),
  (11, [1, 0, 3, 6]),
  (13, [0, 1, 3, 7]),
  (30, [0, 5, 1, 4]),
  (13, [0, 1, 6, 4]),
  (11, [0, 1, 4, 7]),
  (11, [1, 0, 5, 6]),
  (13, [0, 1, 5, 7]),
  (13, [0, 1, 6, 7]),
  (13, [0, 2, 3, 4]),
  (3, [2, 0, 3, 5]),
  (11, [2, 0, 3, 6]),
  (13, [0, 2, 3, 7]),
  (13, [0, 4, 5, 2]),
  (13, [0, 2, 6, 4]),
  (11, [0, 2, 4, 7]),
  (3, [2, 0, 6, 5]),
  (3, [0, 2, 7, 5]),
  (13, [0, 2, 6, 7]),
  (3, [4, 0, 5, 3]),
  (1, [0, 4, 3, 6]),
  (3, [0, 4, 7, 3]),
  (0, [0, 3, 5, 6]),
  (1, [0, 7, 3, 5]),
  (1, [0, 7, 3, 6]),
  (3, [4, 0, 5, 6]),
  (13, [0, 4, 5, 7]),
  (3, [0, 4, 7, 6]),
  (1, [0, 7, 5, 6]),
  (3, [3, 1, 2, 4]),
  (13, [1, 3, 2, 5]),
  (30, [1, 2, 3, 6]),
  (3, [3, 1, 2, 7]),
  (3, [5, 1, 4, 2]),
  (3, [6, 1, 2, 4]),
  (0, [1, 2, 4, 7]),
  (13, [1, 6, 2, 5]),
  (1, [1, 5, 2, 7]),
  (3, [6, 1, 2, 7]),
  (13, [1, 5, 4, 3]),
  (3, [1, 3, 6, 4]),
  (1, [1, 3, 4, 7]),
  (11, [1, 3, 5, 6]),
  (3, [1, 3, 5, 7]),
  (3, [1, 3, 6, 7]),
  (13, [1, 5, 4, 6]),
  (3, [5, 1, 4, 7]),
  (1, [1, 6, 4, 7]),
  (3, [1, 5, 6, 7]),
  (12, [2, 4, 5, 3]),
  (3, [2, 3, 6, 4]),
  (1, [2, 3, 4, 7]),
  (3, [2, 3, 6, 5]),
  (1, [2, 3, 5, 7]),
  (3, [2, 3, 6, 7]),
  (12, [2, 4, 5, 6]),
  (1, [4, 5, 2, 7]),
  (1, [2, 6, 4, 7]),
  (1, [2, 6, 5, 7]),
  (1, [4, 5, 3, 6]),
  (1, [4, 5, 3, 7]),
  (0, [3, 4, 6, 7]),
  (0, [3, 5, 6, 7]),
  (1, [4, 5, 6, 7])
]
theorem tagsOK275_4 : checkFootprintTags host275 4 tags275_4 = true := by decide +kernel
theorem tagLabelsOK275_4 : checkTagLabels models4 tags275_4 = true := by decide +kernel

def tags275_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [1, 2, 0, 3, 5]),
  (222, [1, 2, 0, 3, 6]),
  (94, [0, 3, 1, 2, 7]),
  (94, [0, 5, 1, 4, 2]),
  (94, [0, 6, 1, 2, 4]),
  (75, [0, 1, 2, 4, 7]),
  (94, [1, 2, 0, 6, 5]),
  (77, [0, 1, 5, 2, 7]),
  (94, [0, 6, 1, 2, 7]),
  (94, [1, 4, 0, 5, 3]),
  (77, [1, 0, 4, 3, 6]),
  (77, [0, 1, 3, 4, 7]),
  (75, [1, 0, 3, 5, 6]),
  (77, [1, 0, 7, 3, 5]),
  (77, [1, 0, 7, 3, 6]),
  (94, [1, 4, 0, 5, 6]),
  (94, [0, 5, 1, 4, 7]),
  (77, [0, 1, 6, 4, 7]),
  (77, [1, 0, 7, 5, 6]),
  (86, [2, 4, 0, 5, 3]),
  (77, [2, 0, 4, 3, 6]),
  (77, [0, 2, 3, 4, 7]),
  (11, [2, 0, 3, 6, 5]),
  (13, [0, 2, 3, 7, 5]),
  (77, [2, 0, 7, 3, 6]),
  (86, [2, 4, 0, 5, 6]),
  (77, [0, 4, 5, 2, 7]),
  (77, [0, 2, 6, 4, 7]),
  (13, [0, 2, 6, 7, 5]),
  (3, [4, 0, 5, 3, 6]),
  (13, [0, 4, 5, 7, 3]),
  (3, [0, 4, 7, 3, 6]),
  (1, [0, 7, 3, 5, 6]),
  (13, [0, 4, 5, 7, 6]),
  (86, [3, 5, 1, 4, 2]),
  (30, [1, 2, 3, 6, 4]),
  (3, [3, 1, 2, 4, 7]),
  (94, [1, 2, 3, 6, 5]),
  (13, [1, 3, 2, 5, 7]),
  (30, [1, 2, 3, 6, 7]),
  (86, [5, 6, 1, 2, 4]),
  (3, [5, 1, 4, 2, 7]),
  (3, [6, 1, 2, 4, 7]),
  (13, [1, 6, 2, 5, 7]),
  (77, [1, 5, 4, 3, 6]),
  (13, [1, 5, 4, 3, 7]),
  (3, [1, 3, 6, 4, 7]),
  (11, [1, 3, 5, 6, 7]),
  (13, [1, 5, 4, 6, 7]),
  (76, [2, 4, 5, 3, 6]),
  (12, [2, 4, 5, 3, 7]),
  (3, [2, 3, 6, 4, 7]),
  (3, [2, 3, 6, 5, 7]),
  (12, [2, 4, 5, 6, 7]),
  (1, [4, 5, 3, 6, 7])
]
theorem tagsOK275_5 : checkFootprintTags host275 5 tags275_5 = true := by decide +kernel
theorem tagLabelsOK275_5 : checkTagLabels models5 tags275_5 = true := by decide +kernel

def tags275_6 : List (RootTag 8) := [
  (3448, [0, 3, 5, 1, 4, 2]),
  (3302, [1, 2, 0, 4, 3, 6]),
  (1118, [0, 3, 1, 2, 4, 7]),
  (1246, [1, 2, 0, 3, 6, 5]),
  (1197, [0, 1, 3, 2, 5, 7]),
  (3302, [1, 2, 0, 7, 3, 6]),
  (3448, [0, 5, 6, 1, 2, 4]),
  (1118, [0, 5, 1, 4, 2, 7]),
  (1118, [0, 6, 1, 2, 4, 7]),
  (1197, [0, 1, 6, 2, 5, 7]),
  (1118, [1, 4, 0, 5, 3, 6]),
  (1197, [0, 1, 5, 4, 3, 7]),
  (1109, [0, 1, 3, 6, 4, 7]),
  (1101, [1, 0, 7, 3, 5, 6]),
  (1197, [0, 1, 5, 4, 6, 7]),
  (1110, [2, 4, 0, 5, 3, 6]),
  (1187, [0, 2, 4, 5, 3, 7]),
  (1109, [0, 2, 3, 6, 4, 7]),
  (77, [2, 0, 7, 3, 6, 5]),
  (1187, [0, 2, 4, 5, 6, 7]),
  (13, [0, 4, 5, 7, 3, 6]),
  (3298, [1, 2, 5, 4, 3, 6]),
  (86, [3, 5, 1, 4, 2, 7]),
  (30, [1, 2, 3, 6, 4, 7]),
  (94, [1, 2, 3, 6, 5, 7]),
  (86, [5, 6, 1, 2, 4, 7]),
  (77, [1, 5, 4, 3, 6, 7]),
  (76, [2, 4, 5, 3, 6, 7])
]
theorem tagsOK275_6 : checkFootprintTags host275 6 tags275_6 = true := by decide +kernel
theorem tagLabelsOK275_6 : checkTagLabels models6 tags275_6 = true := by decide +kernel

theorem valueTagged275_0 : bTagged0 host275 tags275_4 tags275_5 tags275_6 = 6669609040166400000000000 := by decide +kernel
theorem valueTagged275_1 : bTagged1 host275 tags275_4 tags275_5 tags275_6 = 0 := by decide +kernel
theorem valueTagged275_2 : bTagged2 host275 tags275_4 tags275_5 tags275_6 = 1054398125952000000000000 := by decide +kernel
theorem valueTagged275_3 : bTagged3 host275 tags275_4 tags275_5 tags275_6 = 323317249363460019590880 := by decide +kernel
theorem valueTagged275_4 : bTagged4 host275 tags275_4 tags275_5 tags275_6 = 0 := by decide +kernel
theorem valueTagged275_5 : bTagged5 host275 tags275_4 tags275_5 tags275_6 = 0 := by decide +kernel
theorem valueTagged275_6 : bTagged6 host275 tags275_4 tags275_5 tags275_6 = 8974142120520148960339200 := by decide +kernel
theorem valueTagged275_7 : bTagged7 host275 tags275_4 tags275_5 tags275_6 = -821851790537618665689600 := by decide +kernel
theorem valueTagged275_8 : bTagged8 host275 tags275_4 tags275_5 tags275_6 = 6585621817772565125078400 := by decide +kernel
theorem valueTagged275_9 : bTagged9 host275 tags275_4 tags275_5 tags275_6 = -740887067485498823424000 := by decide +kernel
theorem valueTagged275_10 : bTagged10 host275 tags275_4 tags275_5 tags275_6 = 936414095904000000000000 := by decide +kernel
theorem valueTagged275_11 : bTagged11 host275 tags275_4 tags275_5 tags275_6 = -7521720197295708570643200 := by decide +kernel
theorem valueTagged275_12 : bTagged12 host275 tags275_4 tags275_5 tags275_6 = -6195823502563481286729600 := by decide +kernel
theorem valueTagged275_13 : bTagged13 host275 tags275_4 tags275_5 tags275_6 = 0 := by decide +kernel
theorem valueTagged275_14 : bTagged14 host275 tags275_4 tags275_5 tags275_6 = -7718789432079152881804800 := by decide +kernel
theorem valueTagged275_15 : bTagged15 host275 tags275_4 tags275_5 tags275_6 = 1410602592545554119091200 := by decide +kernel
theorem valueTagged275_16 : bTagged16 host275 tags275_4 tags275_5 tags275_6 = -567052575856202305324800 := by decide +kernel
theorem valueTagged275_17 : bTagged17 host275 tags275_4 tags275_5 tags275_6 = 872685843547105296525120 := by decide +kernel
theorem valueTagged275_18 : bTagged18 host275 tags275_4 tags275_5 tags275_6 = -1534705173979816709449920 := by decide +kernel
theorem valueTagged275_19 : bTagged19 host275 tags275_4 tags275_5 tags275_6 = -1784252232554001809756160 := by decide +kernel
end Erdos23Certificate103R1H8Core
