import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags256_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (3, [0, 1, 2, 5]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (13, [0, 1, 3, 4]),
  (3, [1, 0, 3, 5]),
  (3, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (13, [0, 4, 5, 1]),
  (3, [0, 1, 4, 6]),
  (3, [0, 1, 4, 7]),
  (12, [0, 5, 6, 1]),
  (1, [0, 1, 5, 7]),
  (1, [0, 1, 6, 7]),
  (13, [0, 2, 3, 4]),
  (3, [2, 0, 3, 5]),
  (3, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (13, [0, 4, 5, 2]),
  (3, [0, 2, 4, 6]),
  (3, [0, 2, 4, 7]),
  (12, [0, 5, 6, 2]),
  (1, [0, 2, 5, 7]),
  (1, [0, 2, 6, 7]),
  (3, [4, 0, 5, 3]),
  (1, [0, 4, 3, 6]),
  (1, [0, 4, 3, 7]),
  (1, [5, 6, 0, 3]),
  (0, [0, 3, 5, 7]),
  (0, [0, 3, 6, 7]),
  (13, [4, 5, 6, 0]),
  (3, [4, 0, 5, 7]),
  (1, [0, 4, 6, 7]),
  (1, [5, 6, 0, 7]),
  (3, [3, 1, 2, 4]),
  (3, [3, 1, 2, 5]),
  (3, [3, 1, 2, 6]),
  (3, [3, 1, 2, 7]),
  (1, [4, 5, 1, 2]),
  (0, [1, 2, 4, 6]),
  (0, [1, 2, 4, 7]),
  (1, [5, 6, 1, 2]),
  (0, [1, 2, 5, 7]),
  (0, [1, 2, 6, 7]),
  (12, [1, 4, 5, 3]),
  (1, [1, 3, 4, 6]),
  (1, [1, 3, 4, 7]),
  (12, [1, 5, 6, 3]),
  (1, [1, 3, 5, 7]),
  (1, [1, 3, 6, 7]),
  (3, [5, 4, 6, 1]),
  (1, [4, 5, 1, 7]),
  (0, [1, 4, 6, 7]),
  (1, [5, 6, 1, 7]),
  (12, [2, 4, 5, 3]),
  (1, [2, 3, 4, 6]),
  (1, [2, 3, 4, 7]),
  (12, [2, 5, 6, 3]),
  (1, [2, 3, 5, 7]),
  (1, [2, 3, 6, 7]),
  (3, [5, 4, 6, 2]),
  (1, [4, 5, 2, 7]),
  (0, [2, 4, 6, 7]),
  (1, [5, 6, 2, 7]),
  (3, [5, 4, 6, 3]),
  (1, [4, 5, 3, 7]),
  (0, [3, 4, 6, 7]),
  (1, [5, 6, 3, 7]),
  (3, [5, 4, 6, 7])
]
theorem tagsOK256_4 : checkFootprintTags host256 4 tags256_4 = true := by decide +kernel
theorem tagLabelsOK256_4 : checkTagLabels models4 tags256_4 = true := by decide +kernel

def tags256_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (30, [0, 3, 1, 2, 5]),
  (30, [0, 3, 1, 2, 6]),
  (30, [0, 3, 1, 2, 7]),
  (77, [0, 4, 5, 1, 2]),
  (11, [0, 1, 2, 4, 6]),
  (11, [0, 1, 2, 4, 7]),
  (76, [0, 5, 6, 1, 2]),
  (3, [0, 1, 2, 5, 7]),
  (3, [0, 1, 2, 6, 7]),
  (86, [1, 4, 0, 5, 3]),
  (13, [0, 1, 3, 4, 6]),
  (13, [0, 1, 3, 4, 7]),
  (76, [1, 5, 6, 0, 3]),
  (3, [1, 0, 3, 5, 7]),
  (3, [1, 0, 3, 6, 7]),
  (86, [0, 5, 4, 6, 1]),
  (13, [0, 4, 5, 1, 7]),
  (3, [0, 1, 4, 6, 7]),
  (12, [0, 5, 6, 1, 7]),
  (86, [2, 4, 0, 5, 3]),
  (13, [0, 2, 3, 4, 6]),
  (13, [0, 2, 3, 4, 7]),
  (76, [2, 5, 6, 0, 3]),
  (3, [2, 0, 3, 5, 7]),
  (3, [2, 0, 3, 6, 7]),
  (86, [0, 5, 4, 6, 2]),
  (13, [0, 4, 5, 2, 7]),
  (3, [0, 2, 4, 6, 7]),
  (12, [0, 5, 6, 2, 7]),
  (13, [4, 5, 6, 0, 3]),
  (3, [4, 0, 5, 3, 7]),
  (1, [0, 4, 3, 6, 7]),
  (1, [5, 6, 0, 3, 7]),
  (13, [4, 5, 6, 0, 7]),
  (76, [3, 4, 5, 1, 2]),
  (3, [3, 1, 2, 4, 6]),
  (3, [3, 1, 2, 4, 7]),
  (76, [3, 5, 6, 1, 2]),
  (3, [3, 1, 2, 5, 7]),
  (3, [3, 1, 2, 6, 7]),
  (3, [5, 4, 6, 1, 2]),
  (1, [4, 5, 1, 2, 7]),
  (0, [1, 2, 4, 6, 7]),
  (1, [5, 6, 1, 2, 7]),
  (76, [5, 1, 3, 4, 6]),
  (12, [1, 4, 5, 3, 7]),
  (1, [1, 3, 4, 6, 7]),
  (12, [1, 5, 6, 3, 7]),
  (3, [5, 4, 6, 1, 7]),
  (76, [5, 2, 3, 4, 6]),
  (12, [2, 4, 5, 3, 7]),
  (1, [2, 3, 4, 6, 7]),
  (12, [2, 5, 6, 3, 7]),
  (3, [5, 4, 6, 2, 7]),
  (3, [5, 4, 6, 3, 7])
]
theorem tagsOK256_5 : checkFootprintTags host256 5 tags256_5 = true := by decide +kernel
theorem tagLabelsOK256_5 : checkTagLabels models5 tags256_5 = true := by decide +kernel

def tags256_6 : List (RootTag 8) := [
  (3298, [0, 3, 4, 5, 1, 2]),
  (94, [0, 3, 1, 2, 4, 6]),
  (94, [0, 3, 1, 2, 4, 7]),
  (3296, [0, 3, 5, 6, 1, 2]),
  (30, [0, 3, 1, 2, 5, 7]),
  (30, [0, 3, 1, 2, 6, 7]),
  (1110, [0, 5, 4, 6, 1, 2]),
  (77, [0, 4, 5, 1, 2, 7]),
  (11, [0, 1, 2, 4, 6, 7]),
  (76, [0, 5, 6, 1, 2, 7]),
  (1196, [1, 5, 4, 0, 6, 3]),
  (86, [1, 4, 0, 5, 3, 7]),
  (13, [0, 1, 3, 4, 6, 7]),
  (76, [1, 5, 6, 0, 3, 7]),
  (86, [0, 5, 4, 6, 1, 7]),
  (1196, [2, 5, 4, 0, 6, 3]),
  (86, [2, 4, 0, 5, 3, 7]),
  (13, [0, 2, 3, 4, 6, 7]),
  (76, [2, 5, 6, 0, 3, 7]),
  (86, [0, 5, 4, 6, 2, 7]),
  (13, [4, 5, 6, 0, 3, 7]),
  (1108, [3, 5, 4, 6, 1, 2]),
  (76, [3, 4, 5, 1, 2, 7]),
  (3, [3, 1, 2, 4, 6, 7]),
  (76, [3, 5, 6, 1, 2, 7]),
  (3, [5, 4, 6, 1, 2, 7]),
  (76, [5, 1, 3, 4, 6, 7]),
  (76, [5, 2, 3, 4, 6, 7])
]
theorem tagsOK256_6 : checkFootprintTags host256 6 tags256_6 = true := by decide +kernel
theorem tagLabelsOK256_6 : checkTagLabels models6 tags256_6 = true := by decide +kernel

theorem valueTagged256_0 : bTagged0 host256 tags256_4 tags256_5 tags256_6 = -10215113799052800000000000 := by decide +kernel
theorem valueTagged256_1 : bTagged1 host256 tags256_4 tags256_5 tags256_6 = 371840581632000000000000 := by decide +kernel
theorem valueTagged256_2 : bTagged2 host256 tags256_4 tags256_5 tags256_6 = 1779455432064000000000000 := by decide +kernel
theorem valueTagged256_3 : bTagged3 host256 tags256_4 tags256_5 tags256_6 = 0 := by decide +kernel
theorem valueTagged256_4 : bTagged4 host256 tags256_4 tags256_5 tags256_6 = 0 := by decide +kernel
theorem valueTagged256_5 : bTagged5 host256 tags256_4 tags256_5 tags256_6 = -2043438310178854075008000 := by decide +kernel
theorem valueTagged256_6 : bTagged6 host256 tags256_4 tags256_5 tags256_6 = -10188107668379513426716800 := by decide +kernel
theorem valueTagged256_7 : bTagged7 host256 tags256_4 tags256_5 tags256_6 = 1736508078724456694102400 := by decide +kernel
theorem valueTagged256_8 : bTagged8 host256 tags256_4 tags256_5 tags256_6 = -4995358353400983605409600 := by decide +kernel
theorem valueTagged256_9 : bTagged9 host256 tags256_4 tags256_5 tags256_6 = 0 := by decide +kernel
theorem valueTagged256_10 : bTagged10 host256 tags256_4 tags256_5 tags256_6 = 6298585163686355172192000 := by decide +kernel
theorem valueTagged256_11 : bTagged11 host256 tags256_4 tags256_5 tags256_6 = 0 := by decide +kernel
theorem valueTagged256_12 : bTagged12 host256 tags256_4 tags256_5 tags256_6 = 6860521826868855330777600 := by decide +kernel
theorem valueTagged256_13 : bTagged13 host256 tags256_4 tags256_5 tags256_6 = 0 := by decide +kernel
theorem valueTagged256_14 : bTagged14 host256 tags256_4 tags256_5 tags256_6 = 0 := by decide +kernel
theorem valueTagged256_15 : bTagged15 host256 tags256_4 tags256_5 tags256_6 = 3762881576956255111372800 := by decide +kernel
theorem valueTagged256_16 : bTagged16 host256 tags256_4 tags256_5 tags256_6 = 1177685696562757636320000 := by decide +kernel
theorem valueTagged256_17 : bTagged17 host256 tags256_4 tags256_5 tags256_6 = 219848334418209062213760 := by decide +kernel
theorem valueTagged256_18 : bTagged18 host256 tags256_4 tags256_5 tags256_6 = 2804584017335166804018240 := by decide +kernel
theorem valueTagged256_19 : bTagged19 host256 tags256_4 tags256_5 tags256_6 = 681216122010363406608960 := by decide +kernel
end Erdos23Certificate103R1H8Core
