import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags227_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (11, [0, 1, 2, 5]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (13, [0, 1, 3, 4]),
  (13, [0, 1, 3, 5]),
  (3, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (11, [0, 1, 4, 5]),
  (13, [0, 4, 6, 1]),
  (3, [0, 1, 4, 7]),
  (3, [0, 1, 5, 6]),
  (3, [0, 1, 5, 7]),
  (1, [0, 1, 6, 7]),
  (13, [0, 2, 3, 4]),
  (13, [0, 2, 3, 5]),
  (3, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (11, [0, 2, 4, 5]),
  (13, [0, 4, 6, 2]),
  (3, [0, 2, 4, 7]),
  (3, [0, 2, 5, 6]),
  (3, [0, 2, 5, 7]),
  (1, [0, 2, 6, 7]),
  (3, [0, 4, 5, 3]),
  (3, [4, 0, 6, 3]),
  (1, [0, 4, 3, 7]),
  (1, [0, 5, 3, 6]),
  (1, [0, 5, 3, 7]),
  (0, [0, 3, 6, 7]),
  (13, [0, 4, 6, 5]),
  (3, [0, 4, 5, 7]),
  (3, [4, 0, 6, 7]),
  (1, [0, 5, 6, 7]),
  (3, [3, 1, 2, 4]),
  (3, [3, 1, 2, 5]),
  (3, [3, 1, 2, 6]),
  (3, [3, 1, 2, 7]),
  (0, [1, 2, 4, 5]),
  (1, [4, 6, 1, 2]),
  (0, [1, 2, 4, 7]),
  (0, [1, 2, 5, 6]),
  (0, [1, 2, 5, 7]),
  (0, [1, 2, 6, 7]),
  (1, [1, 3, 4, 5]),
  (12, [1, 4, 6, 3]),
  (1, [1, 3, 4, 7]),
  (1, [1, 3, 5, 6]),
  (1, [1, 3, 5, 7]),
  (1, [1, 3, 6, 7]),
  (1, [4, 6, 1, 5]),
  (0, [1, 4, 5, 7]),
  (1, [4, 6, 1, 7]),
  (0, [1, 5, 6, 7]),
  (1, [2, 3, 4, 5]),
  (12, [2, 4, 6, 3]),
  (1, [2, 3, 4, 7]),
  (1, [2, 3, 5, 6]),
  (1, [2, 3, 5, 7]),
  (1, [2, 3, 6, 7]),
  (1, [4, 6, 2, 5]),
  (0, [2, 4, 5, 7]),
  (1, [4, 6, 2, 7]),
  (0, [2, 5, 6, 7]),
  (1, [4, 6, 3, 5]),
  (0, [3, 4, 5, 7]),
  (1, [4, 6, 3, 7]),
  (0, [3, 5, 6, 7]),
  (1, [4, 6, 5, 7])
]
theorem tagsOK227_4 : checkFootprintTags host227 4 tags227_4 = true := by decide +kernel
theorem tagLabelsOK227_4 : checkTagLabels models4 tags227_4 = true := by decide +kernel

def tags227_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [0, 3, 1, 2, 5]),
  (30, [0, 3, 1, 2, 6]),
  (30, [0, 3, 1, 2, 7]),
  (75, [0, 1, 2, 4, 5]),
  (77, [0, 4, 6, 1, 2]),
  (11, [0, 1, 2, 4, 7]),
  (11, [0, 1, 2, 5, 6]),
  (11, [0, 1, 2, 5, 7]),
  (3, [0, 1, 2, 6, 7]),
  (77, [0, 1, 3, 4, 5]),
  (86, [1, 4, 0, 6, 3]),
  (13, [0, 1, 3, 4, 7]),
  (13, [0, 1, 3, 5, 6]),
  (13, [0, 1, 3, 5, 7]),
  (3, [1, 0, 3, 6, 7]),
  (77, [0, 4, 6, 1, 5]),
  (11, [0, 1, 4, 5, 7]),
  (13, [0, 4, 6, 1, 7]),
  (3, [0, 1, 5, 6, 7]),
  (77, [0, 2, 3, 4, 5]),
  (86, [2, 4, 0, 6, 3]),
  (13, [0, 2, 3, 4, 7]),
  (13, [0, 2, 3, 5, 6]),
  (13, [0, 2, 3, 5, 7]),
  (3, [2, 0, 3, 6, 7]),
  (77, [0, 4, 6, 2, 5]),
  (11, [0, 2, 4, 5, 7]),
  (13, [0, 4, 6, 2, 7]),
  (3, [0, 2, 5, 6, 7]),
  (13, [0, 4, 6, 5, 3]),
  (3, [0, 4, 5, 3, 7]),
  (3, [4, 0, 6, 3, 7]),
  (1, [0, 5, 3, 6, 7]),
  (13, [0, 4, 6, 5, 7]),
  (3, [3, 1, 2, 4, 5]),
  (76, [3, 4, 6, 1, 2]),
  (3, [3, 1, 2, 4, 7]),
  (3, [3, 1, 2, 5, 6]),
  (3, [3, 1, 2, 5, 7]),
  (3, [3, 1, 2, 6, 7]),
  (1, [4, 6, 1, 2, 5]),
  (0, [1, 2, 4, 5, 7]),
  (1, [4, 6, 1, 2, 7]),
  (0, [1, 2, 5, 6, 7]),
  (12, [1, 4, 6, 3, 5]),
  (1, [1, 3, 4, 5, 7]),
  (12, [1, 4, 6, 3, 7]),
  (1, [1, 3, 5, 6, 7]),
  (1, [4, 6, 1, 5, 7]),
  (12, [2, 4, 6, 3, 5]),
  (1, [2, 3, 4, 5, 7]),
  (12, [2, 4, 6, 3, 7]),
  (1, [2, 3, 5, 6, 7]),
  (1, [4, 6, 2, 5, 7]),
  (1, [4, 6, 3, 5, 7])
]
theorem tagsOK227_5 : checkFootprintTags host227 5 tags227_5 = true := by decide +kernel
theorem tagLabelsOK227_5 : checkTagLabels models5 tags227_5 = true := by decide +kernel

def tags227_6 : List (RootTag 8) := [
  (1118, [0, 3, 1, 2, 4, 5]),
  (3298, [0, 3, 4, 6, 1, 2]),
  (94, [0, 3, 1, 2, 4, 7]),
  (94, [0, 3, 1, 2, 5, 6]),
  (94, [0, 3, 1, 2, 5, 7]),
  (30, [0, 3, 1, 2, 6, 7]),
  (1101, [0, 4, 6, 1, 2, 5]),
  (75, [0, 1, 2, 4, 5, 7]),
  (77, [0, 4, 6, 1, 2, 7]),
  (11, [0, 1, 2, 5, 6, 7]),
  (1187, [0, 1, 4, 6, 3, 5]),
  (77, [0, 1, 3, 4, 5, 7]),
  (86, [1, 4, 0, 6, 3, 7]),
  (13, [0, 1, 3, 5, 6, 7]),
  (77, [0, 4, 6, 1, 5, 7]),
  (1187, [0, 2, 4, 6, 3, 5]),
  (77, [0, 2, 3, 4, 5, 7]),
  (86, [2, 4, 0, 6, 3, 7]),
  (13, [0, 2, 3, 5, 6, 7]),
  (77, [0, 4, 6, 2, 5, 7]),
  (13, [0, 4, 6, 5, 3, 7]),
  (76, [3, 4, 6, 1, 2, 5]),
  (3, [3, 1, 2, 4, 5, 7]),
  (76, [3, 4, 6, 1, 2, 7]),
  (3, [3, 1, 2, 5, 6, 7]),
  (1, [4, 6, 1, 2, 5, 7]),
  (12, [1, 4, 6, 3, 5, 7]),
  (12, [2, 4, 6, 3, 5, 7])
]
theorem tagsOK227_6 : checkFootprintTags host227 6 tags227_6 = true := by decide +kernel
theorem tagLabelsOK227_6 : checkTagLabels models6 tags227_6 = true := by decide +kernel

theorem valueTagged227_0 : bTagged0 host227 tags227_4 tags227_5 tags227_6 = -6287230289779200000000000 := by decide +kernel
theorem valueTagged227_1 : bTagged1 host227 tags227_4 tags227_5 tags227_6 = 369640341504000000000000 := by decide +kernel
theorem valueTagged227_2 : bTagged2 host227 tags227_4 tags227_5 tags227_6 = 940977390048000000000000 := by decide +kernel
theorem valueTagged227_3 : bTagged3 host227 tags227_4 tags227_5 tags227_6 = 0 := by decide +kernel
theorem valueTagged227_4 : bTagged4 host227 tags227_4 tags227_5 tags227_6 = 0 := by decide +kernel
theorem valueTagged227_5 : bTagged5 host227 tags227_4 tags227_5 tags227_6 = -909891967579021583836800 := by decide +kernel
theorem valueTagged227_6 : bTagged6 host227 tags227_4 tags227_5 tags227_6 = -9462486263085164351606400 := by decide +kernel
theorem valueTagged227_7 : bTagged7 host227 tags227_4 tags227_5 tags227_6 = 3257282367769172671584000 := by decide +kernel
theorem valueTagged227_8 : bTagged8 host227 tags227_4 tags227_5 tags227_6 = 1199929564740356384601600 := by decide +kernel
theorem valueTagged227_9 : bTagged9 host227 tags227_4 tags227_5 tags227_6 = 1502769344430599506944000 := by decide +kernel
theorem valueTagged227_10 : bTagged10 host227 tags227_4 tags227_5 tags227_6 = 0 := by decide +kernel
theorem valueTagged227_11 : bTagged11 host227 tags227_4 tags227_5 tags227_6 = 0 := by decide +kernel
theorem valueTagged227_12 : bTagged12 host227 tags227_4 tags227_5 tags227_6 = -2219679015651022830192000 := by decide +kernel
theorem valueTagged227_13 : bTagged13 host227 tags227_4 tags227_5 tags227_6 = 0 := by decide +kernel
theorem valueTagged227_14 : bTagged14 host227 tags227_4 tags227_5 tags227_6 = -313583859786541217503200 := by decide +kernel
theorem valueTagged227_15 : bTagged15 host227 tags227_4 tags227_5 tags227_6 = 9977563271956761900028800 := by decide +kernel
theorem valueTagged227_16 : bTagged16 host227 tags227_4 tags227_5 tags227_6 = 0 := by decide +kernel
theorem valueTagged227_17 : bTagged17 host227 tags227_4 tags227_5 tags227_6 = -138446256266915512108800 := by decide +kernel
theorem valueTagged227_18 : bTagged18 host227 tags227_4 tags227_5 tags227_6 = 501673659580334318521920 := by decide +kernel
theorem valueTagged227_19 : bTagged19 host227 tags227_4 tags227_5 tags227_6 = 1523267749591663124032320 := by decide +kernel
end Erdos23Certificate103R1H8Core
