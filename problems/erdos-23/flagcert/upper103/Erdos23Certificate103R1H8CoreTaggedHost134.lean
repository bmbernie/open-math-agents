import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags134_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (11, [0, 1, 2, 5]),
  (13, [0, 1, 6, 2]),
  (11, [0, 1, 2, 7]),
  (13, [1, 3, 4, 0]),
  (13, [0, 1, 3, 5]),
  (11, [1, 0, 3, 6]),
  (13, [0, 1, 3, 7]),
  (3, [0, 1, 5, 4]),
  (3, [1, 0, 6, 4]),
  (3, [0, 1, 7, 4]),
  (30, [0, 6, 1, 5]),
  (11, [0, 1, 5, 7]),
  (13, [0, 1, 6, 7]),
  (13, [2, 4, 3, 0]),
  (3, [0, 2, 5, 3]),
  (1, [0, 2, 3, 6]),
  (3, [0, 2, 7, 3]),
  (13, [0, 2, 4, 5]),
  (3, [2, 0, 4, 6]),
  (13, [0, 2, 4, 7]),
  (13, [0, 5, 6, 2]),
  (11, [0, 2, 5, 7]),
  (3, [0, 2, 7, 6]),
  (12, [0, 3, 4, 5]),
  (1, [3, 4, 0, 6]),
  (12, [0, 3, 4, 7]),
  (3, [5, 0, 6, 3]),
  (3, [0, 5, 7, 3]),
  (1, [0, 7, 3, 6]),
  (3, [5, 0, 6, 4]),
  (3, [0, 5, 7, 4]),
  (1, [0, 7, 4, 6]),
  (13, [0, 5, 6, 7]),
  (13, [3, 4, 2, 1]),
  (1, [1, 3, 2, 5]),
  (3, [1, 3, 6, 2]),
  (1, [1, 3, 2, 7]),
  (1, [2, 4, 1, 5]),
  (12, [1, 2, 4, 6]),
  (1, [2, 4, 1, 7]),
  (3, [6, 1, 5, 2]),
  (0, [1, 2, 5, 7]),
  (1, [1, 6, 2, 7]),
  (3, [3, 1, 4, 5]),
  (13, [1, 3, 4, 6]),
  (3, [3, 1, 4, 7]),
  (13, [1, 6, 5, 3]),
  (1, [1, 3, 5, 7]),
  (3, [1, 3, 6, 7]),
  (3, [6, 1, 5, 4]),
  (0, [1, 4, 5, 7]),
  (1, [1, 6, 4, 7]),
  (3, [6, 1, 5, 7]),
  (3, [4, 2, 3, 5]),
  (3, [4, 2, 3, 6]),
  (3, [4, 2, 3, 7]),
  (1, [5, 6, 2, 3]),
  (0, [2, 3, 5, 7]),
  (0, [2, 3, 6, 7]),
  (12, [2, 5, 6, 4]),
  (1, [2, 4, 5, 7]),
  (1, [2, 4, 6, 7]),
  (1, [5, 6, 2, 7]),
  (12, [3, 5, 6, 4]),
  (1, [3, 4, 5, 7]),
  (1, [3, 4, 6, 7]),
  (1, [5, 6, 3, 7]),
  (1, [5, 6, 4, 7])
]
theorem tagsOK134_4 : checkFootprintTags host134 4 tags134_4 = true := by decide +kernel
theorem tagLabelsOK134_4 : checkTagLabels models4 tags134_4 = true := by decide +kernel

def tags134_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (77, [0, 1, 3, 2, 5]),
  (77, [1, 0, 2, 3, 6]),
  (77, [0, 1, 3, 2, 7]),
  (77, [0, 2, 4, 1, 5]),
  (86, [1, 2, 0, 4, 6]),
  (77, [0, 2, 4, 1, 7]),
  (94, [0, 6, 1, 5, 2]),
  (75, [0, 1, 2, 5, 7]),
  (77, [0, 1, 6, 2, 7]),
  (86, [0, 3, 1, 4, 5]),
  (77, [1, 3, 4, 0, 6]),
  (86, [0, 3, 1, 4, 7]),
  (94, [1, 5, 0, 6, 3]),
  (77, [0, 1, 3, 5, 7]),
  (77, [1, 0, 7, 3, 6]),
  (30, [0, 6, 1, 5, 4]),
  (11, [0, 1, 5, 7, 4]),
  (13, [0, 1, 6, 7, 4]),
  (94, [0, 6, 1, 5, 7]),
  (86, [0, 4, 2, 3, 5]),
  (13, [2, 4, 3, 0, 6]),
  (86, [0, 4, 2, 3, 7]),
  (13, [0, 5, 6, 2, 3]),
  (11, [0, 2, 5, 7, 3]),
  (3, [0, 2, 7, 3, 6]),
  (86, [2, 5, 0, 6, 4]),
  (77, [0, 2, 4, 5, 7]),
  (13, [0, 2, 4, 7, 6]),
  (77, [0, 5, 6, 2, 7]),
  (76, [5, 3, 4, 0, 6]),
  (76, [0, 3, 4, 5, 7]),
  (12, [0, 3, 4, 7, 6]),
  (13, [0, 5, 6, 7, 3]),
  (13, [0, 5, 6, 7, 4]),
  (13, [3, 4, 2, 1, 5]),
  (86, [1, 4, 3, 2, 6]),
  (13, [3, 4, 2, 1, 7]),
  (13, [1, 6, 5, 3, 2]),
  (1, [1, 3, 2, 5, 7]),
  (3, [1, 3, 6, 2, 7]),
  (76, [6, 2, 4, 1, 5]),
  (1, [2, 4, 1, 5, 7]),
  (12, [1, 2, 4, 6, 7]),
  (3, [6, 1, 5, 2, 7]),
  (86, [3, 6, 1, 5, 4]),
  (3, [3, 1, 4, 5, 7]),
  (13, [1, 3, 4, 6, 7]),
  (13, [1, 6, 5, 3, 7]),
  (3, [6, 1, 5, 4, 7]),
  (76, [4, 5, 6, 2, 3]),
  (3, [4, 2, 3, 5, 7]),
  (3, [4, 2, 3, 6, 7]),
  (1, [5, 6, 2, 3, 7]),
  (12, [2, 5, 6, 4, 7]),
  (12, [3, 5, 6, 4, 7])
]
theorem tagsOK134_5 : checkFootprintTags host134 5 tags134_5 = true := by decide +kernel
theorem tagLabelsOK134_5 : checkTagLabels models5 tags134_5 = true := by decide +kernel

def tags134_6 : List (RootTag 8) := [
  (1260, [0, 3, 4, 2, 1, 5]),
  (1260, [1, 2, 4, 3, 0, 6]),
  (1260, [0, 3, 4, 2, 1, 7]),
  (1197, [0, 1, 6, 5, 3, 2]),
  (1101, [0, 1, 3, 2, 5, 7]),
  (1109, [0, 1, 3, 6, 2, 7]),
  (3298, [0, 6, 2, 4, 1, 5]),
  (1101, [0, 2, 4, 1, 5, 7]),
  (1187, [0, 1, 2, 4, 6, 7]),
  (1118, [0, 6, 1, 5, 2, 7]),
  (3298, [1, 5, 3, 4, 0, 6]),
  (1110, [0, 3, 1, 4, 5, 7]),
  (1187, [1, 0, 3, 4, 7, 6]),
  (1197, [0, 1, 6, 5, 3, 7]),
  (94, [0, 6, 1, 5, 7, 4]),
  (1196, [4, 5, 0, 2, 6, 3]),
  (1110, [0, 4, 2, 3, 5, 7]),
  (86, [0, 4, 2, 3, 7, 6]),
  (77, [0, 5, 6, 2, 7, 3]),
  (1187, [0, 2, 5, 6, 4, 7]),
  (1185, [0, 5, 3, 4, 6, 7]),
  (1196, [4, 6, 1, 3, 5, 2]),
  (13, [3, 4, 2, 1, 5, 7]),
  (86, [1, 4, 3, 2, 6, 7]),
  (13, [1, 6, 5, 3, 2, 7]),
  (76, [6, 2, 4, 1, 5, 7]),
  (86, [3, 6, 1, 5, 4, 7]),
  (76, [4, 5, 6, 2, 3, 7])
]
theorem tagsOK134_6 : checkFootprintTags host134 6 tags134_6 = true := by decide +kernel
theorem tagLabelsOK134_6 : checkTagLabels models6 tags134_6 = true := by decide +kernel

theorem valueTagged134_0 : bTagged0 host134 tags134_4 tags134_5 tags134_6 = -741799827648000000000000 := by decide +kernel
theorem valueTagged134_1 : bTagged1 host134 tags134_4 tags134_5 tags134_6 = 0 := by decide +kernel
theorem valueTagged134_2 : bTagged2 host134 tags134_4 tags134_5 tags134_6 = 293737428768000000000000 := by decide +kernel
theorem valueTagged134_3 : bTagged3 host134 tags134_4 tags134_5 tags134_6 = 0 := by decide +kernel
theorem valueTagged134_4 : bTagged4 host134 tags134_4 tags134_5 tags134_6 = 0 := by decide +kernel
theorem valueTagged134_5 : bTagged5 host134 tags134_4 tags134_5 tags134_6 = 0 := by decide +kernel
theorem valueTagged134_6 : bTagged6 host134 tags134_4 tags134_5 tags134_6 = 3699741123875145311913600 := by decide +kernel
theorem valueTagged134_7 : bTagged7 host134 tags134_4 tags134_5 tags134_6 = -8368732087736670149126400 := by decide +kernel
theorem valueTagged134_8 : bTagged8 host134 tags134_4 tags134_5 tags134_6 = -5658897076421456491387200 := by decide +kernel
theorem valueTagged134_9 : bTagged9 host134 tags134_4 tags134_5 tags134_6 = 4204421130726815813438400 := by decide +kernel
theorem valueTagged134_10 : bTagged10 host134 tags134_4 tags134_5 tags134_6 = -6117252116195846579212800 := by decide +kernel
theorem valueTagged134_11 : bTagged11 host134 tags134_4 tags134_5 tags134_6 = 14983116135730073999308800 := by decide +kernel
theorem valueTagged134_12 : bTagged12 host134 tags134_4 tags134_5 tags134_6 = 1415894976699415924924800 := by decide +kernel
theorem valueTagged134_13 : bTagged13 host134 tags134_4 tags134_5 tags134_6 = 0 := by decide +kernel
theorem valueTagged134_14 : bTagged14 host134 tags134_4 tags134_5 tags134_6 = 0 := by decide +kernel
theorem valueTagged134_15 : bTagged15 host134 tags134_4 tags134_5 tags134_6 = 0 := by decide +kernel
theorem valueTagged134_16 : bTagged16 host134 tags134_4 tags134_5 tags134_6 = -1310856285375281102054400 := by decide +kernel
theorem valueTagged134_17 : bTagged17 host134 tags134_4 tags134_5 tags134_6 = -909601924083807242869440 := by decide +kernel
theorem valueTagged134_18 : bTagged18 host134 tags134_4 tags134_5 tags134_6 = 464539088271688031502720 := by decide +kernel
theorem valueTagged134_19 : bTagged19 host134 tags134_4 tags134_5 tags134_6 = -2012556854640356270141760 := by decide +kernel
end Erdos23Certificate103R1H8Core
