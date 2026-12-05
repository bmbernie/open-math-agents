import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags243_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (13, [0, 1, 5, 2]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (13, [0, 1, 3, 4]),
  (11, [1, 0, 3, 5]),
  (3, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (13, [0, 1, 5, 4]),
  (13, [0, 4, 6, 1]),
  (3, [0, 1, 4, 7]),
  (3, [1, 0, 5, 6]),
  (3, [1, 0, 5, 7]),
  (1, [0, 1, 6, 7]),
  (13, [0, 2, 3, 4]),
  (3, [2, 0, 3, 5]),
  (3, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (3, [0, 2, 4, 5]),
  (13, [0, 4, 6, 2]),
  (3, [0, 2, 4, 7]),
  (1, [0, 2, 5, 6]),
  (1, [0, 2, 5, 7]),
  (1, [0, 2, 6, 7]),
  (1, [0, 4, 3, 5]),
  (3, [4, 0, 6, 3]),
  (1, [0, 4, 3, 7]),
  (0, [0, 3, 5, 6]),
  (0, [0, 3, 5, 7]),
  (0, [0, 3, 6, 7]),
  (3, [4, 0, 6, 5]),
  (1, [0, 4, 5, 7]),
  (3, [4, 0, 6, 7]),
  (0, [0, 5, 6, 7]),
  (3, [3, 1, 2, 4]),
  (13, [1, 3, 2, 5]),
  (3, [3, 1, 2, 6]),
  (3, [3, 1, 2, 7]),
  (1, [1, 5, 2, 4]),
  (1, [4, 6, 1, 2]),
  (0, [1, 2, 4, 7]),
  (1, [1, 5, 2, 6]),
  (1, [1, 5, 2, 7]),
  (0, [1, 2, 6, 7]),
  (3, [1, 3, 5, 4]),
  (12, [1, 4, 6, 3]),
  (1, [1, 3, 4, 7]),
  (3, [1, 3, 5, 6]),
  (3, [1, 3, 5, 7]),
  (1, [1, 3, 6, 7]),
  (12, [1, 4, 6, 5]),
  (1, [1, 5, 4, 7]),
  (1, [4, 6, 1, 7]),
  (1, [1, 5, 6, 7]),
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
theorem tagsOK243_4 : checkFootprintTags host243 4 tags243_4 = true := by decide +kernel
theorem tagLabelsOK243_4 : checkTagLabels models4 tags243_4 = true := by decide +kernel

def tags243_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [1, 2, 0, 3, 5]),
  (30, [0, 3, 1, 2, 6]),
  (30, [0, 3, 1, 2, 7]),
  (77, [0, 1, 5, 2, 4]),
  (77, [0, 4, 6, 1, 2]),
  (11, [0, 1, 2, 4, 7]),
  (13, [0, 1, 5, 2, 6]),
  (13, [0, 1, 5, 2, 7]),
  (3, [0, 1, 2, 6, 7]),
  (77, [1, 0, 4, 3, 5]),
  (86, [1, 4, 0, 6, 3]),
  (13, [0, 1, 3, 4, 7]),
  (11, [1, 0, 3, 5, 6]),
  (11, [1, 0, 3, 5, 7]),
  (3, [1, 0, 3, 6, 7]),
  (86, [1, 4, 0, 6, 5]),
  (13, [0, 1, 5, 4, 7]),
  (13, [0, 4, 6, 1, 7]),
  (3, [1, 0, 5, 6, 7]),
  (13, [0, 2, 3, 4, 5]),
  (86, [2, 4, 0, 6, 3]),
  (13, [0, 2, 3, 4, 7]),
  (3, [2, 0, 3, 5, 6]),
  (3, [2, 0, 3, 5, 7]),
  (3, [2, 0, 3, 6, 7]),
  (13, [0, 4, 6, 2, 5]),
  (3, [0, 2, 4, 5, 7]),
  (13, [0, 4, 6, 2, 7]),
  (1, [0, 2, 5, 6, 7]),
  (3, [4, 0, 6, 3, 5]),
  (1, [0, 4, 3, 5, 7]),
  (3, [4, 0, 6, 3, 7]),
  (0, [0, 3, 5, 6, 7]),
  (3, [4, 0, 6, 5, 7]),
  (13, [1, 3, 2, 5, 4]),
  (76, [3, 4, 6, 1, 2]),
  (3, [3, 1, 2, 4, 7]),
  (13, [1, 3, 2, 5, 6]),
  (13, [1, 3, 2, 5, 7]),
  (3, [3, 1, 2, 6, 7]),
  (12, [1, 4, 6, 5, 2]),
  (1, [1, 5, 2, 4, 7]),
  (1, [4, 6, 1, 2, 7]),
  (1, [1, 5, 2, 6, 7]),
  (76, [1, 4, 6, 3, 5]),
  (3, [1, 3, 5, 4, 7]),
  (12, [1, 4, 6, 3, 7]),
  (3, [1, 3, 5, 6, 7]),
  (12, [1, 4, 6, 5, 7]),
  (12, [2, 4, 6, 3, 5]),
  (1, [2, 3, 4, 5, 7]),
  (12, [2, 4, 6, 3, 7]),
  (1, [2, 3, 5, 6, 7]),
  (1, [4, 6, 2, 5, 7]),
  (1, [4, 6, 3, 5, 7])
]
theorem tagsOK243_5 : checkFootprintTags host243 5 tags243_5 = true := by decide +kernel
theorem tagLabelsOK243_5 : checkTagLabels models5 tags243_5 = true := by decide +kernel

def tags243_6 : List (RootTag 8) := [
  (1197, [0, 1, 3, 2, 5, 4]),
  (3298, [0, 3, 4, 6, 1, 2]),
  (94, [0, 3, 1, 2, 4, 7]),
  (94, [1, 2, 0, 3, 5, 6]),
  (94, [1, 2, 0, 3, 5, 7]),
  (30, [0, 3, 1, 2, 6, 7]),
  (1187, [0, 1, 4, 6, 5, 2]),
  (77, [0, 1, 5, 2, 4, 7]),
  (77, [0, 4, 6, 1, 2, 7]),
  (13, [0, 1, 5, 2, 6, 7]),
  (1110, [1, 4, 0, 6, 3, 5]),
  (77, [1, 0, 4, 3, 5, 7]),
  (86, [1, 4, 0, 6, 3, 7]),
  (11, [1, 0, 3, 5, 6, 7]),
  (86, [1, 4, 0, 6, 5, 7]),
  (86, [2, 4, 0, 6, 3, 5]),
  (13, [0, 2, 3, 4, 5, 7]),
  (86, [2, 4, 0, 6, 3, 7]),
  (3, [2, 0, 3, 5, 6, 7]),
  (13, [0, 4, 6, 2, 5, 7]),
  (3, [4, 0, 6, 3, 5, 7]),
  (1185, [1, 3, 4, 6, 2, 5]),
  (13, [1, 3, 2, 5, 4, 7]),
  (76, [3, 4, 6, 1, 2, 7]),
  (13, [1, 3, 2, 5, 6, 7]),
  (12, [1, 4, 6, 5, 2, 7]),
  (76, [1, 4, 6, 3, 5, 7]),
  (12, [2, 4, 6, 3, 5, 7])
]
theorem tagsOK243_6 : checkFootprintTags host243 6 tags243_6 = true := by decide +kernel
theorem tagLabelsOK243_6 : checkTagLabels models6 tags243_6 = true := by decide +kernel

theorem valueTagged243_0 : bTagged0 host243 tags243_4 tags243_5 tags243_6 = -9017128712102400000000000 := by decide +kernel
theorem valueTagged243_1 : bTagged1 host243 tags243_4 tags243_5 tags243_6 = 371840581632000000000000 := by decide +kernel
theorem valueTagged243_2 : bTagged2 host243 tags243_4 tags243_5 tags243_6 = 442274153760000000000000 := by decide +kernel
theorem valueTagged243_3 : bTagged3 host243 tags243_4 tags243_5 tags243_6 = 0 := by decide +kernel
theorem valueTagged243_4 : bTagged4 host243 tags243_4 tags243_5 tags243_6 = 0 := by decide +kernel
theorem valueTagged243_5 : bTagged5 host243 tags243_4 tags243_5 tags243_6 = -1477969558713859089427200 := by decide +kernel
theorem valueTagged243_6 : bTagged6 host243 tags243_4 tags243_5 tags243_6 = -5647744577187068858352000 := by decide +kernel
theorem valueTagged243_7 : bTagged7 host243 tags243_4 tags243_5 tags243_6 = 4676142011862374186889600 := by decide +kernel
theorem valueTagged243_8 : bTagged8 host243 tags243_4 tags243_5 tags243_6 = 0 := by decide +kernel
theorem valueTagged243_9 : bTagged9 host243 tags243_4 tags243_5 tags243_6 = -7195826790568478116094400 := by decide +kernel
theorem valueTagged243_10 : bTagged10 host243 tags243_4 tags243_5 tags243_6 = 0 := by decide +kernel
theorem valueTagged243_11 : bTagged11 host243 tags243_4 tags243_5 tags243_6 = -463735820539639484467200 := by decide +kernel
theorem valueTagged243_12 : bTagged12 host243 tags243_4 tags243_5 tags243_6 = 2329232393851010106912000 := by decide +kernel
theorem valueTagged243_13 : bTagged13 host243 tags243_4 tags243_5 tags243_6 = 0 := by decide +kernel
theorem valueTagged243_14 : bTagged14 host243 tags243_4 tags243_5 tags243_6 = 0 := by decide +kernel
theorem valueTagged243_15 : bTagged15 host243 tags243_4 tags243_5 tags243_6 = 12651484090605409235563200 := by decide +kernel
theorem valueTagged243_16 : bTagged16 host243 tags243_4 tags243_5 tags243_6 = 17771536493427715257600 := by decide +kernel
theorem valueTagged243_17 : bTagged17 host243 tags243_4 tags243_5 tags243_6 = 289636095528279055236480 := by decide +kernel
theorem valueTagged243_18 : bTagged18 host243 tags243_4 tags243_5 tags243_6 = 1349772088580129587984800 := by decide +kernel
theorem valueTagged243_19 : bTagged19 host243 tags243_4 tags243_5 tags243_6 = 1616010060185317673011200 := by decide +kernel
end Erdos23Certificate103R1H8Core
