import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags167_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (30, [0, 5, 1, 2]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (13, [1, 3, 4, 0]),
  (11, [1, 0, 3, 5]),
  (13, [1, 3, 6, 0]),
  (3, [1, 0, 3, 7]),
  (3, [1, 0, 5, 4]),
  (1, [0, 1, 4, 6]),
  (1, [0, 1, 4, 7]),
  (3, [1, 0, 5, 6]),
  (3, [1, 0, 5, 7]),
  (1, [0, 1, 6, 7]),
  (13, [2, 4, 3, 0]),
  (3, [2, 0, 5, 3]),
  (12, [0, 3, 6, 2]),
  (1, [0, 2, 3, 7]),
  (11, [2, 0, 4, 5]),
  (3, [2, 0, 4, 6]),
  (3, [2, 0, 4, 7]),
  (3, [2, 0, 5, 6]),
  (3, [2, 0, 5, 7]),
  (1, [0, 2, 6, 7]),
  (1, [3, 4, 0, 5]),
  (3, [3, 4, 6, 0]),
  (1, [3, 4, 0, 7]),
  (1, [3, 6, 0, 5]),
  (0, [0, 3, 5, 7]),
  (1, [3, 6, 0, 7]),
  (0, [0, 4, 5, 6]),
  (0, [0, 4, 5, 7]),
  (0, [0, 4, 6, 7]),
  (0, [0, 5, 6, 7]),
  (13, [3, 4, 2, 1]),
  (13, [1, 5, 2, 3]),
  (3, [3, 1, 6, 2]),
  (1, [1, 3, 2, 7]),
  (13, [2, 5, 1, 4]),
  (1, [2, 4, 1, 6]),
  (1, [2, 4, 1, 7]),
  (3, [5, 1, 2, 6]),
  (3, [5, 1, 2, 7]),
  (0, [1, 2, 6, 7]),
  (13, [1, 3, 4, 5]),
  (11, [3, 1, 4, 6]),
  (3, [3, 1, 4, 7]),
  (13, [1, 3, 6, 5]),
  (3, [1, 3, 5, 7]),
  (3, [3, 1, 6, 7]),
  (1, [1, 5, 4, 6]),
  (1, [1, 5, 4, 7]),
  (0, [1, 4, 6, 7]),
  (1, [1, 5, 6, 7]),
  (13, [2, 4, 3, 5]),
  (13, [3, 4, 2, 6]),
  (3, [4, 2, 3, 7]),
  (12, [2, 3, 6, 5]),
  (1, [2, 5, 3, 7]),
  (1, [3, 6, 2, 7]),
  (3, [2, 4, 5, 6]),
  (3, [2, 4, 5, 7]),
  (1, [2, 4, 6, 7]),
  (1, [2, 5, 6, 7]),
  (3, [3, 4, 6, 5]),
  (1, [3, 4, 5, 7]),
  (3, [3, 4, 6, 7]),
  (1, [3, 6, 5, 7]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK167_4 : checkFootprintTags host167 4 tags167_4 = true := by decide +kernel
theorem tagLabelsOK167_4 : checkTagLabels models4 tags167_4 = true := by decide +kernel

def tags167_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (94, [1, 2, 0, 5, 3]),
  (86, [0, 3, 1, 6, 2]),
  (13, [0, 1, 3, 2, 7]),
  (94, [2, 1, 0, 5, 4]),
  (13, [0, 2, 4, 1, 6]),
  (13, [0, 2, 4, 1, 7]),
  (30, [0, 5, 1, 2, 6]),
  (30, [0, 5, 1, 2, 7]),
  (3, [0, 1, 2, 6, 7]),
  (77, [1, 3, 4, 0, 5]),
  (77, [3, 1, 0, 4, 6]),
  (13, [1, 3, 4, 0, 7]),
  (77, [1, 3, 6, 0, 5]),
  (11, [1, 0, 3, 5, 7]),
  (13, [1, 3, 6, 0, 7]),
  (3, [1, 0, 5, 4, 6]),
  (3, [1, 0, 5, 4, 7]),
  (1, [0, 1, 4, 6, 7]),
  (3, [1, 0, 5, 6, 7]),
  (77, [2, 4, 3, 0, 5]),
  (86, [2, 3, 4, 6, 0]),
  (13, [2, 4, 3, 0, 7]),
  (76, [2, 3, 6, 0, 5]),
  (3, [2, 0, 5, 3, 7]),
  (12, [0, 3, 6, 2, 7]),
  (11, [2, 0, 4, 5, 6]),
  (11, [2, 0, 4, 5, 7]),
  (3, [2, 0, 4, 6, 7]),
  (3, [2, 0, 5, 6, 7]),
  (3, [3, 4, 6, 0, 5]),
  (1, [3, 4, 0, 5, 7]),
  (3, [3, 4, 6, 0, 7]),
  (1, [3, 6, 0, 5, 7]),
  (0, [0, 4, 5, 6, 7]),
  (236, [1, 2, 4, 3, 5]),
  (77, [3, 4, 2, 1, 6]),
  (13, [3, 4, 2, 1, 7]),
  (86, [3, 5, 1, 2, 6]),
  (13, [1, 5, 2, 3, 7]),
  (3, [3, 1, 6, 2, 7]),
  (13, [2, 5, 1, 4, 6]),
  (13, [2, 5, 1, 4, 7]),
  (1, [2, 4, 1, 6, 7]),
  (3, [5, 1, 2, 6, 7]),
  (77, [3, 1, 5, 4, 6]),
  (13, [1, 3, 4, 5, 7]),
  (11, [3, 1, 4, 6, 7]),
  (13, [1, 3, 6, 5, 7]),
  (1, [1, 5, 4, 6, 7]),
  (86, [2, 3, 4, 6, 5]),
  (13, [2, 4, 3, 5, 7]),
  (13, [3, 4, 2, 6, 7]),
  (12, [2, 3, 6, 5, 7]),
  (3, [2, 4, 5, 6, 7]),
  (3, [3, 4, 6, 5, 7])
]
theorem tagsOK167_5 : checkFootprintTags host167 5 tags167_5 = true := by decide +kernel
theorem tagLabelsOK167_5 : checkTagLabels models5 tags167_5 = true := by decide +kernel

def tags167_6 : List (RootTag 8) := [
  (3308, [1, 2, 4, 3, 0, 5]),
  (1260, [3, 0, 2, 4, 1, 6]),
  (236, [0, 3, 4, 2, 1, 7]),
  (3298, [1, 2, 3, 6, 0, 5]),
  (94, [1, 2, 0, 5, 3, 7]),
  (86, [0, 3, 1, 6, 2, 7]),
  (94, [2, 1, 0, 5, 4, 6]),
  (94, [2, 1, 0, 5, 4, 7]),
  (13, [0, 2, 4, 1, 6, 7]),
  (30, [0, 5, 1, 2, 6, 7]),
  (1109, [1, 3, 4, 6, 0, 5]),
  (77, [1, 3, 4, 0, 5, 7]),
  (77, [3, 1, 0, 4, 6, 7]),
  (77, [1, 3, 6, 0, 5, 7]),
  (3, [1, 0, 5, 4, 6, 7]),
  (1110, [2, 3, 4, 6, 0, 5]),
  (77, [2, 4, 3, 0, 5, 7]),
  (86, [2, 3, 4, 6, 0, 7]),
  (76, [2, 3, 6, 0, 5, 7]),
  (11, [2, 0, 4, 5, 6, 7]),
  (3, [3, 4, 6, 0, 5, 7]),
  (1260, [3, 2, 5, 1, 4, 6]),
  (236, [1, 2, 4, 3, 5, 7]),
  (77, [3, 4, 2, 1, 6, 7]),
  (86, [3, 5, 1, 2, 6, 7]),
  (13, [2, 5, 1, 4, 6, 7]),
  (77, [3, 1, 5, 4, 6, 7]),
  (86, [2, 3, 4, 6, 5, 7])
]
theorem tagsOK167_6 : checkFootprintTags host167 6 tags167_6 = true := by decide +kernel
theorem tagLabelsOK167_6 : checkTagLabels models6 tags167_6 = true := by decide +kernel

theorem valueTagged167_0 : bTagged0 host167 tags167_4 tags167_5 tags167_6 = -4881816026035200000000000 := by decide +kernel
theorem valueTagged167_1 : bTagged1 host167 tags167_4 tags167_5 tags167_6 = -46205042688000000000000 := by decide +kernel
theorem valueTagged167_2 : bTagged2 host167 tags167_4 tags167_5 tags167_6 = 305316518208000000000000 := by decide +kernel
theorem valueTagged167_3 : bTagged3 host167 tags167_4 tags167_5 tags167_6 = 0 := by decide +kernel
theorem valueTagged167_4 : bTagged4 host167 tags167_4 tags167_5 tags167_6 = 0 := by decide +kernel
theorem valueTagged167_5 : bTagged5 host167 tags167_4 tags167_5 tags167_6 = 2451841087521256236000000 := by decide +kernel
theorem valueTagged167_6 : bTagged6 host167 tags167_4 tags167_5 tags167_6 = -16423670303748056622729600 := by decide +kernel
theorem valueTagged167_7 : bTagged7 host167 tags167_4 tags167_5 tags167_6 = 12699815498848699414560000 := by decide +kernel
theorem valueTagged167_8 : bTagged8 host167 tags167_4 tags167_5 tags167_6 = -1033915577721956066174400 := by decide +kernel
theorem valueTagged167_9 : bTagged9 host167 tags167_4 tags167_5 tags167_6 = 0 := by decide +kernel
theorem valueTagged167_10 : bTagged10 host167 tags167_4 tags167_5 tags167_6 = 0 := by decide +kernel
theorem valueTagged167_11 : bTagged11 host167 tags167_4 tags167_5 tags167_6 = 3410298976023913259370240 := by decide +kernel
theorem valueTagged167_12 : bTagged12 host167 tags167_4 tags167_5 tags167_6 = -2600454429477950151427200 := by decide +kernel
theorem valueTagged167_13 : bTagged13 host167 tags167_4 tags167_5 tags167_6 = 1165593441398055668006400 := by decide +kernel
theorem valueTagged167_14 : bTagged14 host167 tags167_4 tags167_5 tags167_6 = 0 := by decide +kernel
theorem valueTagged167_15 : bTagged15 host167 tags167_4 tags167_5 tags167_6 = 2737616218480390745779200 := by decide +kernel
theorem valueTagged167_16 : bTagged16 host167 tags167_4 tags167_5 tags167_6 = -133438401666382183257600 := by decide +kernel
theorem valueTagged167_17 : bTagged17 host167 tags167_4 tags167_5 tags167_6 = 1288010512844535707698560 := by decide +kernel
theorem valueTagged167_18 : bTagged18 host167 tags167_4 tags167_5 tags167_6 = 15614201178214401842880 := by decide +kernel
theorem valueTagged167_19 : bTagged19 host167 tags167_4 tags167_5 tags167_6 = 987150399290640096109440 := by decide +kernel
end Erdos23Certificate103R1H8Core
