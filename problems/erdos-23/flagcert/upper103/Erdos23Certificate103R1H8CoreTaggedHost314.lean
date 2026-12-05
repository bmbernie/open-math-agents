import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags314_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (30, [0, 4, 1, 2]),
  (11, [0, 1, 2, 5]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (11, [1, 0, 3, 4]),
  (13, [0, 1, 3, 5]),
  (3, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (13, [0, 1, 4, 5]),
  (3, [1, 0, 4, 6]),
  (3, [1, 0, 4, 7]),
  (13, [0, 5, 6, 1]),
  (3, [0, 1, 5, 7]),
  (12, [0, 6, 7, 1]),
  (11, [2, 0, 3, 4]),
  (13, [0, 2, 3, 5]),
  (3, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (13, [0, 2, 4, 5]),
  (3, [2, 0, 4, 6]),
  (3, [2, 0, 4, 7]),
  (13, [0, 5, 6, 2]),
  (3, [0, 2, 5, 7]),
  (12, [0, 6, 7, 2]),
  (1, [0, 5, 3, 4]),
  (0, [0, 3, 4, 6]),
  (0, [0, 3, 4, 7]),
  (3, [5, 0, 6, 3]),
  (1, [0, 5, 3, 7]),
  (1, [6, 7, 0, 3]),
  (3, [5, 0, 6, 4]),
  (1, [0, 5, 4, 7]),
  (1, [6, 7, 0, 4]),
  (13, [5, 6, 7, 0]),
  (30, [1, 2, 3, 4]),
  (3, [3, 1, 2, 5]),
  (3, [3, 1, 2, 6]),
  (3, [3, 1, 2, 7]),
  (3, [4, 1, 2, 5]),
  (3, [4, 1, 2, 6]),
  (3, [4, 1, 2, 7]),
  (1, [5, 6, 1, 2]),
  (0, [1, 2, 5, 7]),
  (1, [6, 7, 1, 2]),
  (3, [1, 3, 4, 5]),
  (3, [1, 3, 4, 6]),
  (3, [1, 3, 4, 7]),
  (12, [1, 5, 6, 3]),
  (1, [1, 3, 5, 7]),
  (12, [1, 6, 7, 3]),
  (12, [1, 5, 6, 4]),
  (1, [1, 4, 5, 7]),
  (12, [1, 6, 7, 4]),
  (3, [6, 5, 7, 1]),
  (3, [2, 3, 4, 5]),
  (3, [2, 3, 4, 6]),
  (3, [2, 3, 4, 7]),
  (12, [2, 5, 6, 3]),
  (1, [2, 3, 5, 7]),
  (12, [2, 6, 7, 3]),
  (12, [2, 5, 6, 4]),
  (1, [2, 4, 5, 7]),
  (12, [2, 6, 7, 4]),
  (3, [6, 5, 7, 2]),
  (1, [5, 6, 3, 4]),
  (0, [3, 4, 5, 7]),
  (1, [6, 7, 3, 4]),
  (3, [6, 5, 7, 3]),
  (3, [6, 5, 7, 4])
]
theorem tagsOK314_4 : checkFootprintTags host314 4 tags314_4 = true := by decide +kernel
theorem tagLabelsOK314_4 : checkTagLabels models4 tags314_4 = true := by decide +kernel

def tags314_5 : List (RootTag 8) := [
  (222, [1, 2, 0, 3, 4]),
  (94, [0, 3, 1, 2, 5]),
  (30, [0, 3, 1, 2, 6]),
  (30, [0, 3, 1, 2, 7]),
  (94, [0, 4, 1, 2, 5]),
  (30, [0, 4, 1, 2, 6]),
  (30, [0, 4, 1, 2, 7]),
  (77, [0, 5, 6, 1, 2]),
  (11, [0, 1, 2, 5, 7]),
  (76, [0, 6, 7, 1, 2]),
  (77, [1, 0, 5, 3, 4]),
  (11, [1, 0, 3, 4, 6]),
  (11, [1, 0, 3, 4, 7]),
  (86, [1, 5, 0, 6, 3]),
  (13, [0, 1, 3, 5, 7]),
  (76, [1, 6, 7, 0, 3]),
  (86, [1, 5, 0, 6, 4]),
  (13, [0, 1, 4, 5, 7]),
  (76, [1, 6, 7, 0, 4]),
  (86, [0, 6, 5, 7, 1]),
  (77, [2, 0, 5, 3, 4]),
  (11, [2, 0, 3, 4, 6]),
  (11, [2, 0, 3, 4, 7]),
  (86, [2, 5, 0, 6, 3]),
  (13, [0, 2, 3, 5, 7]),
  (76, [2, 6, 7, 0, 3]),
  (86, [2, 5, 0, 6, 4]),
  (13, [0, 2, 4, 5, 7]),
  (76, [2, 6, 7, 0, 4]),
  (86, [0, 6, 5, 7, 2]),
  (3, [5, 0, 6, 3, 4]),
  (1, [0, 5, 3, 4, 7]),
  (1, [6, 7, 0, 3, 4]),
  (13, [5, 6, 7, 0, 3]),
  (13, [5, 6, 7, 0, 4]),
  (30, [1, 2, 3, 4, 5]),
  (30, [1, 2, 3, 4, 6]),
  (30, [1, 2, 3, 4, 7]),
  (76, [3, 5, 6, 1, 2]),
  (3, [3, 1, 2, 5, 7]),
  (76, [3, 6, 7, 1, 2]),
  (76, [4, 5, 6, 1, 2]),
  (3, [4, 1, 2, 5, 7]),
  (76, [4, 6, 7, 1, 2]),
  (3, [6, 5, 7, 1, 2]),
  (76, [1, 5, 6, 3, 4]),
  (3, [1, 3, 4, 5, 7]),
  (76, [1, 6, 7, 3, 4]),
  (76, [6, 1, 3, 5, 7]),
  (76, [6, 1, 4, 5, 7]),
  (76, [2, 5, 6, 3, 4]),
  (3, [2, 3, 4, 5, 7]),
  (76, [2, 6, 7, 3, 4]),
  (76, [6, 2, 3, 5, 7]),
  (76, [6, 2, 4, 5, 7]),
  (3, [6, 5, 7, 3, 4])
]
theorem tagsOK314_5 : checkFootprintTags host314 5 tags314_5 = true := by decide +kernel
theorem tagLabelsOK314_5 : checkTagLabels models5 tags314_5 = true := by decide +kernel

def tags314_6 : List (RootTag 8) := [
  (3302, [1, 2, 0, 5, 3, 4]),
  (222, [1, 2, 0, 3, 4, 6]),
  (222, [1, 2, 0, 3, 4, 7]),
  (3298, [0, 3, 5, 6, 1, 2]),
  (94, [0, 3, 1, 2, 5, 7]),
  (3296, [0, 3, 6, 7, 1, 2]),
  (3298, [0, 4, 5, 6, 1, 2]),
  (94, [0, 4, 1, 2, 5, 7]),
  (3296, [0, 4, 6, 7, 1, 2]),
  (1110, [0, 6, 5, 7, 1, 2]),
  (1110, [1, 5, 0, 6, 3, 4]),
  (77, [1, 0, 5, 3, 4, 7]),
  (1100, [1, 6, 7, 0, 3, 4]),
  (1196, [1, 6, 5, 0, 7, 3]),
  (1196, [1, 6, 5, 0, 7, 4]),
  (1110, [2, 5, 0, 6, 3, 4]),
  (77, [2, 0, 5, 3, 4, 7]),
  (1100, [2, 6, 7, 0, 3, 4]),
  (1196, [2, 6, 5, 0, 7, 3]),
  (1196, [2, 6, 5, 0, 7, 4]),
  (13, [5, 6, 7, 0, 3, 4]),
  (3296, [1, 2, 5, 6, 3, 4]),
  (30, [1, 2, 3, 4, 5, 7]),
  (3296, [1, 2, 6, 7, 3, 4]),
  (1108, [3, 6, 5, 7, 1, 2]),
  (1108, [4, 6, 5, 7, 1, 2]),
  (1108, [1, 6, 5, 7, 3, 4]),
  (1108, [2, 6, 5, 7, 3, 4])
]
theorem tagsOK314_6 : checkFootprintTags host314 6 tags314_6 = true := by decide +kernel
theorem tagLabelsOK314_6 : checkTagLabels models6 tags314_6 = true := by decide +kernel

theorem valueTagged314_0 : bTagged0 host314 tags314_4 tags314_5 tags314_6 = -2044766644185600000000000 := by decide +kernel
theorem valueTagged314_1 : bTagged1 host314 tags314_4 tags314_5 tags314_6 = 0 := by decide +kernel
theorem valueTagged314_2 : bTagged2 host314 tags314_4 tags314_5 tags314_6 = -552212169600000000000000 := by decide +kernel
theorem valueTagged314_3 : bTagged3 host314 tags314_4 tags314_5 tags314_6 = -601076331173823294635520 := by decide +kernel
theorem valueTagged314_4 : bTagged4 host314 tags314_4 tags314_5 tags314_6 = 0 := by decide +kernel
theorem valueTagged314_5 : bTagged5 host314 tags314_4 tags314_5 tags314_6 = 0 := by decide +kernel
theorem valueTagged314_6 : bTagged6 host314 tags314_4 tags314_5 tags314_6 = -10349227610129776630118400 := by decide +kernel
theorem valueTagged314_7 : bTagged7 host314 tags314_4 tags314_5 tags314_6 = -5973112426573207834617600 := by decide +kernel
theorem valueTagged314_8 : bTagged8 host314 tags314_4 tags314_5 tags314_6 = 4127868454058844876201600 := by decide +kernel
theorem valueTagged314_9 : bTagged9 host314 tags314_4 tags314_5 tags314_6 = 0 := by decide +kernel
theorem valueTagged314_10 : bTagged10 host314 tags314_4 tags314_5 tags314_6 = -12249066741312085221196800 := by decide +kernel
theorem valueTagged314_11 : bTagged11 host314 tags314_4 tags314_5 tags314_6 = 0 := by decide +kernel
theorem valueTagged314_12 : bTagged12 host314 tags314_4 tags314_5 tags314_6 = 794638368618192687225600 := by decide +kernel
theorem valueTagged314_13 : bTagged13 host314 tags314_4 tags314_5 tags314_6 = 0 := by decide +kernel
theorem valueTagged314_14 : bTagged14 host314 tags314_4 tags314_5 tags314_6 = 0 := by decide +kernel
theorem valueTagged314_15 : bTagged15 host314 tags314_4 tags314_5 tags314_6 = -3044348968036923164995200 := by decide +kernel
theorem valueTagged314_16 : bTagged16 host314 tags314_4 tags314_5 tags314_6 = 4169326130584106475801600 := by decide +kernel
theorem valueTagged314_17 : bTagged17 host314 tags314_4 tags314_5 tags314_6 = 449840775924153623571840 := by decide +kernel
theorem valueTagged314_18 : bTagged18 host314 tags314_4 tags314_5 tags314_6 = -1505002766541054717903360 := by decide +kernel
theorem valueTagged314_19 : bTagged19 host314 tags314_4 tags314_5 tags314_6 = -506408605999257874815360 := by decide +kernel
end Erdos23Certificate103R1H8Core
