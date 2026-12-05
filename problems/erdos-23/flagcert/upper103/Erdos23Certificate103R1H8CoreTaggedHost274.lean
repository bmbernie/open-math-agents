import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags274_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (13, [0, 1, 5, 2]),
  (30, [0, 6, 1, 2]),
  (3, [0, 1, 2, 7]),
  (13, [0, 1, 3, 4]),
  (11, [1, 0, 3, 5]),
  (11, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (30, [0, 5, 1, 4]),
  (13, [0, 1, 6, 4]),
  (3, [0, 1, 4, 7]),
  (11, [1, 0, 5, 6]),
  (3, [1, 0, 5, 7]),
  (3, [1, 0, 6, 7]),
  (13, [0, 2, 3, 4]),
  (3, [2, 0, 3, 5]),
  (11, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (13, [0, 4, 5, 2]),
  (13, [0, 2, 6, 4]),
  (3, [0, 2, 4, 7]),
  (3, [2, 0, 6, 5]),
  (1, [0, 2, 5, 7]),
  (3, [2, 0, 6, 7]),
  (3, [4, 0, 5, 3]),
  (1, [0, 4, 3, 6]),
  (1, [0, 4, 3, 7]),
  (0, [0, 3, 5, 6]),
  (0, [0, 3, 5, 7]),
  (0, [0, 3, 6, 7]),
  (3, [4, 0, 5, 6]),
  (3, [4, 0, 5, 7]),
  (1, [0, 4, 6, 7]),
  (0, [0, 5, 6, 7]),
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
theorem tagsOK274_4 : checkFootprintTags host274 4 tags274_4 = true := by decide +kernel
theorem tagLabelsOK274_4 : checkTagLabels models4 tags274_4 = true := by decide +kernel

def tags274_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [1, 2, 0, 3, 5]),
  (222, [1, 2, 0, 3, 6]),
  (30, [0, 3, 1, 2, 7]),
  (94, [0, 5, 1, 4, 2]),
  (94, [0, 6, 1, 2, 4]),
  (11, [0, 1, 2, 4, 7]),
  (94, [1, 2, 0, 6, 5]),
  (13, [0, 1, 5, 2, 7]),
  (30, [0, 6, 1, 2, 7]),
  (94, [1, 4, 0, 5, 3]),
  (77, [1, 0, 4, 3, 6]),
  (13, [0, 1, 3, 4, 7]),
  (75, [1, 0, 3, 5, 6]),
  (11, [1, 0, 3, 5, 7]),
  (11, [1, 0, 3, 6, 7]),
  (94, [1, 4, 0, 5, 6]),
  (30, [0, 5, 1, 4, 7]),
  (13, [0, 1, 6, 4, 7]),
  (11, [1, 0, 5, 6, 7]),
  (86, [2, 4, 0, 5, 3]),
  (77, [2, 0, 4, 3, 6]),
  (13, [0, 2, 3, 4, 7]),
  (11, [2, 0, 3, 6, 5]),
  (3, [2, 0, 3, 5, 7]),
  (11, [2, 0, 3, 6, 7]),
  (86, [2, 4, 0, 5, 6]),
  (13, [0, 4, 5, 2, 7]),
  (13, [0, 2, 6, 4, 7]),
  (3, [2, 0, 6, 5, 7]),
  (3, [4, 0, 5, 3, 6]),
  (3, [4, 0, 5, 3, 7]),
  (1, [0, 4, 3, 6, 7]),
  (0, [0, 3, 5, 6, 7]),
  (3, [4, 0, 5, 6, 7]),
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
theorem tagsOK274_5 : checkFootprintTags host274 5 tags274_5 = true := by decide +kernel
theorem tagLabelsOK274_5 : checkTagLabels models5 tags274_5 = true := by decide +kernel

def tags274_6 : List (RootTag 8) := [
  (3448, [0, 3, 5, 1, 4, 2]),
  (3302, [1, 2, 0, 4, 3, 6]),
  (94, [0, 3, 1, 2, 4, 7]),
  (1246, [1, 2, 0, 3, 6, 5]),
  (94, [1, 2, 0, 3, 5, 7]),
  (222, [1, 2, 0, 3, 6, 7]),
  (3448, [0, 5, 6, 1, 2, 4]),
  (94, [0, 5, 1, 4, 2, 7]),
  (94, [0, 6, 1, 2, 4, 7]),
  (94, [1, 2, 0, 6, 5, 7]),
  (1118, [1, 4, 0, 5, 3, 6]),
  (94, [1, 4, 0, 5, 3, 7]),
  (77, [1, 0, 4, 3, 6, 7]),
  (75, [1, 0, 3, 5, 6, 7]),
  (94, [1, 4, 0, 5, 6, 7]),
  (1110, [2, 4, 0, 5, 3, 6]),
  (86, [2, 4, 0, 5, 3, 7]),
  (77, [2, 0, 4, 3, 6, 7]),
  (11, [2, 0, 3, 6, 5, 7]),
  (86, [2, 4, 0, 5, 6, 7]),
  (3, [4, 0, 5, 3, 6, 7]),
  (3298, [1, 2, 5, 4, 3, 6]),
  (86, [3, 5, 1, 4, 2, 7]),
  (30, [1, 2, 3, 6, 4, 7]),
  (94, [1, 2, 3, 6, 5, 7]),
  (86, [5, 6, 1, 2, 4, 7]),
  (77, [1, 5, 4, 3, 6, 7]),
  (76, [2, 4, 5, 3, 6, 7])
]
theorem tagsOK274_6 : checkFootprintTags host274 6 tags274_6 = true := by decide +kernel
theorem tagLabelsOK274_6 : checkTagLabels models6 tags274_6 = true := by decide +kernel

theorem valueTagged274_0 : bTagged0 host274 tags274_4 tags274_5 tags274_6 = 5306042437056000000000000 := by decide +kernel
theorem valueTagged274_1 : bTagged1 host274 tags274_4 tags274_5 tags274_6 = 283830976512000000000000 := by decide +kernel
theorem valueTagged274_2 : bTagged2 host274 tags274_4 tags274_5 tags274_6 = 866830254240000000000000 := by decide +kernel
theorem valueTagged274_3 : bTagged3 host274 tags274_4 tags274_5 tags274_6 = 467524291789172091342240 := by decide +kernel
theorem valueTagged274_4 : bTagged4 host274 tags274_4 tags274_5 tags274_6 = 0 := by decide +kernel
theorem valueTagged274_5 : bTagged5 host274 tags274_4 tags274_5 tags274_6 = -1657083797042877050678400 := by decide +kernel
theorem valueTagged274_6 : bTagged6 host274 tags274_4 tags274_5 tags274_6 = 3151495898269160545353600 := by decide +kernel
theorem valueTagged274_7 : bTagged7 host274 tags274_4 tags274_5 tags274_6 = -52524341368310456841600 := by decide +kernel
theorem valueTagged274_8 : bTagged8 host274 tags274_4 tags274_5 tags274_6 = -129818049233510801289600 := by decide +kernel
theorem valueTagged274_9 : bTagged9 host274 tags274_4 tags274_5 tags274_6 = 0 := by decide +kernel
theorem valueTagged274_10 : bTagged10 host274 tags274_4 tags274_5 tags274_6 = 4755347573081073532473600 := by decide +kernel
theorem valueTagged274_11 : bTagged11 host274 tags274_4 tags274_5 tags274_6 = 0 := by decide +kernel
theorem valueTagged274_12 : bTagged12 host274 tags274_4 tags274_5 tags274_6 = -8041524386969491593926400 := by decide +kernel
theorem valueTagged274_13 : bTagged13 host274 tags274_4 tags274_5 tags274_6 = 0 := by decide +kernel
theorem valueTagged274_14 : bTagged14 host274 tags274_4 tags274_5 tags274_6 = -4508809516118197629446400 := by decide +kernel
theorem valueTagged274_15 : bTagged15 host274 tags274_4 tags274_5 tags274_6 = 1736945753578649575228800 := by decide +kernel
theorem valueTagged274_16 : bTagged16 host274 tags274_4 tags274_5 tags274_6 = -1966321512995216318323200 := by decide +kernel
theorem valueTagged274_17 : bTagged17 host274 tags274_4 tags274_5 tags274_6 = 147311761349745284124480 := by decide +kernel
theorem valueTagged274_18 : bTagged18 host274 tags274_4 tags274_5 tags274_6 = -831962984950263197541120 := by decide +kernel
theorem valueTagged274_19 : bTagged19 host274 tags274_4 tags274_5 tags274_6 = 414453251896421399926080 := by decide +kernel
end Erdos23Certificate103R1H8Core
