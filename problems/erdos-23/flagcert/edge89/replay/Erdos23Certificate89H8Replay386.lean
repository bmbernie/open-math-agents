import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B386 : Matrix 8 := fromRows 8 #[102, 153, 25, 38, 38, 25, 1, 2]

def tags386_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (1, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (0, [1, 5]), (0, [1, 6]), (1, [1, 7]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (0, [3, 7]), (1, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK386_2 : checkFootprintTags B386 2 tags386_2 = true := by decide +kernel
theorem labelsOK386_2 : checkTagLabels models2 tags386_2 = true := by decide +kernel

def tags386_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [0, 1, 5]), (3, [0, 1, 6]), (3, [1, 0, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (3, [0, 2, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (3, [5, 0, 3]), (1, [0, 6, 3]), (0, [0, 3, 7]), (3, [5, 0, 4]), (1, [0, 6, 4]), (0, [0, 4, 7]), (3, [0, 5, 6]), (1, [0, 5, 7]), (1, [0, 6, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (0, [1, 2, 5]), (0, [1, 2, 6]), (1, [1, 7, 2]), (3, [1, 3, 4]), (3, [3, 1, 5]), (1, [1, 3, 6]), (3, [1, 3, 7]), (3, [4, 1, 5]), (1, [1, 4, 6]), (3, [1, 4, 7]), (0, [1, 5, 6]), (1, [1, 7, 5]), (1, [1, 7, 6]), (3, [2, 3, 4]), (3, [3, 2, 5]), (1, [2, 3, 6]), (1, [2, 3, 7]), (3, [4, 2, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (3, [5, 3, 4]), (0, [3, 4, 6]), (0, [3, 4, 7]), (1, [3, 5, 6]), (1, [3, 5, 7]), (0, [3, 6, 7]), (1, [4, 5, 6]), (1, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK386_3 : checkFootprintTags B386 3 tags386_3 = true := by decide +kernel
theorem labelsOK386_3 : checkTagLabels models3 tags386_3 = true := by decide +kernel

def tags386_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (11, [0, 1, 2, 5]), (11, [0, 1, 2, 6]), (13, [0, 1, 7, 2]), (11, [1, 0, 3, 4]), (30, [0, 3, 1, 5]), (13, [0, 1, 3, 6]), (11, [1, 0, 3, 7]), (30, [0, 4, 1, 5]), (13, [0, 1, 4, 6]), (11, [1, 0, 4, 7]), (11, [0, 1, 5, 6]), (13, [0, 1, 7, 5]), (13, [0, 1, 7, 6]), (11, [2, 0, 3, 4]), (30, [0, 3, 2, 5]), (13, [0, 2, 3, 6]), (3, [2, 0, 3, 7]), (30, [0, 4, 2, 5]), (13, [0, 2, 4, 6]), (3, [2, 0, 4, 7]), (11, [0, 2, 5, 6]), (3, [0, 2, 5, 7]), (3, [0, 2, 6, 7]), (11, [5, 0, 3, 4]), (1, [0, 6, 3, 4]), (0, [0, 3, 4, 7]), (13, [0, 5, 3, 6]), (3, [5, 0, 3, 7]), (1, [0, 6, 3, 7]), (13, [0, 5, 4, 6]), (3, [5, 0, 4, 7]), (1, [0, 6, 4, 7]), (3, [0, 5, 6, 7]), (30, [1, 2, 3, 4]), (11, [3, 1, 2, 5]), (3, [3, 1, 2, 6]), (13, [1, 3, 2, 7]), (11, [4, 1, 2, 5]), (3, [4, 1, 2, 6]), (13, [1, 4, 2, 7]), (0, [1, 2, 5, 6]), (1, [1, 7, 2, 5]), (1, [1, 7, 2, 6]), (30, [1, 5, 3, 4]), (3, [1, 3, 4, 6]), (11, [1, 3, 4, 7]), (3, [3, 1, 5, 6]), (13, [1, 3, 5, 7]), (3, [1, 3, 7, 6]), (3, [4, 1, 5, 6]), (13, [1, 4, 5, 7]), (3, [1, 4, 7, 6]), (1, [1, 7, 5, 6]), (30, [2, 5, 3, 4]), (3, [2, 3, 4, 6]), (3, [2, 3, 4, 7]), (3, [3, 2, 5, 6]), (3, [3, 2, 5, 7]), (1, [2, 3, 6, 7]), (3, [4, 2, 5, 6]), (3, [4, 2, 5, 7]), (1, [2, 4, 6, 7]), (0, [2, 5, 6, 7]), (3, [5, 3, 4, 6]), (3, [5, 3, 4, 7]), (0, [3, 4, 6, 7]), (1, [3, 5, 6, 7]), (1, [4, 5, 6, 7])]
theorem tagsOK386_4 : checkFootprintTags B386 4 tags386_4 = true := by decide +kernel
theorem labelsOK386_4 : checkTagLabels models4 tags386_4 = true := by decide +kernel

def tags386_6 : List (RootTag 8) := [(7672, [0, 3, 4, 1, 2, 5]), (3302, [1, 2, 0, 6, 3, 4]), (1246, [1, 2, 0, 3, 4, 7]), (1246, [0, 3, 1, 2, 5, 6]), (3302, [0, 3, 1, 7, 2, 5]), (1197, [0, 1, 3, 2, 7, 6]), (1246, [0, 4, 1, 2, 5, 6]), (3302, [0, 4, 1, 7, 2, 5]), (1197, [0, 1, 4, 2, 7, 6]), (1101, [0, 1, 7, 2, 5, 6]), (3302, [1, 5, 0, 6, 3, 4]), (1246, [1, 5, 0, 3, 4, 7]), (1101, [1, 0, 6, 3, 4, 7]), (1197, [0, 1, 3, 5, 7, 6]), (1197, [0, 1, 4, 5, 7, 6]), (3302, [2, 5, 0, 6, 3, 4]), (222, [2, 5, 0, 3, 4, 7]), (77, [2, 0, 6, 3, 4, 7]), (94, [0, 3, 2, 5, 6, 7]), (94, [0, 4, 2, 5, 6, 7]), (77, [5, 0, 6, 3, 4, 7]), (222, [3, 4, 1, 2, 5, 6]), (3302, [3, 4, 1, 7, 2, 5]), (94, [1, 2, 3, 4, 7, 6]), (77, [3, 1, 7, 2, 5, 6]), (77, [4, 1, 7, 2, 5, 6]), (94, [1, 5, 3, 4, 7, 6]), (30, [2, 5, 3, 4, 6, 7])]
theorem tagsOK386_6 : checkFootprintTags B386 6 tags386_6 = true := by decide +kernel
theorem labelsOK386_6 : checkTagLabels models6 tags386_6 = true := by decide +kernel


theorem score386_0 : Erdos23Certificate89H8.block0 B386 = (-34668739754739256320000000000000) := by decide +kernel


theorem score386_1 : fastTagged1 B386 tags386_4 + 0 = (0) := by decide +kernel


theorem score386_2 : Erdos23Certificate89H8.independentPairScore B386 + (tg3 B386 tags386_6 + 0) = (0) := by decide +kernel


theorem score386_3 : fastTagged4 B386 tags386_4 + 0 = (-1105661407938747588192455452800) := by decide +kernel


theorem score386_4 : taggedBlock4 B386 tags386_6 = (0) := by decide +kernel


theorem score386_5 : Erdos23Certificate89H8.block5 B386 = (-3431257176156606720000000000000) := by decide +kernel


theorem score386_6 : taggedBlock6 B386 tags386_6 = (11185096486186306050842280960000) := by decide +kernel


theorem score386_7 : taggedBlock7 B386 tags386_6 = (0) := by decide +kernel


theorem score386_8 : fastTagged15 B386 tags386_4 + 0 = (-31417830042038224561023374856960) := by decide +kernel


theorem score386_9 : taggedBlock9 B386 tags386_6 = (63627756750098956800000000000000) := by decide +kernel


theorem score386_10 : fastTagged21 B386 tags386_4 + 0 = (5060047992978559528627799454720) := by decide +kernel


theorem score386_11 : taggedBlock11 B386 tags386_6 = (-4331772889944192000000000000000) := by decide +kernel


theorem score386_12 : taggedBlock12 B386 tags386_6 = (13339101783875978880000000000000) := by decide +kernel


theorem score386_13 : fastTagged29 B386 tags386_3 + 0 = (-527855948315711987746070419200) := by decide +kernel


theorem score386_14 : fastTagged30 B386 tags386_4 + 0 = (-25608348271100854623325967470080) := by decide +kernel


theorem score386_15 : fastTagged31 B386 tags386_4 + 0 = (-24503478759091911590561389593600) := by decide +kernel


theorem score386_16 : taggedBlock16 B386 tags386_6 = (996880051755957600000000000000) := by decide +kernel


theorem score386_17 : fastTagged37 B386 tags386_3 + 0 = (4163285240317950702377402534400) := by decide +kernel


theorem score386_18 : taggedBlock18 B386 tags386_6 = (10520163865330713969641747712000) := by decide +kernel


theorem score386_19 : fastTagged43 B386 tags386_4 + 0 = (27721570680043046506343882810880) := by decide +kernel


theorem score386_20 : taggedBlock20 B386 tags386_6 = (22803203802869360640000000000000) := by decide +kernel


theorem score386_21 : fastTagged48 B386 tags386_3 + 0 = (-6575848269959421893013251462400) := by decide +kernel


theorem score386_22 : fastTagged49 B386 tags386_2 + 0 = (-2244491226018566166317816448000) := by decide +kernel


theorem score386_23 : taggedBlock23 B386 tags386_6 = (0) := by decide +kernel


theorem score386_24 : fastTagged51 B386 tags386_2 + 0 = (446309464767268692463526822400) := by decide +kernel


theorem score386_25 : Erdos23Certificate89H8.block25 B386 = (-22961651994251131392000000000000) := by decide +kernel


theorem score386_26 : taggedBlock26 B386 tags386_6 = (0) := by decide +kernel


theorem score386_27 : Erdos23Certificate89H8.compressedBlock27 B386 = (-2624929152938991360000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked386 : score (Erdos23Enumeration.matrix 8 0x40e5b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B386 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B386 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B386 x y = Erdos23Certificate89H8Core.B386 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B386 symmetric Erdos23Certificate89H8Core.tags386_2  Erdos23Certificate89H8Core.tags386_3  Erdos23Certificate89H8Core.tags386_4  Erdos23Certificate89H8Core.tags386_6
    Erdos23Certificate89H8Core.tagsOK386_2 Erdos23Certificate89H8Core.labelsOK386_2 Erdos23Certificate89H8Core.tagsOK386_3 Erdos23Certificate89H8Core.labelsOK386_3 Erdos23Certificate89H8Core.tagsOK386_4 Erdos23Certificate89H8Core.labelsOK386_4 Erdos23Certificate89H8Core.tagsOK386_6 Erdos23Certificate89H8Core.labelsOK386_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score386_0, Erdos23Certificate89H8Core.score386_1, Erdos23Certificate89H8Core.score386_2, Erdos23Certificate89H8Core.score386_3, Erdos23Certificate89H8Core.score386_4, Erdos23Certificate89H8Core.score386_5, Erdos23Certificate89H8Core.score386_6, Erdos23Certificate89H8Core.score386_7, Erdos23Certificate89H8Core.score386_8, Erdos23Certificate89H8Core.score386_9, Erdos23Certificate89H8Core.score386_10, Erdos23Certificate89H8Core.score386_11, Erdos23Certificate89H8Core.score386_12, Erdos23Certificate89H8Core.score386_13, Erdos23Certificate89H8Core.score386_14, Erdos23Certificate89H8Core.score386_15, Erdos23Certificate89H8Core.score386_16, Erdos23Certificate89H8Core.score386_17, Erdos23Certificate89H8Core.score386_18, Erdos23Certificate89H8Core.score386_19, Erdos23Certificate89H8Core.score386_20, Erdos23Certificate89H8Core.score386_21, Erdos23Certificate89H8Core.score386_22, Erdos23Certificate89H8Core.score386_23, Erdos23Certificate89H8Core.score386_24, Erdos23Certificate89H8Core.score386_25, Erdos23Certificate89H8Core.score386_26, Erdos23Certificate89H8Core.score386_27]
  decide +kernel

end Erdos23Certificate89H8
