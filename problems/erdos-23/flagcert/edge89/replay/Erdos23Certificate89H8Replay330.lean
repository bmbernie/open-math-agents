import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B330 : Matrix 8 := fromRows 8 #[70, 57, 57, 134, 6, 6, 1, 8]

def tags330_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (1, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (1, [2, 4]), (1, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (1, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK330_2 : checkFootprintTags B330 2 tags330_2 = true := by decide +kernel
theorem labelsOK330_2 : checkTagLabels models2 tags330_2 = true := by decide +kernel

def tags330_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [1, 0, 5]), (3, [0, 1, 6]), (1, [0, 1, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (3, [0, 2, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (0, [0, 3, 5]), (1, [0, 6, 3]), (1, [3, 7, 0]), (0, [0, 4, 5]), (1, [0, 6, 4]), (0, [0, 4, 7]), (1, [0, 6, 5]), (0, [0, 5, 7]), (1, [0, 6, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (3, [5, 1, 2]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [1, 3, 4]), (3, [1, 3, 5]), (1, [1, 3, 6]), (3, [3, 1, 7]), (3, [1, 4, 5]), (1, [1, 4, 6]), (1, [1, 4, 7]), (1, [1, 5, 6]), (1, [1, 5, 7]), (0, [1, 6, 7]), (3, [2, 3, 4]), (3, [2, 3, 5]), (1, [2, 3, 6]), (3, [3, 2, 7]), (3, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (1, [2, 5, 6]), (1, [2, 5, 7]), (0, [2, 6, 7]), (0, [3, 4, 5]), (0, [3, 4, 6]), (1, [3, 7, 4]), (0, [3, 5, 6]), (1, [3, 7, 5]), (1, [3, 7, 6]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK330_3 : checkFootprintTags B330 3 tags330_3 = true := by decide +kernel
theorem labelsOK330_3 : checkTagLabels models3 tags330_3 = true := by decide +kernel

def tags330_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (30, [0, 5, 1, 2]), (11, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (11, [1, 0, 3, 4]), (11, [1, 0, 3, 5]), (13, [0, 1, 3, 6]), (13, [1, 3, 7, 0]), (11, [1, 0, 4, 5]), (13, [0, 1, 4, 6]), (3, [1, 0, 4, 7]), (13, [0, 1, 5, 6]), (3, [1, 0, 5, 7]), (3, [0, 1, 6, 7]), (11, [2, 0, 3, 4]), (11, [2, 0, 3, 5]), (13, [0, 2, 3, 6]), (13, [2, 3, 7, 0]), (11, [2, 0, 4, 5]), (13, [0, 2, 4, 6]), (3, [2, 0, 4, 7]), (13, [0, 2, 5, 6]), (3, [2, 0, 5, 7]), (3, [0, 2, 6, 7]), (0, [0, 3, 4, 5]), (1, [0, 6, 3, 4]), (1, [3, 7, 0, 4]), (1, [0, 6, 3, 5]), (1, [3, 7, 0, 5]), (12, [0, 3, 7, 6]), (1, [0, 6, 4, 5]), (0, [0, 4, 5, 7]), (1, [0, 6, 4, 7]), (1, [0, 6, 5, 7]), (30, [1, 2, 3, 4]), (30, [1, 2, 3, 5]), (3, [3, 1, 2, 6]), (11, [3, 1, 2, 7]), (30, [1, 2, 4, 5]), (3, [4, 1, 2, 6]), (3, [4, 1, 2, 7]), (3, [5, 1, 2, 6]), (3, [5, 1, 2, 7]), (0, [1, 2, 6, 7]), (11, [1, 3, 4, 5]), (3, [1, 3, 4, 6]), (13, [1, 3, 7, 4]), (3, [1, 3, 5, 6]), (13, [1, 3, 7, 5]), (3, [3, 1, 7, 6]), (3, [1, 4, 5, 6]), (3, [1, 4, 5, 7]), (1, [1, 4, 6, 7]), (1, [1, 5, 6, 7]), (11, [2, 3, 4, 5]), (3, [2, 3, 4, 6]), (13, [2, 3, 7, 4]), (3, [2, 3, 5, 6]), (13, [2, 3, 7, 5]), (3, [3, 2, 7, 6]), (3, [2, 4, 5, 6]), (3, [2, 4, 5, 7]), (1, [2, 4, 6, 7]), (1, [2, 5, 6, 7]), (0, [3, 4, 5, 6]), (1, [3, 7, 4, 5]), (1, [3, 7, 4, 6]), (1, [3, 7, 5, 6]), (0, [4, 5, 6, 7])]
theorem tagsOK330_4 : checkFootprintTags B330 4 tags330_4 = true := by decide +kernel
theorem labelsOK330_4 : checkTagLabels models4 tags330_4 = true := by decide +kernel

def tags330_6 : List (RootTag 8) := [(3294, [1, 2, 0, 3, 4, 5]), (3302, [1, 2, 0, 6, 3, 4]), (3302, [1, 2, 3, 7, 0, 4]), (3302, [1, 2, 0, 6, 3, 5]), (3302, [1, 2, 3, 7, 0, 5]), (1182, [0, 3, 1, 2, 7, 6]), (3302, [1, 2, 0, 6, 4, 5]), (222, [1, 2, 0, 4, 5, 7]), (94, [0, 4, 1, 2, 6, 7]), (94, [0, 5, 1, 2, 6, 7]), (1101, [1, 0, 6, 3, 4, 5]), (1101, [1, 3, 7, 0, 4, 5]), (1187, [1, 0, 3, 7, 6, 4]), (1187, [1, 0, 3, 7, 6, 5]), (77, [1, 0, 6, 4, 5, 7]), (1101, [2, 0, 6, 3, 4, 5]), (1101, [2, 3, 7, 0, 4, 5]), (1187, [2, 0, 3, 7, 6, 4]), (1187, [2, 0, 3, 7, 6, 5]), (77, [2, 0, 6, 4, 5, 7]), (12, [0, 3, 7, 6, 4, 5]), (222, [1, 2, 3, 4, 5, 6]), (3302, [1, 2, 3, 7, 4, 5]), (94, [3, 4, 1, 2, 7, 6]), (94, [3, 5, 1, 2, 7, 6]), (30, [1, 2, 4, 5, 6, 7]), (77, [1, 3, 7, 4, 5, 6]), (77, [2, 3, 7, 4, 5, 6])]
theorem tagsOK330_6 : checkFootprintTags B330 6 tags330_6 = true := by decide +kernel
theorem labelsOK330_6 : checkTagLabels models6 tags330_6 = true := by decide +kernel


theorem score330_0 : Erdos23Certificate89H8.block0 B330 = (-21796682915108344320000000000000) := by decide +kernel


theorem score330_1 : fastTagged1 B330 tags330_4 + 0 = (13651921938242771179310629687680) := by decide +kernel


theorem score330_2 : Erdos23Certificate89H8.independentPairScore B330 + (tg3 B330 tags330_6 + 0) = (0) := by decide +kernel


theorem score330_3 : fastTagged4 B330 tags330_4 + 0 = (2067243260888627550445758222720) := by decide +kernel


theorem score330_4 : taggedBlock4 B330 tags330_6 = (0) := by decide +kernel


theorem score330_5 : Erdos23Certificate89H8.block5 B330 = (-557808695087212800000000000000) := by decide +kernel


theorem score330_6 : taggedBlock6 B330 tags330_6 = (-26661872561438695708266467328000) := by decide +kernel


theorem score330_7 : taggedBlock7 B330 tags330_6 = (0) := by decide +kernel


theorem score330_8 : fastTagged15 B330 tags330_4 + 0 = (-469438050736004934356399531520) := by decide +kernel


theorem score330_9 : taggedBlock9 B330 tags330_6 = (0) := by decide +kernel


theorem score330_10 : fastTagged21 B330 tags330_4 + 0 = (-15348757030038990120584971192320) := by decide +kernel


theorem score330_11 : taggedBlock11 B330 tags330_6 = (0) := by decide +kernel


theorem score330_12 : taggedBlock12 B330 tags330_6 = (42648358465337264640000000000000) := by decide +kernel


theorem score330_13 : fastTagged29 B330 tags330_3 + 0 = (-3774959493741960961175979609600) := by decide +kernel


theorem score330_14 : fastTagged30 B330 tags330_4 + 0 = (8811062141732873246584541744640) := by decide +kernel


theorem score330_15 : fastTagged31 B330 tags330_4 + 0 = (5296543102651928876721455239680) := by decide +kernel


theorem score330_16 : taggedBlock16 B330 tags330_6 = (-1534888592531411040000000000000) := by decide +kernel


theorem score330_17 : fastTagged37 B330 tags330_3 + 0 = (-16800807088870694466565301913600) := by decide +kernel


theorem score330_18 : taggedBlock18 B330 tags330_6 = (21694199507712103680000000000000) := by decide +kernel


theorem score330_19 : fastTagged43 B330 tags330_4 + 0 = (-15859745672160236303701805299200) := by decide +kernel


theorem score330_20 : taggedBlock20 B330 tags330_6 = (1893243015787939200000000000000) := by decide +kernel


theorem score330_21 : fastTagged48 B330 tags330_3 + 0 = (1976530992613115335386396422400) := by decide +kernel


theorem score330_22 : fastTagged49 B330 tags330_2 + 0 = (-5266931617524874002926109120000) := by decide +kernel


theorem score330_23 : taggedBlock23 B330 tags330_6 = (0) := by decide +kernel


theorem score330_24 : fastTagged51 B330 tags330_2 + 0 = (1935019961344660418733513254400) := by decide +kernel


theorem score330_25 : Erdos23Certificate89H8.block25 B330 = (8682156359711847936000000000000) := by decide +kernel


theorem score330_26 : taggedBlock26 B330 tags330_6 = (0) := by decide +kernel


theorem score330_27 : Erdos23Certificate89H8.compressedBlock27 B330 = (-699305450010773760000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked330 : score (Erdos23Enumeration.matrix 8 0x10099b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B330 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B330 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B330 x y = Erdos23Certificate89H8Core.B330 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B330 symmetric Erdos23Certificate89H8Core.tags330_2  Erdos23Certificate89H8Core.tags330_3  Erdos23Certificate89H8Core.tags330_4  Erdos23Certificate89H8Core.tags330_6
    Erdos23Certificate89H8Core.tagsOK330_2 Erdos23Certificate89H8Core.labelsOK330_2 Erdos23Certificate89H8Core.tagsOK330_3 Erdos23Certificate89H8Core.labelsOK330_3 Erdos23Certificate89H8Core.tagsOK330_4 Erdos23Certificate89H8Core.labelsOK330_4 Erdos23Certificate89H8Core.tagsOK330_6 Erdos23Certificate89H8Core.labelsOK330_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score330_0, Erdos23Certificate89H8Core.score330_1, Erdos23Certificate89H8Core.score330_2, Erdos23Certificate89H8Core.score330_3, Erdos23Certificate89H8Core.score330_4, Erdos23Certificate89H8Core.score330_5, Erdos23Certificate89H8Core.score330_6, Erdos23Certificate89H8Core.score330_7, Erdos23Certificate89H8Core.score330_8, Erdos23Certificate89H8Core.score330_9, Erdos23Certificate89H8Core.score330_10, Erdos23Certificate89H8Core.score330_11, Erdos23Certificate89H8Core.score330_12, Erdos23Certificate89H8Core.score330_13, Erdos23Certificate89H8Core.score330_14, Erdos23Certificate89H8Core.score330_15, Erdos23Certificate89H8Core.score330_16, Erdos23Certificate89H8Core.score330_17, Erdos23Certificate89H8Core.score330_18, Erdos23Certificate89H8Core.score330_19, Erdos23Certificate89H8Core.score330_20, Erdos23Certificate89H8Core.score330_21, Erdos23Certificate89H8Core.score330_22, Erdos23Certificate89H8Core.score330_23, Erdos23Certificate89H8Core.score330_24, Erdos23Certificate89H8Core.score330_25, Erdos23Certificate89H8Core.score330_26, Erdos23Certificate89H8Core.score330_27]
  decide +kernel

end Erdos23Certificate89H8
