import Erdos23Certificate89H8AcceleratedScoreQuadratic

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B24 : Matrix 8 := fromRows 8 #[18, 33, 72, 4, 1, 2, 4, 0]

def tags24_2 : List (RootTag 8) := [(1, [0, 1]), (0, [0, 2]), (0, [0, 3]), (1, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (0, [1, 3]), (0, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (0, [2, 4]), (0, [2, 5]), (1, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK24_2 : checkFootprintTags B24 2 tags24_2 = true := by decide +kernel
theorem labelsOK24_2 : checkTagLabels models2 tags24_2 = true := by decide +kernel

def tags24_3 : List (RootTag 8) := [(1, [0, 1, 2]), (1, [0, 1, 3]), (3, [0, 1, 4]), (3, [1, 0, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (1, [2, 3, 0]), (1, [0, 4, 2]), (0, [0, 2, 5]), (1, [2, 6, 0]), (0, [0, 2, 7]), (1, [0, 4, 3]), (0, [0, 3, 5]), (0, [0, 3, 6]), (0, [0, 3, 7]), (1, [0, 4, 5]), (1, [0, 4, 6]), (1, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (0, [0, 6, 7]), (1, [2, 3, 1]), (0, [1, 2, 4]), (1, [1, 5, 2]), (1, [2, 6, 1]), (0, [1, 2, 7]), (0, [1, 3, 4]), (1, [1, 5, 3]), (0, [1, 3, 6]), (0, [1, 3, 7]), (1, [1, 5, 4]), (0, [1, 4, 6]), (0, [1, 4, 7]), (1, [1, 5, 6]), (1, [1, 5, 7]), (0, [1, 6, 7]), (1, [2, 3, 4]), (1, [2, 3, 5]), (3, [2, 3, 6]), (1, [2, 3, 7]), (0, [2, 4, 5]), (1, [2, 6, 4]), (0, [2, 4, 7]), (1, [2, 6, 5]), (0, [2, 5, 7]), (1, [2, 6, 7]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK24_3 : checkFootprintTags B24 3 tags24_3 = true := by decide +kernel
theorem labelsOK24_3 : checkTagLabels models3 tags24_3 = true := by decide +kernel

def tags24_4 : List (RootTag 8) := [(12, [0, 2, 3, 1]), (3, [0, 1, 4, 2]), (3, [1, 0, 5, 2]), (12, [0, 2, 6, 1]), (1, [0, 1, 2, 7]), (3, [0, 1, 4, 3]), (3, [1, 0, 5, 3]), (1, [0, 1, 3, 6]), (1, [0, 1, 3, 7]), (13, [0, 1, 5, 4]), (3, [0, 1, 4, 6]), (3, [0, 1, 4, 7]), (3, [1, 0, 5, 6]), (3, [1, 0, 5, 7]), (1, [0, 1, 6, 7]), (12, [0, 2, 3, 4]), (1, [2, 3, 0, 5]), (3, [2, 3, 6, 0]), (1, [2, 3, 0, 7]), (1, [0, 4, 2, 5]), (12, [0, 2, 6, 4]), (1, [0, 4, 2, 7]), (1, [2, 6, 0, 5]), (0, [0, 2, 5, 7]), (1, [2, 6, 0, 7]), (1, [0, 4, 3, 5]), (1, [0, 4, 3, 6]), (1, [0, 4, 3, 7]), (0, [0, 3, 5, 6]), (0, [0, 3, 5, 7]), (0, [0, 3, 6, 7]), (1, [0, 4, 5, 6]), (1, [0, 4, 5, 7]), (1, [0, 4, 6, 7]), (0, [0, 5, 6, 7]), (1, [2, 3, 1, 4]), (12, [1, 2, 3, 5]), (3, [2, 3, 6, 1]), (1, [2, 3, 1, 7]), (1, [1, 5, 2, 4]), (1, [2, 6, 1, 4]), (0, [1, 2, 4, 7]), (12, [1, 2, 6, 5]), (1, [1, 5, 2, 7]), (1, [2, 6, 1, 7]), (1, [1, 5, 3, 4]), (0, [1, 3, 4, 6]), (0, [1, 3, 4, 7]), (1, [1, 5, 3, 6]), (1, [1, 5, 3, 7]), (0, [1, 3, 6, 7]), (1, [1, 5, 4, 6]), (1, [1, 5, 4, 7]), (0, [1, 4, 6, 7]), (1, [1, 5, 6, 7]), (1, [2, 3, 4, 5]), (3, [2, 3, 6, 4]), (1, [2, 3, 4, 7]), (3, [2, 3, 6, 5]), (1, [2, 3, 5, 7]), (3, [2, 3, 6, 7]), (1, [2, 6, 4, 5]), (0, [2, 4, 5, 7]), (1, [2, 6, 4, 7]), (1, [2, 6, 5, 7]), (0, [3, 4, 5, 6]), (0, [3, 4, 5, 7]), (0, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK24_4 : checkFootprintTags B24 4 tags24_4 = true := by decide +kernel
theorem labelsOK24_4 : checkTagLabels models4 tags24_4 = true := by decide +kernel

def tags24_6 : List (RootTag 8) := [(1185, [0, 1, 2, 3, 5, 4]), (1108, [0, 2, 3, 6, 1, 4]), (76, [0, 2, 3, 1, 4, 7]), (1108, [1, 2, 3, 6, 0, 5]), (76, [1, 2, 3, 0, 5, 7]), (76, [2, 0, 1, 3, 6, 7]), (1185, [0, 1, 2, 6, 5, 4]), (13, [0, 1, 5, 4, 2, 7]), (76, [0, 2, 6, 1, 4, 7]), (76, [1, 2, 6, 0, 5, 7]), (13, [0, 1, 5, 4, 3, 6]), (13, [0, 1, 5, 4, 3, 7]), (3, [0, 1, 4, 3, 6, 7]), (3, [1, 0, 5, 3, 6, 7]), (13, [0, 1, 5, 4, 6, 7]), (76, [2, 0, 4, 3, 6, 5]), (12, [0, 2, 3, 4, 5, 7]), (76, [2, 0, 4, 3, 6, 7]), (3, [2, 3, 6, 0, 5, 7]), (12, [0, 2, 6, 4, 5, 7]), (1, [0, 4, 3, 5, 6, 7]), (76, [2, 1, 5, 3, 6, 4]), (12, [1, 2, 3, 5, 4, 7]), (3, [2, 3, 6, 1, 4, 7]), (76, [2, 1, 5, 3, 6, 7]), (12, [1, 2, 6, 5, 4, 7]), (1, [1, 5, 3, 4, 6, 7]), (3, [2, 3, 6, 4, 5, 7])]
theorem tagsOK24_6 : checkFootprintTags B24 6 tags24_6 = true := by decide +kernel
theorem labelsOK24_6 : checkTagLabels models6 tags24_6 = true := by decide +kernel


theorem score24_0 : Erdos23Certificate89H8.block0 B24 = (42563601283046215680000000000000) := by decide +kernel


theorem score24_1 : fastTagged1 B24 tags24_4 + 0 = (-958399971036088886070221998080) := by decide +kernel


theorem score24_2 : Erdos23Certificate89H8.independentPairScore B24 + (tg3 B24 tags24_6 + 0) = (0) := by decide +kernel


theorem score24_3 : fastTagged4 B24 tags24_4 + 0 = (-692148440661888922396533045120) := by decide +kernel


theorem score24_4 : taggedBlock4 B24 tags24_6 = (0) := by decide +kernel


theorem score24_5 : Erdos23Certificate89H8.block5 B24 = (0) := by decide +kernel


theorem score24_6 : taggedBlock6 B24 tags24_6 = (-13301467166657684351177938944000) := by decide +kernel


theorem score24_7 : taggedBlock7 B24 tags24_6 = (0) := by decide +kernel


theorem score24_8 : fastTagged15 B24 tags24_4 + 0 = (0) := by decide +kernel


theorem score24_9 : taggedBlock9 B24 tags24_6 = (6674628105420105600000000000000) := by decide +kernel


theorem score24_10 : fastTagged21 B24 tags24_4 + 0 = (3908425510010871719507222323200) := by decide +kernel


theorem score24_11 : taggedBlock11 B24 tags24_6 = (-64659276974609852781410131968000) := by decide +kernel


theorem score24_12 : taggedBlock12 B24 tags24_6 = (0) := by decide +kernel


theorem score24_13 : fastTagged29 B24 tags24_3 + 0 = (340680348430690269953455257600) := by decide +kernel


theorem score24_14 : fastTagged30 B24 tags24_4 + 0 = (8665769049325989027309667572480) := by decide +kernel


theorem score24_15 : fastTagged31 B24 tags24_4 + 0 = (0) := by decide +kernel


theorem score24_16 : taggedBlock16 B24 tags24_6 = (37003501453530797282863402560000) := by decide +kernel


theorem score24_17 : fastTagged37 B24 tags24_3 + 0 = (-1950272486780533455858495408000) := by decide +kernel


theorem score24_18 : taggedBlock18 B24 tags24_6 = (0) := by decide +kernel


theorem score24_19 : fastTagged43 B24 tags24_4 + 0 = (8512933925469693371650460098560) := by decide +kernel


theorem score24_20 : taggedBlock20 B24 tags24_6 = (0) := by decide +kernel


theorem score24_21 : fastTagged48 B24 tags24_3 + 0 = (198735393551008005232986614400) := by decide +kernel


theorem score24_22 : quadFast49 B24 tags24_2 + 0 = (491919496516388911800747456000) := by decide +kernel


theorem score24_23 : taggedBlock23 B24 tags24_6 = (0) := by decide +kernel


theorem score24_24 : fastTagged51 B24 tags24_2 + 0 = (-280286953512611134080481459200) := by decide +kernel


theorem score24_25 : Erdos23Certificate89H8.block25 B24 = (-38282522266443692160000000000000) := by decide +kernel


theorem score24_26 : taggedBlock26 B24 tags24_6 = (0) := by decide +kernel


theorem score24_27 : Erdos23Certificate89H8.compressedBlock27 B24 = (11647127727974471040000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked24 : score (Erdos23Enumeration.matrix 8 0x20861) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B24 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B24 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B24 x y = Erdos23Certificate89H8Core.B24 y x
    decide +kernel
  rw [acceleratedScoreQuadratic_eq Erdos23Certificate89H8Core.B24 symmetric Erdos23Certificate89H8Core.tags24_2  Erdos23Certificate89H8Core.tags24_3  Erdos23Certificate89H8Core.tags24_4  Erdos23Certificate89H8Core.tags24_6
    Erdos23Certificate89H8Core.tagsOK24_2 Erdos23Certificate89H8Core.labelsOK24_2 Erdos23Certificate89H8Core.tagsOK24_3 Erdos23Certificate89H8Core.labelsOK24_3 Erdos23Certificate89H8Core.tagsOK24_4 Erdos23Certificate89H8Core.labelsOK24_4 Erdos23Certificate89H8Core.tagsOK24_6 Erdos23Certificate89H8Core.labelsOK24_6]
  unfold acceleratedScoreQuadratic
  rw [Erdos23Certificate89H8Core.score24_0, Erdos23Certificate89H8Core.score24_1, Erdos23Certificate89H8Core.score24_2, Erdos23Certificate89H8Core.score24_3, Erdos23Certificate89H8Core.score24_4, Erdos23Certificate89H8Core.score24_5, Erdos23Certificate89H8Core.score24_6, Erdos23Certificate89H8Core.score24_7, Erdos23Certificate89H8Core.score24_8, Erdos23Certificate89H8Core.score24_9, Erdos23Certificate89H8Core.score24_10, Erdos23Certificate89H8Core.score24_11, Erdos23Certificate89H8Core.score24_12, Erdos23Certificate89H8Core.score24_13, Erdos23Certificate89H8Core.score24_14, Erdos23Certificate89H8Core.score24_15, Erdos23Certificate89H8Core.score24_16, Erdos23Certificate89H8Core.score24_17, Erdos23Certificate89H8Core.score24_18, Erdos23Certificate89H8Core.score24_19, Erdos23Certificate89H8Core.score24_20, Erdos23Certificate89H8Core.score24_21, Erdos23Certificate89H8Core.score24_22, Erdos23Certificate89H8Core.score24_23, Erdos23Certificate89H8Core.score24_24, Erdos23Certificate89H8Core.score24_25, Erdos23Certificate89H8Core.score24_26, Erdos23Certificate89H8Core.score24_27]
  decide +kernel

end Erdos23Certificate89H8

