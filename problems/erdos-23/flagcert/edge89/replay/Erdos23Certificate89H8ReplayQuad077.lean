import Erdos23Certificate89H8AcceleratedScoreQuadratic

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B77 : Matrix 8 := fromRows 8 #[6, 9, 9, 6, 96, 144, 144, 96]

def tags77_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (1, [4, 5]), (1, [4, 6]), (0, [4, 7]), (0, [5, 6]), (1, [5, 7]), (1, [6, 7])]
theorem tagsOK77_2 : checkFootprintTags B77 2 tags77_2 = true := by decide +kernel
theorem labelsOK77_2 : checkTagLabels models2 tags77_2 = true := by decide +kernel

def tags77_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (1, [0, 1, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (3, [2, 0, 3]), (1, [0, 2, 4]), (1, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (0, [0, 3, 5]), (0, [0, 3, 6]), (0, [0, 3, 7]), (1, [4, 5, 0]), (1, [4, 6, 0]), (0, [0, 4, 7]), (0, [0, 5, 6]), (1, [5, 7, 0]), (1, [6, 7, 0]), (3, [3, 1, 2]), (0, [1, 2, 4]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (1, [1, 3, 4]), (1, [1, 3, 5]), (1, [1, 3, 6]), (1, [1, 3, 7]), (1, [4, 5, 1]), (1, [4, 6, 1]), (0, [1, 4, 7]), (0, [1, 5, 6]), (1, [5, 7, 1]), (1, [6, 7, 1]), (1, [2, 3, 4]), (1, [2, 3, 5]), (1, [2, 3, 6]), (1, [2, 3, 7]), (1, [4, 5, 2]), (1, [4, 6, 2]), (0, [2, 4, 7]), (0, [2, 5, 6]), (1, [5, 7, 2]), (1, [6, 7, 2]), (1, [4, 5, 3]), (1, [4, 6, 3]), (0, [3, 4, 7]), (0, [3, 5, 6]), (1, [5, 7, 3]), (1, [6, 7, 3]), (3, [4, 5, 6]), (3, [5, 4, 7]), (3, [6, 4, 7]), (3, [7, 5, 6])]
theorem tagsOK77_3 : checkFootprintTags B77 3 tags77_3 = true := by decide +kernel
theorem labelsOK77_3 : checkTagLabels models3 tags77_3 = true := by decide +kernel

def tags77_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (3, [0, 1, 2, 4]), (3, [0, 1, 2, 5]), (3, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (3, [1, 0, 3, 4]), (3, [1, 0, 3, 5]), (3, [1, 0, 3, 6]), (3, [1, 0, 3, 7]), (12, [0, 4, 5, 1]), (12, [0, 4, 6, 1]), (1, [0, 1, 4, 7]), (1, [0, 1, 5, 6]), (12, [0, 5, 7, 1]), (12, [0, 6, 7, 1]), (3, [2, 0, 3, 4]), (3, [2, 0, 3, 5]), (3, [2, 0, 3, 6]), (3, [2, 0, 3, 7]), (12, [0, 4, 5, 2]), (12, [0, 4, 6, 2]), (1, [0, 2, 4, 7]), (1, [0, 2, 5, 6]), (12, [0, 5, 7, 2]), (12, [0, 6, 7, 2]), (1, [4, 5, 0, 3]), (1, [4, 6, 0, 3]), (0, [0, 3, 4, 7]), (0, [0, 3, 5, 6]), (1, [5, 7, 0, 3]), (1, [6, 7, 0, 3]), (3, [4, 5, 6, 0]), (3, [5, 4, 7, 0]), (3, [6, 4, 7, 0]), (3, [7, 5, 6, 0]), (3, [3, 1, 2, 4]), (3, [3, 1, 2, 5]), (3, [3, 1, 2, 6]), (3, [3, 1, 2, 7]), (1, [4, 5, 1, 2]), (1, [4, 6, 1, 2]), (0, [1, 2, 4, 7]), (0, [1, 2, 5, 6]), (1, [5, 7, 1, 2]), (1, [6, 7, 1, 2]), (12, [1, 4, 5, 3]), (12, [1, 4, 6, 3]), (1, [1, 3, 4, 7]), (1, [1, 3, 5, 6]), (12, [1, 5, 7, 3]), (12, [1, 6, 7, 3]), (3, [4, 5, 6, 1]), (3, [5, 4, 7, 1]), (3, [6, 4, 7, 1]), (3, [7, 5, 6, 1]), (12, [2, 4, 5, 3]), (12, [2, 4, 6, 3]), (1, [2, 3, 4, 7]), (1, [2, 3, 5, 6]), (12, [2, 5, 7, 3]), (12, [2, 6, 7, 3]), (3, [4, 5, 6, 2]), (3, [5, 4, 7, 2]), (3, [6, 4, 7, 2]), (3, [7, 5, 6, 2]), (3, [4, 5, 6, 3]), (3, [5, 4, 7, 3]), (3, [6, 4, 7, 3]), (3, [7, 5, 6, 3]), (30, [4, 7, 5, 6])]
theorem tagsOK77_4 : checkFootprintTags B77 4 tags77_4 = true := by decide +kernel
theorem labelsOK77_4 : checkTagLabels models4 tags77_4 = true := by decide +kernel

def tags77_6 : List (RootTag 8) := [(3296, [0, 3, 4, 5, 1, 2]), (3296, [0, 3, 4, 6, 1, 2]), (30, [0, 3, 1, 2, 4, 7]), (30, [0, 3, 1, 2, 5, 6]), (3296, [0, 3, 5, 7, 1, 2]), (3296, [0, 3, 6, 7, 1, 2]), (1108, [0, 4, 5, 6, 1, 2]), (1108, [0, 5, 4, 7, 1, 2]), (1108, [0, 6, 4, 7, 1, 2]), (1108, [0, 7, 5, 6, 1, 2]), (1108, [1, 4, 5, 6, 0, 3]), (1108, [1, 5, 4, 7, 0, 3]), (1108, [1, 6, 4, 7, 0, 3]), (1108, [1, 7, 5, 6, 0, 3]), (3296, [4, 7, 0, 1, 5, 6]), (1108, [2, 4, 5, 6, 0, 3]), (1108, [2, 5, 4, 7, 0, 3]), (1108, [2, 6, 4, 7, 0, 3]), (1108, [2, 7, 5, 6, 0, 3]), (3296, [4, 7, 0, 2, 5, 6]), (30, [4, 7, 5, 6, 0, 3]), (1108, [3, 4, 5, 6, 1, 2]), (1108, [3, 5, 4, 7, 1, 2]), (1108, [3, 6, 4, 7, 1, 2]), (1108, [3, 7, 5, 6, 1, 2]), (30, [4, 7, 5, 6, 1, 2]), (3296, [4, 7, 1, 3, 5, 6]), (3296, [4, 7, 2, 3, 5, 6])]
theorem tagsOK77_6 : checkFootprintTags B77 6 tags77_6 = true := by decide +kernel
theorem labelsOK77_6 : checkTagLabels models6 tags77_6 = true := by decide +kernel


theorem score77_0 : Erdos23Certificate89H8.block0 B77 = (3947430764153479680000000000000) := by decide +kernel


theorem score77_1 : fastTagged1 B77 tags77_4 + 0 = (54201202255617620046970835681280) := by decide +kernel


theorem score77_2 : Erdos23Certificate89H8.independentPairScore B77 + (tg3 B77 tags77_6 + 0) = (0) := by decide +kernel


theorem score77_3 : fastTagged4 B77 tags77_4 + 0 = (1871039723731927314961620234240) := by decide +kernel


theorem score77_4 : taggedBlock4 B77 tags77_6 = (-1862816688868231755712424448000) := by decide +kernel


theorem score77_5 : Erdos23Certificate89H8.block5 B77 = (0) := by decide +kernel


theorem score77_6 : taggedBlock6 B77 tags77_6 = (0) := by decide +kernel


theorem score77_7 : taggedBlock7 B77 tags77_6 = (0) := by decide +kernel


theorem score77_8 : fastTagged15 B77 tags77_4 + 0 = (4732126379845045767443992780800) := by decide +kernel


theorem score77_9 : taggedBlock9 B77 tags77_6 = (0) := by decide +kernel


theorem score77_10 : fastTagged21 B77 tags77_4 + 0 = (0) := by decide +kernel


theorem score77_11 : taggedBlock11 B77 tags77_6 = (-31311528990459788293644072960000) := by decide +kernel


theorem score77_12 : taggedBlock12 B77 tags77_6 = (0) := by decide +kernel


theorem score77_13 : fastTagged29 B77 tags77_3 + 0 = (0) := by decide +kernel


theorem score77_14 : fastTagged30 B77 tags77_4 + 0 = (-20827603869147729459087185756160) := by decide +kernel


theorem score77_15 : fastTagged31 B77 tags77_4 + 0 = (0) := by decide +kernel


theorem score77_16 : taggedBlock16 B77 tags77_6 = (-4391173352879470080000000000000) := by decide +kernel


theorem score77_17 : fastTagged37 B77 tags77_3 + 0 = (1517707200435274963844319744000) := by decide +kernel


theorem score77_18 : taggedBlock18 B77 tags77_6 = (0) := by decide +kernel


theorem score77_19 : fastTagged43 B77 tags77_4 + 0 = (-13053778245142793872514072616960) := by decide +kernel


theorem score77_20 : taggedBlock20 B77 tags77_6 = (0) := by decide +kernel


theorem score77_21 : fastTagged48 B77 tags77_3 + 0 = (7897733737752977112546537216000) := by decide +kernel


theorem score77_22 : quadFast49 B77 tags77_2 + 0 = (9458974113589777232234161152000) := by decide +kernel


theorem score77_23 : taggedBlock23 B77 tags77_6 = (0) := by decide +kernel


theorem score77_24 : fastTagged51 B77 tags77_2 + 0 = (-5741593479374495498601611673600) := by decide +kernel


theorem score77_25 : Erdos23Certificate89H8.block25 B77 = (-19017915171929726976000000000000) := by decide +kernel


theorem score77_26 : taggedBlock26 B77 tags77_6 = (0) := by decide +kernel


theorem score77_27 : Erdos23Certificate89H8.compressedBlock27 B77 = (5716061939218498560000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked77 : score (Erdos23Enumeration.matrix 8 0xc084033) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B77 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B77 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B77 x y = Erdos23Certificate89H8Core.B77 y x
    decide +kernel
  rw [acceleratedScoreQuadratic_eq Erdos23Certificate89H8Core.B77 symmetric Erdos23Certificate89H8Core.tags77_2  Erdos23Certificate89H8Core.tags77_3  Erdos23Certificate89H8Core.tags77_4  Erdos23Certificate89H8Core.tags77_6
    Erdos23Certificate89H8Core.tagsOK77_2 Erdos23Certificate89H8Core.labelsOK77_2 Erdos23Certificate89H8Core.tagsOK77_3 Erdos23Certificate89H8Core.labelsOK77_3 Erdos23Certificate89H8Core.tagsOK77_4 Erdos23Certificate89H8Core.labelsOK77_4 Erdos23Certificate89H8Core.tagsOK77_6 Erdos23Certificate89H8Core.labelsOK77_6]
  unfold acceleratedScoreQuadratic
  rw [Erdos23Certificate89H8Core.score77_0, Erdos23Certificate89H8Core.score77_1, Erdos23Certificate89H8Core.score77_2, Erdos23Certificate89H8Core.score77_3, Erdos23Certificate89H8Core.score77_4, Erdos23Certificate89H8Core.score77_5, Erdos23Certificate89H8Core.score77_6, Erdos23Certificate89H8Core.score77_7, Erdos23Certificate89H8Core.score77_8, Erdos23Certificate89H8Core.score77_9, Erdos23Certificate89H8Core.score77_10, Erdos23Certificate89H8Core.score77_11, Erdos23Certificate89H8Core.score77_12, Erdos23Certificate89H8Core.score77_13, Erdos23Certificate89H8Core.score77_14, Erdos23Certificate89H8Core.score77_15, Erdos23Certificate89H8Core.score77_16, Erdos23Certificate89H8Core.score77_17, Erdos23Certificate89H8Core.score77_18, Erdos23Certificate89H8Core.score77_19, Erdos23Certificate89H8Core.score77_20, Erdos23Certificate89H8Core.score77_21, Erdos23Certificate89H8Core.score77_22, Erdos23Certificate89H8Core.score77_23, Erdos23Certificate89H8Core.score77_24, Erdos23Certificate89H8Core.score77_25, Erdos23Certificate89H8Core.score77_26, Erdos23Certificate89H8Core.score77_27]
  decide +kernel

end Erdos23Certificate89H8

