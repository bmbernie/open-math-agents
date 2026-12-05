import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B14 : Matrix 8 := fromRows 8 #[114, 1, 136, 4, 1, 1, 1, 4]

def tags14_2 : List (RootTag 8) := [(1, [0, 1]), (0, [0, 2]), (0, [0, 3]), (1, [0, 4]), (1, [0, 5]), (1, [0, 6]), (0, [0, 7]), (0, [1, 2]), (0, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (1, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK14_2 : checkFootprintTags B14 2 tags14_2 = true := by decide +kernel
theorem labelsOK14_2 : checkTagLabels models2 tags14_2 = true := by decide +kernel

def tags14_3 : List (RootTag 8) := [(1, [0, 1, 2]), (1, [0, 1, 3]), (3, [0, 1, 4]), (3, [0, 1, 5]), (3, [0, 1, 6]), (1, [0, 1, 7]), (1, [2, 3, 0]), (1, [0, 4, 2]), (1, [0, 5, 2]), (1, [0, 6, 2]), (1, [2, 7, 0]), (1, [0, 4, 3]), (1, [0, 5, 3]), (1, [0, 6, 3]), (0, [0, 3, 7]), (3, [0, 4, 5]), (3, [0, 4, 6]), (1, [0, 4, 7]), (3, [0, 5, 6]), (1, [0, 5, 7]), (1, [0, 6, 7]), (1, [2, 3, 1]), (0, [1, 2, 4]), (0, [1, 2, 5]), (0, [1, 2, 6]), (1, [2, 7, 1]), (0, [1, 3, 4]), (0, [1, 3, 5]), (0, [1, 3, 6]), (0, [1, 3, 7]), (0, [1, 4, 5]), (0, [1, 4, 6]), (0, [1, 4, 7]), (0, [1, 5, 6]), (0, [1, 5, 7]), (0, [1, 6, 7]), (1, [2, 3, 4]), (1, [2, 3, 5]), (1, [2, 3, 6]), (3, [2, 3, 7]), (0, [2, 4, 5]), (0, [2, 4, 6]), (1, [2, 7, 4]), (0, [2, 5, 6]), (1, [2, 7, 5]), (1, [2, 7, 6]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK14_3 : checkFootprintTags B14 3 tags14_3 = true := by decide +kernel
theorem labelsOK14_3 : checkTagLabels models3 tags14_3 = true := by decide +kernel

def tags14_4 : List (RootTag 8) := [(12, [0, 2, 3, 1]), (3, [0, 1, 4, 2]), (3, [0, 1, 5, 2]), (3, [0, 1, 6, 2]), (12, [0, 2, 7, 1]), (3, [0, 1, 4, 3]), (3, [0, 1, 5, 3]), (3, [0, 1, 6, 3]), (1, [0, 1, 3, 7]), (11, [0, 1, 4, 5]), (11, [0, 1, 4, 6]), (3, [0, 1, 4, 7]), (11, [0, 1, 5, 6]), (3, [0, 1, 5, 7]), (3, [0, 1, 6, 7]), (12, [0, 2, 3, 4]), (12, [0, 2, 3, 5]), (12, [0, 2, 3, 6]), (3, [2, 3, 7, 0]), (3, [0, 4, 5, 2]), (3, [0, 4, 6, 2]), (12, [0, 2, 7, 4]), (3, [0, 5, 6, 2]), (12, [0, 2, 7, 5]), (12, [0, 2, 7, 6]), (3, [0, 4, 5, 3]), (3, [0, 4, 6, 3]), (1, [0, 4, 3, 7]), (3, [0, 5, 6, 3]), (1, [0, 5, 3, 7]), (1, [0, 6, 3, 7]), (11, [0, 4, 5, 6]), (3, [0, 4, 5, 7]), (3, [0, 4, 6, 7]), (3, [0, 5, 6, 7]), (1, [2, 3, 1, 4]), (1, [2, 3, 1, 5]), (1, [2, 3, 1, 6]), (3, [2, 3, 7, 1]), (0, [1, 2, 4, 5]), (0, [1, 2, 4, 6]), (1, [2, 7, 1, 4]), (0, [1, 2, 5, 6]), (1, [2, 7, 1, 5]), (1, [2, 7, 1, 6]), (0, [1, 3, 4, 5]), (0, [1, 3, 4, 6]), (0, [1, 3, 4, 7]), (0, [1, 3, 5, 6]), (0, [1, 3, 5, 7]), (0, [1, 3, 6, 7]), (0, [1, 4, 5, 6]), (0, [1, 4, 5, 7]), (0, [1, 4, 6, 7]), (0, [1, 5, 6, 7]), (1, [2, 3, 4, 5]), (1, [2, 3, 4, 6]), (3, [2, 3, 7, 4]), (1, [2, 3, 5, 6]), (3, [2, 3, 7, 5]), (3, [2, 3, 7, 6]), (0, [2, 4, 5, 6]), (1, [2, 7, 4, 5]), (1, [2, 7, 4, 6]), (1, [2, 7, 5, 6]), (0, [3, 4, 5, 6]), (0, [3, 4, 5, 7]), (0, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK14_4 : checkFootprintTags B14 4 tags14_4 = true := by decide +kernel
theorem labelsOK14_4 : checkTagLabels models4 tags14_4 = true := by decide +kernel

def tags14_6 : List (RootTag 8) := [(1100, [0, 2, 3, 1, 4, 5]), (1100, [0, 2, 3, 1, 4, 6]), (1108, [0, 2, 3, 7, 1, 4]), (1100, [0, 2, 3, 1, 5, 6]), (1108, [0, 2, 3, 7, 1, 5]), (1108, [0, 2, 3, 7, 1, 6]), (75, [0, 1, 4, 5, 6, 2]), (1100, [0, 2, 7, 1, 4, 5]), (1100, [0, 2, 7, 1, 4, 6]), (1100, [0, 2, 7, 1, 5, 6]), (75, [0, 1, 4, 5, 6, 3]), (11, [0, 1, 4, 5, 3, 7]), (11, [0, 1, 4, 6, 3, 7]), (11, [0, 1, 5, 6, 3, 7]), (75, [0, 1, 4, 5, 6, 7]), (1100, [0, 2, 3, 4, 5, 6]), (1108, [0, 2, 3, 7, 4, 5]), (1108, [0, 2, 3, 7, 4, 6]), (1108, [0, 2, 3, 7, 5, 6]), (1100, [0, 2, 7, 4, 5, 6]), (11, [0, 4, 5, 6, 3, 7]), (1, [2, 3, 1, 4, 5, 6]), (3, [2, 3, 7, 1, 4, 5]), (3, [2, 3, 7, 1, 4, 6]), (3, [2, 3, 7, 1, 5, 6]), (1, [2, 7, 1, 4, 5, 6]), (0, [1, 3, 4, 5, 6, 7]), (3, [2, 3, 7, 4, 5, 6])]
theorem tagsOK14_6 : checkFootprintTags B14 6 tags14_6 = true := by decide +kernel
theorem labelsOK14_6 : checkTagLabels models6 tags14_6 = true := by decide +kernel


theorem score14_0 : Erdos23Certificate89H8.block0 B14 = (29691544443415303680000000000000) := by decide +kernel


theorem score14_1 : fastTagged1 B14 tags14_4 + 0 = (6820409264171189568272455680000) := by decide +kernel


theorem score14_2 : Erdos23Certificate89H8.independentPairScore B14 + (tg3 B14 tags14_6 + 0) = (-57134088750636817920000000000000) := by decide +kernel


theorem score14_3 : fastTagged4 B14 tags14_4 + 0 = (7514307311882142348317790846720) := by decide +kernel


theorem score14_4 : taggedBlock4 B14 tags14_6 = (0) := by decide +kernel


theorem score14_5 : Erdos23Certificate89H8.block5 B14 = (-2225052123468894720000000000000) := by decide +kernel


theorem score14_6 : taggedBlock6 B14 tags14_6 = (-26017754942309518080000000000000) := by decide +kernel


theorem score14_7 : taggedBlock7 B14 tags14_6 = (0) := by decide +kernel


theorem score14_8 : fastTagged15 B14 tags14_4 + 0 = (0) := by decide +kernel


theorem score14_9 : taggedBlock9 B14 tags14_6 = (0) := by decide +kernel


theorem score14_10 : fastTagged21 B14 tags14_4 + 0 = (0) := by decide +kernel


theorem score14_11 : taggedBlock11 B14 tags14_6 = (70605888859227863079802676736000) := by decide +kernel


theorem score14_12 : taggedBlock12 B14 tags14_6 = (0) := by decide +kernel


theorem score14_13 : fastTagged29 B14 tags14_3 + 0 = (0) := by decide +kernel


theorem score14_14 : fastTagged30 B14 tags14_4 + 0 = (22332441908135508007302564341760) := by decide +kernel


theorem score14_15 : fastTagged31 B14 tags14_4 + 0 = (13903100960014157299573586319360) := by decide +kernel


theorem score14_16 : taggedBlock16 B14 tags14_6 = (-50924225944651693679380177920000) := by decide +kernel


theorem score14_17 : fastTagged37 B14 tags14_3 + 0 = (-34286762510553634986299046220800) := by decide +kernel


theorem score14_18 : taggedBlock18 B14 tags14_6 = (-24125744544823595520000000000000) := by decide +kernel


theorem score14_19 : fastTagged43 B14 tags14_4 + 0 = (30599457234942082061122165094400) := by decide +kernel


theorem score14_20 : taggedBlock20 B14 tags14_6 = (0) := by decide +kernel


theorem score14_21 : fastTagged48 B14 tags14_3 + 0 = (-13306356407542635957582034156800) := by decide +kernel


theorem score14_22 : fastTagged49 B14 tags14_2 + 0 = (-464238277843305449202763968000) := by decide +kernel


theorem score14_23 : taggedBlock23 B14 tags14_6 = (0) := by decide +kernel


theorem score14_24 : fastTagged51 B14 tags14_2 + 0 = (621614744156852684562822220800) := by decide +kernel


theorem score14_25 : Erdos23Certificate89H8.block25 B14 = (25684314082781131008000000000000) := by decide +kernel


theorem score14_26 : taggedBlock26 B14 tags14_6 = (0) := by decide +kernel


theorem score14_27 : Erdos23Certificate89H8.compressedBlock27 B14 = (572257720738630080000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked14 : score (Erdos23Enumeration.matrix 8 0x808461) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B14 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B14 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B14 x y = Erdos23Certificate89H8Core.B14 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B14 symmetric Erdos23Certificate89H8Core.tags14_2  Erdos23Certificate89H8Core.tags14_3  Erdos23Certificate89H8Core.tags14_4  Erdos23Certificate89H8Core.tags14_6
    Erdos23Certificate89H8Core.tagsOK14_2 Erdos23Certificate89H8Core.labelsOK14_2 Erdos23Certificate89H8Core.tagsOK14_3 Erdos23Certificate89H8Core.labelsOK14_3 Erdos23Certificate89H8Core.tagsOK14_4 Erdos23Certificate89H8Core.labelsOK14_4 Erdos23Certificate89H8Core.tagsOK14_6 Erdos23Certificate89H8Core.labelsOK14_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score14_0, Erdos23Certificate89H8Core.score14_1, Erdos23Certificate89H8Core.score14_2, Erdos23Certificate89H8Core.score14_3, Erdos23Certificate89H8Core.score14_4, Erdos23Certificate89H8Core.score14_5, Erdos23Certificate89H8Core.score14_6, Erdos23Certificate89H8Core.score14_7, Erdos23Certificate89H8Core.score14_8, Erdos23Certificate89H8Core.score14_9, Erdos23Certificate89H8Core.score14_10, Erdos23Certificate89H8Core.score14_11, Erdos23Certificate89H8Core.score14_12, Erdos23Certificate89H8Core.score14_13, Erdos23Certificate89H8Core.score14_14, Erdos23Certificate89H8Core.score14_15, Erdos23Certificate89H8Core.score14_16, Erdos23Certificate89H8Core.score14_17, Erdos23Certificate89H8Core.score14_18, Erdos23Certificate89H8Core.score14_19, Erdos23Certificate89H8Core.score14_20, Erdos23Certificate89H8Core.score14_21, Erdos23Certificate89H8Core.score14_22, Erdos23Certificate89H8Core.score14_23, Erdos23Certificate89H8Core.score14_24, Erdos23Certificate89H8Core.score14_25, Erdos23Certificate89H8Core.score14_26, Erdos23Certificate89H8Core.score14_27]
  decide +kernel

end Erdos23Certificate89H8
