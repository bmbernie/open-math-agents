import Erdos23Certificate89H7SmallLookup125
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B125 : Matrix 8 := fromRows 8 #[38, 73, 17, 18, 12, 129, 2, 32]

def tags125_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (1, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (1, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (1, [5, 7]), (0, [6, 7])]
theorem tagsOK125_2 : checkFootprintTags B125 2 tags125_2 = true := by decide +kernel
theorem labelsOK125_2 : checkTagLabels models2 tags125_2 = true := by decide +kernel

def tags125_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [0, 1, 5]), (3, [1, 0, 6]), (1, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (1, [3, 4, 0]), (1, [0, 5, 3]), (0, [0, 3, 6]), (0, [0, 3, 7]), (1, [0, 5, 4]), (0, [0, 4, 6]), (0, [0, 4, 7]), (1, [0, 5, 6]), (3, [5, 0, 7]), (0, [0, 6, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (0, [1, 2, 5]), (1, [1, 6, 2]), (0, [1, 2, 7]), (3, [3, 1, 4]), (1, [1, 3, 5]), (3, [1, 3, 6]), (1, [1, 3, 7]), (0, [1, 4, 5]), (1, [1, 6, 4]), (0, [1, 4, 7]), (1, [1, 6, 5]), (1, [5, 7, 1]), (1, [1, 6, 7]), (3, [4, 2, 3]), (0, [2, 3, 5]), (0, [2, 3, 6]), (0, [2, 3, 7]), (1, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (0, [2, 5, 6]), (1, [5, 7, 2]), (0, [2, 6, 7]), (1, [3, 4, 5]), (1, [3, 4, 6]), (1, [3, 4, 7]), (0, [3, 5, 6]), (1, [5, 7, 3]), (0, [3, 6, 7]), (0, [4, 5, 6]), (1, [5, 7, 4]), (0, [4, 6, 7]), (1, [5, 7, 6])]
theorem tagsOK125_3 : checkFootprintTags B125 3 tags125_3 = true := by decide +kernel
theorem labelsOK125_3 : checkTagLabels models3 tags125_3 = true := by decide +kernel

def tags125_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (11, [0, 1, 2, 5]), (13, [0, 1, 6, 2]), (3, [0, 1, 2, 7]), (13, [1, 3, 4, 0]), (13, [0, 1, 3, 5]), (11, [1, 0, 3, 6]), (3, [1, 0, 3, 7]), (3, [0, 1, 5, 4]), (3, [1, 0, 6, 4]), (1, [0, 1, 4, 7]), (13, [0, 1, 6, 5]), (13, [0, 5, 7, 1]), (3, [1, 0, 6, 7]), (13, [2, 4, 3, 0]), (3, [0, 2, 5, 3]), (1, [0, 2, 3, 6]), (1, [0, 2, 3, 7]), (13, [0, 2, 4, 5]), (3, [2, 0, 4, 6]), (3, [2, 0, 4, 7]), (3, [0, 2, 5, 6]), (13, [0, 5, 7, 2]), (1, [0, 2, 6, 7]), (12, [0, 3, 4, 5]), (1, [3, 4, 0, 6]), (1, [3, 4, 0, 7]), (1, [0, 5, 3, 6]), (3, [5, 0, 7, 3]), (0, [0, 3, 6, 7]), (1, [0, 5, 4, 6]), (3, [5, 0, 7, 4]), (0, [0, 4, 6, 7]), (3, [5, 0, 7, 6]), (13, [3, 4, 2, 1]), (1, [1, 3, 2, 5]), (3, [1, 3, 6, 2]), (1, [1, 3, 2, 7]), (1, [2, 4, 1, 5]), (12, [1, 2, 4, 6]), (1, [2, 4, 1, 7]), (1, [1, 6, 2, 5]), (1, [5, 7, 1, 2]), (1, [1, 6, 2, 7]), (3, [3, 1, 4, 5]), (13, [1, 3, 4, 6]), (3, [3, 1, 4, 7]), (3, [1, 3, 6, 5]), (12, [1, 5, 7, 3]), (3, [1, 3, 6, 7]), (1, [1, 6, 4, 5]), (1, [5, 7, 1, 4]), (1, [1, 6, 4, 7]), (12, [1, 5, 7, 6]), (3, [4, 2, 3, 5]), (3, [4, 2, 3, 6]), (3, [4, 2, 3, 7]), (0, [2, 3, 5, 6]), (1, [5, 7, 2, 3]), (0, [2, 3, 6, 7]), (1, [2, 4, 5, 6]), (12, [2, 5, 7, 4]), (1, [2, 4, 6, 7]), (1, [5, 7, 2, 6]), (1, [3, 4, 5, 6]), (12, [3, 5, 7, 4]), (1, [3, 4, 6, 7]), (1, [5, 7, 3, 6]), (1, [5, 7, 4, 6])]
theorem tagsOK125_4 : checkFootprintTags B125 4 tags125_4 = true := by decide +kernel
theorem labelsOK125_4 : checkTagLabels models4 tags125_4 = true := by decide +kernel

def tags125_6 : List (RootTag 8) := [(1260, [0, 3, 4, 2, 1, 5]), (1260, [1, 2, 4, 3, 0, 6]), (236, [0, 3, 4, 2, 1, 7]), (1109, [0, 1, 3, 6, 2, 5]), (1187, [0, 1, 5, 7, 3, 2]), (77, [1, 0, 2, 3, 6, 7]), (1187, [0, 1, 2, 4, 6, 5]), (1187, [0, 2, 5, 7, 4, 1]), (86, [1, 2, 0, 4, 6, 7]), (1187, [0, 1, 5, 7, 6, 2]), (1187, [1, 0, 3, 4, 5, 6]), (1196, [3, 5, 0, 1, 7, 4]), (77, [1, 3, 4, 0, 6, 7]), (1110, [1, 5, 0, 7, 3, 6]), (86, [1, 5, 0, 7, 6, 4]), (86, [0, 4, 2, 3, 5, 6]), (1196, [4, 5, 0, 2, 7, 3]), (13, [2, 4, 3, 0, 6, 7]), (13, [0, 5, 7, 2, 3, 6]), (86, [2, 5, 0, 7, 4, 6]), (76, [5, 3, 4, 0, 7, 6]), (86, [1, 4, 3, 2, 6, 5]), (1185, [3, 4, 5, 7, 2, 1]), (86, [1, 4, 3, 2, 6, 7]), (76, [1, 5, 7, 3, 6, 2]), (1184, [1, 2, 5, 7, 4, 6]), (1185, [1, 3, 5, 7, 4, 6]), (76, [4, 5, 7, 2, 3, 6])]
theorem tagsOK125_6 : checkFootprintTags B125 6 tags125_6 = true := by decide +kernel
theorem labelsOK125_6 : checkTagLabels models6 tags125_6 = true := by decide +kernel


theorem score125_0 : Erdos23Certificate89H8.block0 B125 = (3947430764153479680000000000000) := by decide +kernel


theorem score125_1 : fastTagged1 B125 tags125_4 + 0 = (3000004486520852578074711687360) := by decide +kernel


theorem score125_2 : Erdos23Certificate89H8.independentPairScore B125 + (tg3 B125 tags125_6 + 0) = (-4786979618108608553039509872000) := by decide +kernel


theorem score125_3 : fastTagged4 B125 tags125_4 + 0 = (1113647360900610579197427356160) := by decide +kernel


theorem score125_4 : taggedBlock4 B125 tags125_6 = (0) := by decide +kernel


theorem score125_5 : Erdos23Certificate89H8.block5 B125 = (313789402027664640000000000000) := by decide +kernel


theorem score125_6 : taggedBlock6 B125 tags125_6 = (0) := by decide +kernel


theorem score125_7 : taggedBlock7 B125 tags125_6 = (0) := by decide +kernel


theorem score125_8 : fastTagged15 B125 tags125_4 + 0 = (0) := by decide +kernel


theorem score125_9 : taggedBlock9 B125 tags125_6 = (-20249033788345580064000000000000) := by decide +kernel


theorem score125_10 : fastTagged21 B125 tags125_4 + 0 = (-773732693256153511600897309440) := by decide +kernel


theorem score125_11 : taggedBlock11 B125 tags125_6 = (0) := by decide +kernel


theorem score125_12 : taggedBlock12 B125 tags125_6 = (-5534018296576443033976810656000) := by decide +kernel


theorem score125_13 : memoGram29 B125 tags125_3 + 0 = (3809409650481425962157123414400) := by
  have symm : Symmetric B125 := by
    change ∀ a b : Fin 8, B125 a b = B125 b a
    decide +kernel
  rw [memoGram_eq29, fastTagged_eq29]
  change taggedBlock13 B125 tags125_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq13 B125 symm tags125_3 tagsOK125_3 labelsOK125_3,
    ← Erdos23Certificate89H8.coreBlock13 B125 symm]
  have same : B125 = Erdos23Enumeration.matrix 8 0x4010713 := packedMatrix_eq 8 0x4010713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue29_125


theorem score125_14 : fusedGram30 B125 tags125_4 + 0 = (1755481472901810257988974768640) := by decide +kernel


theorem score125_15 : fastTagged31 B125 tags125_4 + 0 = (-1679206032447958020268146044160) := by decide +kernel


theorem score125_16 : taggedBlock16 B125 tags125_6 = (15688834627498361551782274176000) := by decide +kernel


theorem score125_17 : memoGram37 B125 tags125_3 + 0 = (349482204565252555292881862400) := by
  have symm : Symmetric B125 := by
    change ∀ a b : Fin 8, B125 a b = B125 b a
    decide +kernel
  rw [memoGram_eq37, fastTagged_eq37]
  change taggedBlock17 B125 tags125_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq17 B125 symm tags125_3 tagsOK125_3 labelsOK125_3,
    ← Erdos23Certificate89H8.coreBlock17 B125 symm]
  have same : B125 = Erdos23Enumeration.matrix 8 0x4010713 := packedMatrix_eq 8 0x4010713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue37_125


theorem score125_18 : taggedBlock18 B125 tags125_6 = (11245954492750269600000000000000) := by decide +kernel


theorem score125_19 : fastTagged43 B125 tags125_4 + 0 = (-730576684836548541330565121280) := by decide +kernel


theorem score125_20 : taggedBlock20 B125 tags125_6 = (-7986456807368719680000000000000) := by decide +kernel


theorem score125_21 : memoGram48 B125 tags125_3 + 0 = (4108954978615674359237004508800) := by
  have symm : Symmetric B125 := by
    change ∀ a b : Fin 8, B125 a b = B125 b a
    decide +kernel
  rw [memoGram_eq48, fastTagged_eq48]
  change taggedBlock21 B125 tags125_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq21 B125 symm tags125_3 tagsOK125_3 labelsOK125_3,
    ← Erdos23Certificate89H8.coreBlock21 B125 symm]
  have same : B125 = Erdos23Enumeration.matrix 8 0x4010713 := packedMatrix_eq 8 0x4010713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue48_125


theorem score125_22 : quadFast49 B125 tags125_2 + 0 = (2294886841386143597827353504000) := by
  have symm : Symmetric B125 := by
    change ∀ a b : Fin 8, B125 a b = B125 b a
    decide +kernel
  rw [quadFast_eq49 B125 symm tags125_2 tagsOK125_2]
  change taggedBlock22 B125 tags125_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq22 B125 symm tags125_2 tagsOK125_2 labelsOK125_2,
    ← Erdos23Certificate89H8.coreBlock22 B125 symm]
  have same : B125 = Erdos23Enumeration.matrix 8 0x4010713 := packedMatrix_eq 8 0x4010713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue49_125


theorem score125_23 : taggedBlock23 B125 tags125_6 = (0) := by decide +kernel


theorem score125_24 : memoGram51 B125 tags125_2 + 0 = (-467710174964493092671513689600) := by
  have symm : Symmetric B125 := by
    change ∀ a b : Fin 8, B125 a b = B125 b a
    decide +kernel
  rw [memoGram_eq51, fastTagged_eq51]
  change taggedBlock24 B125 tags125_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq24 B125 symm tags125_2 tagsOK125_2 labelsOK125_2,
    ← Erdos23Certificate89H8.coreBlock24 B125 symm]
  have same : B125 = Erdos23Enumeration.matrix 8 0x4010713 := packedMatrix_eq 8 0x4010713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue51_125


theorem score125_25 : Erdos23Certificate89H8.block25 B125 = (-6347405120437446912000000000000) := by decide +kernel


theorem score125_26 : taggedBlock26 B125 tags125_6 = (0) := by decide +kernel


theorem score125_27 : Erdos23Certificate89H8.compressedBlock27 B125 = (804283442065857600000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked125 : score (Erdos23Enumeration.matrix 8 0x4010713) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B125 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B125 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B125 x y = Erdos23Certificate89H8Core.B125 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B125 symmetric Erdos23Certificate89H8Core.tags125_2  Erdos23Certificate89H8Core.tags125_3  Erdos23Certificate89H8Core.tags125_4  Erdos23Certificate89H8Core.tags125_6
    Erdos23Certificate89H8Core.tagsOK125_2 Erdos23Certificate89H8Core.labelsOK125_2 Erdos23Certificate89H8Core.tagsOK125_3 Erdos23Certificate89H8Core.labelsOK125_3 Erdos23Certificate89H8Core.tagsOK125_4 Erdos23Certificate89H8Core.labelsOK125_4 Erdos23Certificate89H8Core.tagsOK125_6 Erdos23Certificate89H8Core.labelsOK125_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score125_0, Erdos23Certificate89H8Core.score125_1, Erdos23Certificate89H8Core.score125_2, Erdos23Certificate89H8Core.score125_3, Erdos23Certificate89H8Core.score125_4, Erdos23Certificate89H8Core.score125_5, Erdos23Certificate89H8Core.score125_6, Erdos23Certificate89H8Core.score125_7, Erdos23Certificate89H8Core.score125_8, Erdos23Certificate89H8Core.score125_9, Erdos23Certificate89H8Core.score125_10, Erdos23Certificate89H8Core.score125_11, Erdos23Certificate89H8Core.score125_12, Erdos23Certificate89H8Core.score125_13, Erdos23Certificate89H8Core.score125_14, Erdos23Certificate89H8Core.score125_15, Erdos23Certificate89H8Core.score125_16, Erdos23Certificate89H8Core.score125_17, Erdos23Certificate89H8Core.score125_18, Erdos23Certificate89H8Core.score125_19, Erdos23Certificate89H8Core.score125_20, Erdos23Certificate89H8Core.score125_21, Erdos23Certificate89H8Core.score125_22, Erdos23Certificate89H8Core.score125_23, Erdos23Certificate89H8Core.score125_24, Erdos23Certificate89H8Core.score125_25, Erdos23Certificate89H8Core.score125_26, Erdos23Certificate89H8Core.score125_27]
  decide +kernel

end Erdos23Certificate89H8
