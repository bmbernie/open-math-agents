import Erdos23Certificate89H7SmallLookup188
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B188 : Matrix 8 := fromRows 8 #[6, 41, 241, 82, 12, 6, 12, 4]

def tags188_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (1, [2, 5]), (1, [2, 6]), (1, [2, 7]), (1, [3, 4]), (0, [3, 5]), (1, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK188_2 : checkFootprintTags B188 2 tags188_2 = true := by decide +kernel
theorem labelsOK188_2 : checkTagLabels models2 tags188_2 = true := by decide +kernel

def tags188_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [1, 0, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (3, [2, 0, 6]), (3, [2, 0, 7]), (1, [3, 4, 0]), (0, [0, 3, 5]), (1, [3, 6, 0]), (0, [0, 3, 7]), (0, [0, 4, 5]), (0, [0, 4, 6]), (0, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (0, [0, 6, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (3, [5, 1, 2]), (1, [2, 6, 1]), (1, [2, 7, 1]), (3, [3, 1, 4]), (3, [1, 3, 5]), (3, [3, 1, 6]), (1, [1, 3, 7]), (1, [1, 5, 4]), (0, [1, 4, 6]), (0, [1, 4, 7]), (1, [1, 5, 6]), (1, [1, 5, 7]), (0, [1, 6, 7]), (3, [4, 2, 3]), (1, [2, 5, 3]), (3, [6, 2, 3]), (1, [2, 7, 3]), (3, [2, 4, 5]), (3, [2, 4, 6]), (3, [2, 4, 7]), (3, [2, 5, 6]), (3, [2, 5, 7]), (3, [2, 6, 7]), (1, [3, 4, 5]), (3, [3, 4, 6]), (1, [3, 4, 7]), (1, [3, 6, 5]), (0, [3, 5, 7]), (1, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK188_3 : checkFootprintTags B188 3 tags188_3 = true := by decide +kernel
theorem labelsOK188_3 : checkTagLabels models3 tags188_3 = true := by decide +kernel

def tags188_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (30, [0, 5, 1, 2]), (13, [0, 2, 6, 1]), (13, [0, 2, 7, 1]), (13, [1, 3, 4, 0]), (11, [1, 0, 3, 5]), (13, [1, 3, 6, 0]), (3, [1, 0, 3, 7]), (3, [1, 0, 5, 4]), (1, [0, 1, 4, 6]), (1, [0, 1, 4, 7]), (3, [1, 0, 5, 6]), (3, [1, 0, 5, 7]), (1, [0, 1, 6, 7]), (13, [2, 4, 3, 0]), (3, [2, 0, 5, 3]), (13, [2, 6, 3, 0]), (3, [2, 0, 7, 3]), (11, [2, 0, 4, 5]), (11, [2, 0, 4, 6]), (11, [2, 0, 4, 7]), (11, [2, 0, 5, 6]), (11, [2, 0, 5, 7]), (11, [2, 0, 6, 7]), (1, [3, 4, 0, 5]), (3, [3, 4, 6, 0]), (1, [3, 4, 0, 7]), (1, [3, 6, 0, 5]), (0, [0, 3, 5, 7]), (1, [3, 6, 0, 7]), (0, [0, 4, 5, 6]), (0, [0, 4, 5, 7]), (0, [0, 4, 6, 7]), (0, [0, 5, 6, 7]), (13, [3, 4, 2, 1]), (13, [1, 5, 2, 3]), (13, [3, 6, 2, 1]), (12, [1, 2, 7, 3]), (13, [2, 5, 1, 4]), (3, [2, 4, 6, 1]), (3, [2, 4, 7, 1]), (13, [2, 5, 1, 6]), (13, [2, 5, 1, 7]), (3, [2, 6, 7, 1]), (13, [1, 3, 4, 5]), (11, [3, 1, 4, 6]), (3, [3, 1, 4, 7]), (13, [1, 3, 6, 5]), (3, [1, 3, 5, 7]), (3, [3, 1, 6, 7]), (1, [1, 5, 4, 6]), (1, [1, 5, 4, 7]), (0, [1, 4, 6, 7]), (1, [1, 5, 6, 7]), (13, [2, 4, 3, 5]), (30, [2, 3, 4, 6]), (13, [2, 4, 3, 7]), (13, [2, 6, 3, 5]), (3, [2, 5, 7, 3]), (13, [2, 6, 3, 7]), (11, [2, 4, 5, 6]), (11, [2, 4, 5, 7]), (11, [2, 4, 6, 7]), (11, [2, 5, 6, 7]), (3, [3, 4, 6, 5]), (1, [3, 4, 5, 7]), (3, [3, 4, 6, 7]), (1, [3, 6, 5, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK188_4 : checkFootprintTags B188 4 tags188_4 = true := by decide +kernel
theorem labelsOK188_4 : checkTagLabels models4 tags188_4 = true := by decide +kernel

def tags188_6 : List (RootTag 8) := [(3308, [1, 2, 4, 3, 0, 5]), (3308, [2, 3, 1, 0, 4, 6]), (1260, [2, 1, 3, 4, 0, 7]), (3308, [1, 2, 6, 3, 0, 5]), (1182, [1, 2, 0, 5, 7, 3]), (1260, [2, 1, 3, 6, 0, 7]), (1118, [2, 1, 0, 5, 4, 6]), (1118, [2, 1, 0, 5, 4, 7]), (1101, [2, 0, 1, 4, 6, 7]), (1118, [2, 1, 0, 5, 6, 7]), (1109, [1, 3, 4, 6, 0, 5]), (77, [1, 3, 4, 0, 5, 7]), (77, [3, 1, 0, 4, 6, 7]), (77, [1, 3, 6, 0, 5, 7]), (3, [1, 0, 5, 4, 6, 7]), (1118, [2, 3, 4, 6, 0, 5]), (1101, [2, 4, 3, 0, 5, 7]), (1118, [2, 3, 4, 6, 0, 7]), (1101, [2, 6, 3, 0, 5, 7]), (1099, [2, 0, 4, 5, 6, 7]), (3, [3, 4, 6, 0, 5, 7]), (3308, [2, 3, 1, 5, 4, 6]), (1260, [2, 1, 3, 4, 5, 7]), (1182, [2, 3, 4, 6, 1, 7]), (1260, [2, 1, 3, 6, 5, 7]), (1101, [2, 5, 1, 4, 6, 7]), (77, [3, 1, 5, 4, 6, 7]), (1118, [2, 3, 4, 6, 5, 7])]
theorem tagsOK188_6 : checkFootprintTags B188 6 tags188_6 = true := by decide +kernel
theorem labelsOK188_6 : checkTagLabels models6 tags188_6 = true := by decide +kernel


theorem score188_0 : Erdos23Certificate89H8.block0 B188 = (-21796682915108344320000000000000) := by decide +kernel


theorem score188_1 : fastTagged1 B188 tags188_4 + 0 = (12027599572218350524347023942400) := by decide +kernel


theorem score188_2 : Erdos23Certificate89H8.independentPairScore B188 + (tg3 B188 tags188_6 + 0) = (0) := by decide +kernel


theorem score188_3 : fastTagged4 B188 tags188_4 + 0 = (1804580324743239904057009317120) := by decide +kernel


theorem score188_4 : taggedBlock4 B188 tags188_6 = (0) := by decide +kernel


theorem score188_5 : Erdos23Certificate89H8.block5 B188 = (-361333250819735040000000000000) := by decide +kernel


theorem score188_6 : taggedBlock6 B188 tags188_6 = (-40848031391077532160000000000000) := by decide +kernel


theorem score188_7 : taggedBlock7 B188 tags188_6 = (0) := by decide +kernel


theorem score188_8 : fastTagged15 B188 tags188_4 + 0 = (-37963435739755278430802156820480) := by decide +kernel


theorem score188_9 : taggedBlock9 B188 tags188_6 = (28278963869304234240000000000000) := by decide +kernel


theorem score188_10 : fastTagged21 B188 tags188_4 + 0 = (-18159812734139395474629576453120) := by decide +kernel


theorem score188_11 : taggedBlock11 B188 tags188_6 = (0) := by decide +kernel


theorem score188_12 : taggedBlock12 B188 tags188_6 = (0) := by decide +kernel


theorem score188_13 : memoGram29 B188 tags188_3 + 0 = (-13781066167114881945923112192000) := by
  have symm : Symmetric B188 := by
    change ∀ a b : Fin 8, B188 a b = B188 b a
    decide +kernel
  rw [memoGram_eq29, fastTagged_eq29]
  change taggedBlock13 B188 tags188_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq13 B188 symm tags188_3 tagsOK188_3 labelsOK188_3,
    ← Erdos23Certificate89H8.coreBlock13 B188 symm]
  have same : B188 = Erdos23Enumeration.matrix 8 0x861b13 := packedMatrix_eq 8 0x861b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue29_188


theorem score188_14 : fusedGram30 B188 tags188_4 + 0 = (30901415607684845559506250178560) := by decide +kernel


theorem score188_15 : fastTagged31 B188 tags188_4 + 0 = (9300821127339280009545625689600) := by decide +kernel


theorem score188_16 : taggedBlock16 B188 tags188_6 = (-1261731572388080640000000000000) := by decide +kernel


theorem score188_17 : memoGram37 B188 tags188_3 + 0 = (7541953141190452460022972902400) := by
  have symm : Symmetric B188 := by
    change ∀ a b : Fin 8, B188 a b = B188 b a
    decide +kernel
  rw [memoGram_eq37, fastTagged_eq37]
  change taggedBlock17 B188 tags188_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq17 B188 symm tags188_3 tagsOK188_3 labelsOK188_3,
    ← Erdos23Certificate89H8.coreBlock17 B188 symm]
  have same : B188 = Erdos23Enumeration.matrix 8 0x861b13 := packedMatrix_eq 8 0x861b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue37_188


theorem score188_18 : taggedBlock18 B188 tags188_6 = (-8370065231789184000000000000000) := by decide +kernel


theorem score188_19 : fastTagged43 B188 tags188_4 + 0 = (-17525022015920854513143849315840) := by decide +kernel


theorem score188_20 : taggedBlock20 B188 tags188_6 = (31456419067464652800000000000000) := by decide +kernel


theorem score188_21 : memoGram48 B188 tags188_3 + 0 = (9207540953114102436204874214400) := by
  have symm : Symmetric B188 := by
    change ∀ a b : Fin 8, B188 a b = B188 b a
    decide +kernel
  rw [memoGram_eq48, fastTagged_eq48]
  change taggedBlock21 B188 tags188_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq21 B188 symm tags188_3 tagsOK188_3 labelsOK188_3,
    ← Erdos23Certificate89H8.coreBlock21 B188 symm]
  have same : B188 = Erdos23Enumeration.matrix 8 0x861b13 := packedMatrix_eq 8 0x861b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue48_188


theorem score188_22 : quadFast49 B188 tags188_2 + 0 = (1142726160999207242099892096000) := by
  have symm : Symmetric B188 := by
    change ∀ a b : Fin 8, B188 a b = B188 b a
    decide +kernel
  rw [quadFast_eq49 B188 symm tags188_2 tagsOK188_2]
  change taggedBlock22 B188 tags188_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq22 B188 symm tags188_2 tagsOK188_2 labelsOK188_2,
    ← Erdos23Certificate89H8.coreBlock22 B188 symm]
  have same : B188 = Erdos23Enumeration.matrix 8 0x861b13 := packedMatrix_eq 8 0x861b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue49_188


theorem score188_23 : taggedBlock23 B188 tags188_6 = (16767130674003494400000000000000) := by decide +kernel


theorem score188_24 : memoGram51 B188 tags188_2 + 0 = (-1224204811119268576756458854400) := by
  have symm : Symmetric B188 := by
    change ∀ a b : Fin 8, B188 a b = B188 b a
    decide +kernel
  rw [memoGram_eq51, fastTagged_eq51]
  change taggedBlock24 B188 tags188_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq24 B188 symm tags188_2 tagsOK188_2 labelsOK188_2,
    ← Erdos23Certificate89H8.coreBlock24 B188 symm]
  have same : B188 = Erdos23Enumeration.matrix 8 0x861b13 := packedMatrix_eq 8 0x861b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue51_188


theorem score188_25 : Erdos23Certificate89H8.block25 B188 = (9373064352973009920000000000000) := by decide +kernel


theorem score188_26 : taggedBlock26 B188 tags188_6 = (-7872615702761040000000000000000) := by decide +kernel


theorem score188_27 : Erdos23Certificate89H8.compressedBlock27 B188 = (11202220999741020480000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked188 : score (Erdos23Enumeration.matrix 8 0x861b13) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B188 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B188 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B188 x y = Erdos23Certificate89H8Core.B188 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B188 symmetric Erdos23Certificate89H8Core.tags188_2  Erdos23Certificate89H8Core.tags188_3  Erdos23Certificate89H8Core.tags188_4  Erdos23Certificate89H8Core.tags188_6
    Erdos23Certificate89H8Core.tagsOK188_2 Erdos23Certificate89H8Core.labelsOK188_2 Erdos23Certificate89H8Core.tagsOK188_3 Erdos23Certificate89H8Core.labelsOK188_3 Erdos23Certificate89H8Core.tagsOK188_4 Erdos23Certificate89H8Core.labelsOK188_4 Erdos23Certificate89H8Core.tagsOK188_6 Erdos23Certificate89H8Core.labelsOK188_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score188_0, Erdos23Certificate89H8Core.score188_1, Erdos23Certificate89H8Core.score188_2, Erdos23Certificate89H8Core.score188_3, Erdos23Certificate89H8Core.score188_4, Erdos23Certificate89H8Core.score188_5, Erdos23Certificate89H8Core.score188_6, Erdos23Certificate89H8Core.score188_7, Erdos23Certificate89H8Core.score188_8, Erdos23Certificate89H8Core.score188_9, Erdos23Certificate89H8Core.score188_10, Erdos23Certificate89H8Core.score188_11, Erdos23Certificate89H8Core.score188_12, Erdos23Certificate89H8Core.score188_13, Erdos23Certificate89H8Core.score188_14, Erdos23Certificate89H8Core.score188_15, Erdos23Certificate89H8Core.score188_16, Erdos23Certificate89H8Core.score188_17, Erdos23Certificate89H8Core.score188_18, Erdos23Certificate89H8Core.score188_19, Erdos23Certificate89H8Core.score188_20, Erdos23Certificate89H8Core.score188_21, Erdos23Certificate89H8Core.score188_22, Erdos23Certificate89H8Core.score188_23, Erdos23Certificate89H8Core.score188_24, Erdos23Certificate89H8Core.score188_25, Erdos23Certificate89H8Core.score188_26, Erdos23Certificate89H8Core.score188_27]
  decide +kernel

end Erdos23Certificate89H8
