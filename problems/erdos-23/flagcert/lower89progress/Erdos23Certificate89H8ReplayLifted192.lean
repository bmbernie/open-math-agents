import Erdos23Certificate89H7SmallLookup192
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B192 : Matrix 8 := fromRows 8 #[70, 169, 49, 18, 12, 70, 33, 2]

def tags192_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (1, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (1, [1, 5]), (0, [1, 6]), (1, [1, 7]), (0, [2, 3]), (1, [2, 4]), (1, [2, 5]), (0, [2, 6]), (0, [2, 7]), (1, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (1, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK192_2 : checkFootprintTags B192 2 tags192_2 = true := by decide +kernel
theorem labelsOK192_2 : checkTagLabels models2 tags192_2 = true := by decide +kernel

def tags192_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [1, 0, 5]), (3, [0, 1, 6]), (3, [1, 0, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (3, [0, 2, 6]), (1, [0, 2, 7]), (1, [3, 4, 0]), (0, [0, 3, 5]), (1, [0, 6, 3]), (0, [0, 3, 7]), (0, [0, 4, 5]), (1, [0, 6, 4]), (0, [0, 4, 7]), (3, [6, 0, 5]), (0, [0, 5, 7]), (1, [0, 6, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (3, [5, 1, 2]), (0, [1, 2, 6]), (1, [1, 7, 2]), (3, [3, 1, 4]), (3, [1, 3, 5]), (1, [1, 3, 6]), (3, [1, 3, 7]), (1, [1, 5, 4]), (0, [1, 4, 6]), (1, [1, 7, 4]), (3, [5, 1, 6]), (3, [1, 5, 7]), (1, [1, 7, 6]), (3, [4, 2, 3]), (1, [2, 5, 3]), (0, [2, 3, 6]), (0, [2, 3, 7]), (3, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (3, [5, 2, 6]), (1, [2, 5, 7]), (0, [2, 6, 7]), (1, [3, 4, 5]), (1, [3, 4, 6]), (1, [3, 4, 7]), (1, [5, 6, 3]), (0, [3, 5, 7]), (0, [3, 6, 7]), (1, [5, 6, 4]), (0, [4, 5, 7]), (0, [4, 6, 7]), (1, [5, 6, 7])]
theorem tagsOK192_3 : checkFootprintTags B192 3 tags192_3 = true := by decide +kernel
theorem labelsOK192_3 : checkTagLabels models3 tags192_3 = true := by decide +kernel

def tags192_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (30, [0, 5, 1, 2]), (11, [0, 1, 2, 6]), (13, [0, 1, 7, 2]), (13, [1, 3, 4, 0]), (11, [1, 0, 3, 5]), (13, [0, 1, 3, 6]), (11, [1, 0, 3, 7]), (3, [1, 0, 5, 4]), (3, [0, 1, 6, 4]), (3, [1, 0, 7, 4]), (30, [0, 5, 1, 6]), (11, [1, 0, 5, 7]), (13, [0, 1, 7, 6]), (13, [2, 4, 3, 0]), (3, [2, 0, 5, 3]), (3, [0, 2, 6, 3]), (1, [0, 2, 3, 7]), (11, [2, 0, 4, 5]), (13, [0, 2, 4, 6]), (3, [2, 0, 4, 7]), (30, [0, 5, 2, 6]), (3, [2, 0, 5, 7]), (3, [0, 2, 6, 7]), (1, [3, 4, 0, 5]), (12, [0, 3, 4, 6]), (1, [3, 4, 0, 7]), (3, [6, 0, 5, 3]), (0, [0, 3, 5, 7]), (1, [0, 6, 3, 7]), (3, [6, 0, 5, 4]), (0, [0, 4, 5, 7]), (1, [0, 6, 4, 7]), (3, [6, 0, 5, 7]), (13, [3, 4, 2, 1]), (13, [1, 5, 2, 3]), (1, [1, 3, 2, 6]), (3, [1, 3, 7, 2]), (13, [2, 5, 1, 4]), (1, [2, 4, 1, 6]), (12, [1, 2, 4, 7]), (11, [5, 1, 2, 6]), (13, [1, 5, 2, 7]), (1, [1, 7, 2, 6]), (13, [1, 3, 4, 5]), (3, [3, 1, 4, 6]), (13, [1, 3, 4, 7]), (13, [1, 5, 6, 3]), (11, [1, 3, 5, 7]), (3, [1, 3, 7, 6]), (3, [5, 1, 6, 4]), (3, [1, 5, 7, 4]), (1, [1, 7, 4, 6]), (13, [1, 5, 6, 7]), (13, [2, 4, 3, 5]), (3, [4, 2, 3, 6]), (3, [4, 2, 3, 7]), (3, [5, 2, 6, 3]), (1, [2, 5, 3, 7]), (0, [2, 3, 6, 7]), (13, [2, 5, 6, 4]), (3, [2, 4, 5, 7]), (1, [2, 4, 6, 7]), (3, [5, 2, 6, 7]), (12, [3, 5, 6, 4]), (1, [3, 4, 5, 7]), (1, [3, 4, 6, 7]), (1, [5, 6, 3, 7]), (1, [5, 6, 4, 7])]
theorem tagsOK192_4 : checkFootprintTags B192 4 tags192_4 = true := by decide +kernel
theorem labelsOK192_4 : checkTagLabels models4 tags192_4 = true := by decide +kernel

def tags192_6 : List (RootTag 8) := [(3308, [1, 2, 4, 3, 0, 5]), (1260, [0, 3, 4, 2, 1, 6]), (1260, [1, 2, 4, 3, 0, 7]), (3302, [0, 5, 1, 3, 2, 6]), (1118, [1, 2, 0, 5, 3, 7]), (1109, [0, 1, 3, 7, 2, 6]), (3302, [0, 5, 2, 4, 1, 6]), (1182, [1, 2, 0, 5, 4, 7]), (1187, [0, 1, 2, 4, 7, 6]), (3302, [0, 5, 1, 7, 2, 6]), (3298, [1, 6, 3, 4, 0, 5]), (1101, [1, 3, 4, 0, 5, 7]), (1187, [1, 0, 3, 4, 6, 7]), (1118, [1, 6, 0, 5, 3, 7]), (94, [1, 6, 0, 5, 7, 4]), (3298, [2, 6, 4, 3, 0, 5]), (77, [2, 4, 3, 0, 5, 7]), (86, [0, 4, 2, 3, 6, 7]), (30, [0, 5, 2, 6, 3, 7]), (94, [2, 6, 0, 5, 4, 7]), (76, [6, 3, 4, 0, 5, 7]), (1260, [5, 3, 4, 2, 1, 6]), (1260, [1, 2, 4, 3, 5, 7]), (86, [1, 4, 3, 2, 7, 6]), (1109, [1, 5, 2, 6, 3, 7]), (1187, [5, 1, 2, 4, 7, 6]), (1187, [1, 3, 5, 6, 4, 7]), (86, [4, 5, 2, 6, 3, 7])]
theorem tagsOK192_6 : checkFootprintTags B192 6 tags192_6 = true := by decide +kernel
theorem labelsOK192_6 : checkTagLabels models6 tags192_6 = true := by decide +kernel


theorem score192_0 : Erdos23Certificate89H8.block0 B192 = (-21796682915108344320000000000000) := by decide +kernel


theorem score192_1 : fastTagged1 B192 tags192_4 + 0 = (-4760079010879475881408481637120) := by decide +kernel


theorem score192_2 : Erdos23Certificate89H8.independentPairScore B192 + (tg3 B192 tags192_6 + 0) = (0) := by decide +kernel


theorem score192_3 : fastTagged4 B192 tags192_4 + 0 = (1218258403254396846421510200000) := by decide +kernel


theorem score192_4 : taggedBlock4 B192 tags192_6 = (0) := by decide +kernel


theorem score192_5 : Erdos23Certificate89H8.block5 B192 = (419755445261349120000000000000) := by decide +kernel


theorem score192_6 : taggedBlock6 B192 tags192_6 = (-6712487096124902400000000000000) := by decide +kernel


theorem score192_7 : taggedBlock7 B192 tags192_6 = (0) := by decide +kernel


theorem score192_8 : fastTagged15 B192 tags192_4 + 0 = (-676195448011061308457834931840) := by decide +kernel


theorem score192_9 : taggedBlock9 B192 tags192_6 = (-19361029150323463680000000000000) := by decide +kernel


theorem score192_10 : fastTagged21 B192 tags192_4 + 0 = (3955896508658947281194404826880) := by decide +kernel


theorem score192_11 : taggedBlock11 B192 tags192_6 = (5396526625340124185816653056000) := by decide +kernel


theorem score192_12 : taggedBlock12 B192 tags192_6 = (-1650593298619520640000000000000) := by decide +kernel


theorem score192_13 : memoGram29 B192 tags192_3 + 0 = (-1599350035969462368975178118400) := by
  have symm : Symmetric B192 := by
    change ∀ a b : Fin 8, B192 a b = B192 b a
    decide +kernel
  rw [memoGram_eq29, fastTagged_eq29]
  change taggedBlock13 B192 tags192_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq13 B192 symm tags192_3 tagsOK192_3 labelsOK192_3,
    ← Erdos23Certificate89H8.coreBlock13 B192 symm]
  have same : B192 = Erdos23Enumeration.matrix 8 0x509b13 := packedMatrix_eq 8 0x509b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue29_192


theorem score192_14 : fusedGram30 B192 tags192_4 + 0 = (6071788112931450242886607084800) := by decide +kernel


theorem score192_15 : fastTagged31 B192 tags192_4 + 0 = (3960778401374439580429255534080) := by decide +kernel


theorem score192_16 : taggedBlock16 B192 tags192_6 = (-5577348358159411680000000000000) := by decide +kernel


theorem score192_17 : memoGram37 B192 tags192_3 + 0 = (8062614251260187859175073846400) := by
  have symm : Symmetric B192 := by
    change ∀ a b : Fin 8, B192 a b = B192 b a
    decide +kernel
  rw [memoGram_eq37, fastTagged_eq37]
  change taggedBlock17 B192 tags192_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq17 B192 symm tags192_3 tagsOK192_3 labelsOK192_3,
    ← Erdos23Certificate89H8.coreBlock17 B192 symm]
  have same : B192 = Erdos23Enumeration.matrix 8 0x509b13 := packedMatrix_eq 8 0x509b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue37_192


theorem score192_18 : taggedBlock18 B192 tags192_6 = (36899456052786465600000000000000) := by decide +kernel


theorem score192_19 : fastTagged43 B192 tags192_4 + 0 = (-2905712524069701715527830622720) := by decide +kernel


theorem score192_20 : taggedBlock20 B192 tags192_6 = (497919097905102720000000000000) := by decide +kernel


theorem score192_21 : memoGram48 B192 tags192_3 + 0 = (-1844239372157148100623060633600) := by
  have symm : Symmetric B192 := by
    change ∀ a b : Fin 8, B192 a b = B192 b a
    decide +kernel
  rw [memoGram_eq48, fastTagged_eq48]
  change taggedBlock21 B192 tags192_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq21 B192 symm tags192_3 tagsOK192_3 labelsOK192_3,
    ← Erdos23Certificate89H8.coreBlock21 B192 symm]
  have same : B192 = Erdos23Enumeration.matrix 8 0x509b13 := packedMatrix_eq 8 0x509b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue48_192


theorem score192_22 : quadFast49 B192 tags192_2 + 0 = (3718170497484996411317459616000) := by
  have symm : Symmetric B192 := by
    change ∀ a b : Fin 8, B192 a b = B192 b a
    decide +kernel
  rw [quadFast_eq49 B192 symm tags192_2 tagsOK192_2]
  change taggedBlock22 B192 tags192_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq22 B192 symm tags192_2 tagsOK192_2 labelsOK192_2,
    ← Erdos23Certificate89H8.coreBlock22 B192 symm]
  have same : B192 = Erdos23Enumeration.matrix 8 0x509b13 := packedMatrix_eq 8 0x509b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue49_192


theorem score192_23 : taggedBlock23 B192 tags192_6 = (2934247867950611520000000000000) := by decide +kernel


theorem score192_24 : memoGram51 B192 tags192_2 + 0 = (-76228072612401254583496550400) := by
  have symm : Symmetric B192 := by
    change ∀ a b : Fin 8, B192 a b = B192 b a
    decide +kernel
  rw [memoGram_eq51, fastTagged_eq51]
  change taggedBlock24 B192 tags192_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq24 B192 symm tags192_2 tagsOK192_2 labelsOK192_2,
    ← Erdos23Certificate89H8.coreBlock24 B192 symm]
  have same : B192 = Erdos23Enumeration.matrix 8 0x509b13 := packedMatrix_eq 8 0x509b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue51_192


theorem score192_25 : Erdos23Certificate89H8.block25 B192 = (-4502562916642027776000000000000) := by decide +kernel


theorem score192_26 : taggedBlock26 B192 tags192_6 = (0) := by decide +kernel


theorem score192_27 : Erdos23Certificate89H8.compressedBlock27 B192 = (-1781612797975940160000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked192 : score (Erdos23Enumeration.matrix 8 0x509b13) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B192 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B192 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B192 x y = Erdos23Certificate89H8Core.B192 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B192 symmetric Erdos23Certificate89H8Core.tags192_2  Erdos23Certificate89H8Core.tags192_3  Erdos23Certificate89H8Core.tags192_4  Erdos23Certificate89H8Core.tags192_6
    Erdos23Certificate89H8Core.tagsOK192_2 Erdos23Certificate89H8Core.labelsOK192_2 Erdos23Certificate89H8Core.tagsOK192_3 Erdos23Certificate89H8Core.labelsOK192_3 Erdos23Certificate89H8Core.tagsOK192_4 Erdos23Certificate89H8Core.labelsOK192_4 Erdos23Certificate89H8Core.tagsOK192_6 Erdos23Certificate89H8Core.labelsOK192_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score192_0, Erdos23Certificate89H8Core.score192_1, Erdos23Certificate89H8Core.score192_2, Erdos23Certificate89H8Core.score192_3, Erdos23Certificate89H8Core.score192_4, Erdos23Certificate89H8Core.score192_5, Erdos23Certificate89H8Core.score192_6, Erdos23Certificate89H8Core.score192_7, Erdos23Certificate89H8Core.score192_8, Erdos23Certificate89H8Core.score192_9, Erdos23Certificate89H8Core.score192_10, Erdos23Certificate89H8Core.score192_11, Erdos23Certificate89H8Core.score192_12, Erdos23Certificate89H8Core.score192_13, Erdos23Certificate89H8Core.score192_14, Erdos23Certificate89H8Core.score192_15, Erdos23Certificate89H8Core.score192_16, Erdos23Certificate89H8Core.score192_17, Erdos23Certificate89H8Core.score192_18, Erdos23Certificate89H8Core.score192_19, Erdos23Certificate89H8Core.score192_20, Erdos23Certificate89H8Core.score192_21, Erdos23Certificate89H8Core.score192_22, Erdos23Certificate89H8Core.score192_23, Erdos23Certificate89H8Core.score192_24, Erdos23Certificate89H8Core.score192_25, Erdos23Certificate89H8Core.score192_26, Erdos23Certificate89H8Core.score192_27]
  decide +kernel

end Erdos23Certificate89H8
