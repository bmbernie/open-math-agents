import Erdos23Certificate89H8PackedBridge
import Erdos23Certificate89H8CompressedPair
import Erdos23Certificate89H8CompressedPlain
import Erdos23Certificate89H8CoreSlimHalf1Proof
import Erdos23Certificate89H8CoreSlimHalf4Proof
import Erdos23Certificate89H8CoreSlimHalf15Proof
import Erdos23Certificate89H8CoreSlimHalf21Proof
import Erdos23Certificate89H8CoreMemo29Proof
import Erdos23Certificate89H8CoreSlimHalf30Proof
import Erdos23Certificate89H8CoreSlimHalf31Proof
import Erdos23Certificate89H8CoreMemo37Proof
import Erdos23Certificate89H8CoreSlimHalf43Proof
import Erdos23Certificate89H8CoreMemo48Proof
import Erdos23Certificate89H8CoreQuadFast49
import Erdos23Certificate89H8CoreMemo51Proof

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

def acceleratedScoreSlim (B : AdjMatrix 8) (t2 : List (RootTag 8)) (t3 : List (RootTag 8)) (t4 : List (RootTag 8)) (t6 : List (RootTag 8)) : ℤ :=
  block0 B + ((Erdos23Certificate89H8Core.slimHalf1 B t4 + 0) + ((independentPairScore B + (Erdos23Certificate89H8Core.tg3 B t6 + 0)) + ((Erdos23Certificate89H8Core.slimHalf4 B t4 + 0) + (Erdos23Certificate89H8Core.taggedBlock4 B t6 + (block5 B + (Erdos23Certificate89H8Core.taggedBlock6 B t6 + (Erdos23Certificate89H8Core.taggedBlock7 B t6 + ((Erdos23Certificate89H8Core.slimHalf15 B t4 + 0) + (Erdos23Certificate89H8Core.taggedBlock9 B t6 + ((Erdos23Certificate89H8Core.slimHalf21 B t4 + 0) + (Erdos23Certificate89H8Core.taggedBlock11 B t6 + (Erdos23Certificate89H8Core.taggedBlock12 B t6 + ((Erdos23Certificate89H8Core.memoGram29 B t3 + 0) + ((Erdos23Certificate89H8Core.slimHalf30 B t4 + 0) + ((Erdos23Certificate89H8Core.slimHalf31 B t4 + 0) + (Erdos23Certificate89H8Core.taggedBlock16 B t6 + ((Erdos23Certificate89H8Core.memoGram37 B t3 + 0) + (Erdos23Certificate89H8Core.taggedBlock18 B t6 + ((Erdos23Certificate89H8Core.slimHalf43 B t4 + 0) + (Erdos23Certificate89H8Core.taggedBlock20 B t6 + ((Erdos23Certificate89H8Core.memoGram48 B t3 + 0) + ((Erdos23Certificate89H8Core.quadFast49 B t2 + 0) + (Erdos23Certificate89H8Core.taggedBlock23 B t6 + ((Erdos23Certificate89H8Core.memoGram51 B t2 + 0) + (block25 B + (Erdos23Certificate89H8Core.taggedBlock26 B t6 + (compressedBlock27 B)))))))))))))))))))))))))))

theorem acceleratedScoreSlim_eq (B : AdjMatrix 8) (symm : Symmetric B) (t2 : List (RootTag 8)) (t3 : List (RootTag 8)) (t4 : List (RootTag 8)) (t6 : List (RootTag 8))
    (ok2 : checkFootprintTags B 2 t2 = true)
    (valid2 : checkTagLabels Erdos23Certificate89H8Core.models2 t2 = true)
    (ok3 : checkFootprintTags B 3 t3 = true)
    (valid3 : checkTagLabels Erdos23Certificate89H8Core.models3 t3 = true)
    (ok4 : checkFootprintTags B 4 t4 = true)
    (valid4 : checkTagLabels Erdos23Certificate89H8Core.models4 t4 = true)
    (ok6 : checkFootprintTags B 6 t6 = true)
    (valid6 : checkTagLabels Erdos23Certificate89H8Core.models6 t6 = true)
    : score B = acceleratedScoreSlim B t2 t3 t4 t6 := by
  have special : block2 B = independentPairScore B + (Erdos23Certificate89H8Core.tg3 B t6 + 0) := by
    unfold block2
    rw [independentPairScore_eq, coreGroup3, ← taggedGroup3 B t6 ok6 valid6]
  rw [score_eq_blocks, special, block27_eq_compressed]
  unfold acceleratedScoreSlim
  rw [coreBlock1 B symm, ← taggedBlock_eq1 B symm t4 ok4 valid4]
  unfold Erdos23Certificate89H8Core.taggedBlock1
  rw [Erdos23Certificate89H8Core.slimHalf_eq1, Erdos23Certificate89H8Core.fastTagged_eq1]
  rw [coreBlock3 B symm, ← taggedBlock_eq3 B symm t4 ok4 valid4]
  unfold Erdos23Certificate89H8Core.taggedBlock3
  rw [Erdos23Certificate89H8Core.slimHalf_eq4, Erdos23Certificate89H8Core.fastTagged_eq4]
  rw [coreBlock4 B, ← taggedBlock_eq4 B t6 ok6 valid6]
  rw [coreBlock6 B, ← taggedBlock_eq6 B t6 ok6 valid6]
  rw [coreBlock7 B, ← taggedBlock_eq7 B t6 ok6 valid6]
  rw [coreBlock8 B symm, ← taggedBlock_eq8 B symm t4 ok4 valid4]
  unfold Erdos23Certificate89H8Core.taggedBlock8
  rw [Erdos23Certificate89H8Core.slimHalf_eq15, Erdos23Certificate89H8Core.fastTagged_eq15]
  rw [coreBlock9 B, ← taggedBlock_eq9 B t6 ok6 valid6]
  rw [coreBlock10 B symm, ← taggedBlock_eq10 B symm t4 ok4 valid4]
  unfold Erdos23Certificate89H8Core.taggedBlock10
  rw [Erdos23Certificate89H8Core.slimHalf_eq21, Erdos23Certificate89H8Core.fastTagged_eq21]
  rw [coreBlock11 B, ← taggedBlock_eq11 B t6 ok6 valid6]
  rw [coreBlock12 B, ← taggedBlock_eq12 B t6 ok6 valid6]
  rw [coreBlock13 B symm, ← taggedBlock_eq13 B symm t3 ok3 valid3]
  unfold Erdos23Certificate89H8Core.taggedBlock13
  rw [Erdos23Certificate89H8Core.memoGram_eq29, Erdos23Certificate89H8Core.fastTagged_eq29]
  rw [coreBlock14 B symm, ← taggedBlock_eq14 B symm t4 ok4 valid4]
  unfold Erdos23Certificate89H8Core.taggedBlock14
  rw [Erdos23Certificate89H8Core.slimHalf_eq30, Erdos23Certificate89H8Core.fastTagged_eq30]
  rw [coreBlock15 B symm, ← taggedBlock_eq15 B symm t4 ok4 valid4]
  unfold Erdos23Certificate89H8Core.taggedBlock15
  rw [Erdos23Certificate89H8Core.slimHalf_eq31, Erdos23Certificate89H8Core.fastTagged_eq31]
  rw [coreBlock16 B, ← taggedBlock_eq16 B t6 ok6 valid6]
  rw [coreBlock17 B symm, ← taggedBlock_eq17 B symm t3 ok3 valid3]
  unfold Erdos23Certificate89H8Core.taggedBlock17
  rw [Erdos23Certificate89H8Core.memoGram_eq37, Erdos23Certificate89H8Core.fastTagged_eq37]
  rw [coreBlock18 B, ← taggedBlock_eq18 B t6 ok6 valid6]
  rw [coreBlock19 B symm, ← taggedBlock_eq19 B symm t4 ok4 valid4]
  unfold Erdos23Certificate89H8Core.taggedBlock19
  rw [Erdos23Certificate89H8Core.slimHalf_eq43, Erdos23Certificate89H8Core.fastTagged_eq43]
  rw [coreBlock20 B, ← taggedBlock_eq20 B t6 ok6 valid6]
  rw [coreBlock21 B symm, ← taggedBlock_eq21 B symm t3 ok3 valid3]
  unfold Erdos23Certificate89H8Core.taggedBlock21
  rw [Erdos23Certificate89H8Core.memoGram_eq48, Erdos23Certificate89H8Core.fastTagged_eq48]
  rw [coreBlock22 B symm, ← taggedBlock_eq22 B symm t2 ok2 valid2]
  unfold Erdos23Certificate89H8Core.taggedBlock22
  rw [Erdos23Certificate89H8Core.quadFast_eq49 B symm t2 ok2]
  rw [coreBlock23 B, ← taggedBlock_eq23 B t6 ok6 valid6]
  rw [coreBlock24 B symm, ← taggedBlock_eq24 B symm t2 ok2 valid2]
  unfold Erdos23Certificate89H8Core.taggedBlock24
  rw [Erdos23Certificate89H8Core.memoGram_eq51, Erdos23Certificate89H8Core.fastTagged_eq51]
  rw [coreBlock26 B, ← taggedBlock_eq26 B t6 ok6 valid6]

  simp only [add_zero]

end Erdos23Certificate89H8
