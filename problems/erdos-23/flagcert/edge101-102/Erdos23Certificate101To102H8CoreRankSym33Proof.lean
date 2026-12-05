import Erdos23Certificate101To102H8CoreRankSym33Signed0_0
import Erdos23Certificate101To102H8CoreRankSym33Signed0_7
import Erdos23Certificate101To102H8CoreRankSym33Signed0_14
import Erdos23Certificate101To102H8CoreRankSym33Signed0_21
import Erdos23Certificate101To102H8CoreRankSym33Signed0_28
import Erdos23Certificate101To102H8CoreRankSym33Signed0_35
import Erdos23Certificate101To102H8CoreRankSym33Signed0_42
import Erdos23Certificate101To102H8CoreRankSym33Signed0_49
import Erdos23Certificate101To102H8CoreRankSym33Signed1_0
import Erdos23Certificate101To102H8CoreRankSym33Signed1_7
import Erdos23Certificate101To102H8CoreRankSym33Signed1_14
import Erdos23Certificate101To102H8CoreRankSym33Signed1_21
import Erdos23Certificate101To102H8CoreRankSym33Signed1_28
import Erdos23Certificate101To102H8CoreRankSym33Signed1_35
import Erdos23Certificate101To102H8CoreRankSym33Signed1_42
import Erdos23Certificate101To102H8CoreRankSym33Signed1_49
import Erdos23Certificate101To102H8CoreRankSym33Signed2_0
import Erdos23Certificate101To102H8CoreRankSym33Signed2_7
import Erdos23Certificate101To102H8CoreRankSym33Signed2_14
import Erdos23Certificate101To102H8CoreRankSym33Signed2_21
import Erdos23Certificate101To102H8CoreRankSym33Signed2_28
import Erdos23Certificate101To102H8CoreRankSym33Signed2_35
import Erdos23Certificate101To102H8CoreRankSym33Signed2_42
import Erdos23Certificate101To102H8CoreRankSym33Signed2_49
import Erdos23Certificate101To102H8CoreRankSym33Signed3_0
import Erdos23Certificate101To102H8CoreRankSym33Signed3_7
import Erdos23Certificate101To102H8CoreRankSym33Signed3_14
import Erdos23Certificate101To102H8CoreRankSym33Signed3_21
import Erdos23Certificate101To102H8CoreRankSym33Signed3_28
import Erdos23Certificate101To102H8CoreRankSym33Signed3_35
import Erdos23Certificate101To102H8CoreRankSym33Signed3_42
import Erdos23Certificate101To102H8CoreRankSym33Signed3_49
import Erdos23Certificate101To102H8CoreBridge
import FlagReplayQuadraticMomentProof

namespace Erdos23Certificate101To102H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core Erdos23Enumeration

private theorem splitRows33 : vectors33 = symRows33_0 ++ symRows33_7 ++ symRows33_14 ++ symRows33_21 ++ symRows33_28 ++ symRows33_35 ++ symRows33_42 ++ symRows33_49 := rfl

private theorem signed33_0 : (vectors33.all fun (_, row) =>
    checkRankSign 110 row rankMap33_0 1 || checkRankSign 110 row rankMap33_0 (-1)) = true := by
  rw [splitRows33]
  simp only [List.all_append, rankedSigns33_0_0, rankedSigns33_0_7, rankedSigns33_0_14, rankedSigns33_0_21, rankedSigns33_0_28, rankedSigns33_0_35, rankedSigns33_0_42, rankedSigns33_0_49, Bool.and_self]

private theorem signed33_1 : (vectors33.all fun (_, row) =>
    checkRankSign 110 row rankMap33_1 1 || checkRankSign 110 row rankMap33_1 (-1)) = true := by
  rw [splitRows33]
  simp only [List.all_append, rankedSigns33_1_0, rankedSigns33_1_7, rankedSigns33_1_14, rankedSigns33_1_21, rankedSigns33_1_28, rankedSigns33_1_35, rankedSigns33_1_42, rankedSigns33_1_49, Bool.and_self]

private theorem signed33_2 : (vectors33.all fun (_, row) =>
    checkRankSign 110 row rankMap33_2 1 || checkRankSign 110 row rankMap33_2 (-1)) = true := by
  rw [splitRows33]
  simp only [List.all_append, rankedSigns33_2_0, rankedSigns33_2_7, rankedSigns33_2_14, rankedSigns33_2_21, rankedSigns33_2_28, rankedSigns33_2_35, rankedSigns33_2_42, rankedSigns33_2_49, Bool.and_self]

private theorem signed33_3 : (vectors33.all fun (_, row) =>
    checkRankSign 110 row rankMap33_3 1 || checkRankSign 110 row rankMap33_3 (-1)) = true := by
  rw [splitRows33]
  simp only [List.all_append, rankedSigns33_3_0, rankedSigns33_3_7, rankedSigns33_3_14, rankedSigns33_3_21, rankedSigns33_3_28, rankedSigns33_3_35, rankedSigns33_3_42, rankedSigns33_3_49, Bool.and_self]

theorem quadSym33 : checkGramSymmetry 512 110 vectors33 ranks33 autos33 = true := by
  apply checkGramSymmetry_of_rank_signs
  intro auto member
  change auto ∈ [symAuto33_0, symAuto33_1, symAuto33_2, symAuto33_3] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact ⟨rankMap33_0, rankMapOK33_0, signed33_0⟩
  · exact ⟨rankMap33_1, rankMapOK33_1, signed33_1⟩
  · exact ⟨rankMap33_2, rankMapOK33_2, signed33_2⟩
  · exact ⟨rankMap33_3, rankMapOK33_3, signed33_3⟩

def quadFast33 (B : Matrix 8) (tags : List (RootTag 8)) : Int :=
  gramSquareScore 25 B 4 512 110 autos33.length
    (taggedRepresentatives tags 0x1) vectors33 ranks33

theorem quadFast_eq33 (B : Matrix 8) (symm : Symmetric B) (tags : List (RootTag 8))
    (tagOK : checkFootprintTags B 4 tags = true) :
    quadFast33 B tags = tg33 B tags := by
  unfold quadFast33 tg33
  trans orbitGramRoots 25 B 4 (taggedRepresentatives tags 0x1)
    (shortcutOrbit 512 autos33 (denseCoefficient 512 110 vectors33 ranks33))
  · exact core_gramSquareScore_eq 25 B symm 4 110 _ autos33 vectors33 ranks33
      (core_taggedRepresentative_length B 4 0x1 tags tagOK)
  · exact congrArg (orbitGramRoots 25 B 4 (taggedRepresentatives tags 0x1))
      (core_shortcutOrbit 512 110 vectors33 ranks33 autos33 quadSym33)

end Erdos23Certificate101To102H8Core
