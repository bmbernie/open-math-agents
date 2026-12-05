import Erdos23SingleEdgeRankComposition
import Erdos23Certificate89H8CoreFusedGram30Sign0Rows0
import Erdos23Certificate89H8CoreFusedGram30Sign0Rows5
import Erdos23Certificate89H8CoreFusedGram30Sign0Rows10
import Erdos23Certificate89H8CoreFusedGram30Sign0Rows15
import Erdos23Certificate89H8CoreFusedGram30Sign0Rows20
import Erdos23Certificate89H8CoreFusedGram30Sign0Rows25
import Erdos23Certificate89H8CoreFusedGram30Sign0Rows30
import Erdos23Certificate89H8CoreFusedGram30Sign0Rows35
import Erdos23Certificate89H8CoreFusedGram30Sign1Rows0
import Erdos23Certificate89H8CoreFusedGram30Sign1Rows5
import Erdos23Certificate89H8CoreFusedGram30Sign1Rows10
import Erdos23Certificate89H8CoreFusedGram30Sign1Rows15
import Erdos23Certificate89H8CoreFusedGram30Sign1Rows20
import Erdos23Certificate89H8CoreFusedGram30Sign1Rows25
import Erdos23Certificate89H8CoreFusedGram30Sign1Rows30
import Erdos23Certificate89H8CoreFusedGram30Sign1Rows35
import Erdos23SingleEdgeRankAction0
import Erdos23SingleEdgeRankAction1
import Erdos23SingleEdgeRankAction2
import Erdos23SingleEdgeRankAction3
import Erdos23Certificate89H8CoreFusedGram30Data
import Erdos23Certificate89H8CoreSlimHalf30Proof
import FlagReplayGramSymmetryProof

namespace Erdos23Certificate89H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23SingleEdgeRank

private theorem vectorSplit30 : vectors30 = sliceRows30_0 ++ sliceRows30_5 ++ sliceRows30_10 ++ sliceRows30_15 ++ sliceRows30_20 ++ sliceRows30_25 ++ sliceRows30_30 ++ sliceRows30_35 := rfl

private theorem signsAll30_0 : (vectors30.all fun (_, row) =>
    checkRankSign 110 row transformedRank0 1 || checkRankSign 110 row transformedRank0 (-1)) = true := by
  rw [vectorSplit30]
  simp only [List.all_append, signRows30_0_0, signRows30_0_5, signRows30_0_10, signRows30_0_15, signRows30_0_20, signRows30_0_25, signRows30_0_30, signRows30_0_35, Bool.and_self]

private theorem signsAll30_1 : (vectors30.all fun (_, row) =>
    checkRankSign 110 row transformedRank1 1 || checkRankSign 110 row transformedRank1 (-1)) = true := by
  rw [vectorSplit30]
  simp only [List.all_append, signRows30_1_0, signRows30_1_5, signRows30_1_10, signRows30_1_15, signRows30_1_20, signRows30_1_25, signRows30_1_30, signRows30_1_35, Bool.and_self]

private theorem signsAll30_2 : (vectors30.all fun (_, row) =>
    checkRankSign 110 row transformedRank2 1 || checkRankSign 110 row transformedRank2 (-1)) = true :=
  checkAllRankSigns_comp _ _ _ _ rankComposition _ signsAll30_0 signsAll30_1

private theorem signsAll30_3 : (vectors30.all fun (_, row) =>
    checkRankSign 110 row transformedRank3 1 || checkRankSign 110 row transformedRank3 (-1)) = true := by
  rw [identityRank]
  exact checkAllRankSigns_identity _ _

private theorem symOK30 : checkGramSymmetry 512 110 vectors30 ranks30 autos30 = true := by
  apply checkGramSymmetry_of_rank_signs
  intro auto member
  change auto ∈ [transformedAuto0, transformedAuto1, transformedAuto2, transformedAuto3] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact ⟨transformedRank0, rankMapChecked0, signsAll30_0⟩
  · exact ⟨transformedRank1, rankMapChecked1, signsAll30_1⟩
  · exact ⟨transformedRank2, rankMapChecked2, signsAll30_2⟩
  · exact ⟨transformedRank3, rankMapChecked3, signsAll30_3⟩

theorem fusedGram_eq30 (B : Matrix 8) (tags : List (RootTag 8)) :
    fusedGram30 B tags = slimHalf30 B tags := by
  have eq : indexed30 = denseCoefficient 512 110 vectors30 ranks30 :=
    funext fun a => funext (indexed_eq30 a)
  unfold fusedGram30 fusedCoefficient30 slimHalf30
  rw [eq, Erdos23Enumeration.core_shortcutOrbit _ _ _ _ _ symOK30]

end Erdos23Certificate89H8Core
