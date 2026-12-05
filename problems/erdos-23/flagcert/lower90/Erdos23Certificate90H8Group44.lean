import DenseGramSourceRows
import VectorMomentReplay
import FastOrbitMomentGroup

namespace Erdos23Certificate90H8Group44
open Erdos23Enumeration Erdos23RegularEight
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def codes : List ℕ := [2, 3, 4, 5, 10, 20]

def vectors : DenseMomentVectors := [
    (321727763400422400, #[29953, 35336, -29953, -35336, -53425, 53425])
  ]

def ranks : Array ℕ := #[6, 6, 0, 1, 2, 3, 6, 6, 6, 6, 4, 6, 6, 6, 6, 6, 6, 6, 6, 6, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6]

def rows : MomentBlockRows := momentRowsFromVectors codes vectors

private theorem rankSourceWindow0 : checkIndexWindow (checkRankSource 32 codes ranks) 0 6 = true := by
  decide +kernel

private theorem rankTargetWindow0 : checkIndexWindow (checkRankTarget 32 codes ranks) 0 24 = true := by
  decide +kernel

private theorem rankTargetWindow24 : checkIndexWindow (checkRankTarget 32 codes ranks) 24 8 = true := by
  decide +kernel

private theorem ranksChecked : checkCodeRanks 32 codes ranks = true := by
  apply checkCodeRanks_of_parts
  · intro i hi
    change i < 6 at hi
    exact checkIndexWindow_at (checkRankSource 32 codes ranks) 0 6 rankSourceWindow0 (by omega) (by omega)
  · intro i hi
    change i < 32 at hi
    by_cases hTarget0 : i < 24
    · exact checkIndexWindow_at (checkRankTarget 32 codes ranks) 0 24 rankTargetWindow0 (by omega) (by omega)
    exact checkIndexWindow_at (checkRankTarget 32 codes ranks) 24 8 rankTargetWindow24 (by omega) (by omega)

theorem vectorsCorrect : vectors = prepareVectors codes rows := by
  have sizes : ∀ vector ∈ vectors, vector.2.size = codes.length := by decide +kernel
  exact (prepareVectors_momentRowsFromVectors codes vectors (checkCodeRanks_nodup _ _ _ ranksChecked) sizes).symm

theorem covers : ∀ row ∈ rows, ∀ entry ∈ row.2, entry.1 ∈ codes :=
  momentRowsFromVectors_covers codes vectors

theorem ranksCorrect (i : Fin 32) : ranks[i.val]?.getD codes.length = codes.idxOf i.val :=
  checkCodeRanks_eq _ _ _ ranksChecked i

def group : EvaluatedRootGroup 25 8 90 90 :=
  EvaluatedRootGroup.fastOrbitMomentTwo (k := 2) (d := 32) 0x1
    (by decide) smallFlagCode_two_lt rows
    (vectorIndexedCoefficient codes vectors ranks)
    (vectorIndexedCoefficient_eq codes rows vectors vectorsCorrect covers ranks ranksCorrect)

end Erdos23Certificate90H8Group44
