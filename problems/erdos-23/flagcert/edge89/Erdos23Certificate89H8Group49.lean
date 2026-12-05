import DenseGramSourceRows
import VectorMomentReplay
import FastOrbitMomentGroup

namespace Erdos23Certificate89H8Group49
open Erdos23Enumeration Erdos23RegularEight
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def codes : List ℕ := [2, 3, 4, 5, 10, 14, 20, 22]

def vectors : DenseMomentVectors := [
    (29221423150500, #[14251, 28350, -14251, -28350, -62973, 5251, 62973, -5251])
  ]

def ranks : Array ℕ := #[8, 8, 0, 1, 2, 3, 8, 8, 8, 8, 4, 8, 8, 8, 5, 8, 8, 8, 8, 8, 6, 8, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8]

def rows : MomentBlockRows := momentRowsFromVectors codes vectors

private theorem rankSourceWindow0 : checkIndexWindow (checkRankSource 32 codes ranks) 0 8 = true := by
  decide +kernel

private theorem rankTargetWindow0 : checkIndexWindow (checkRankTarget 32 codes ranks) 0 24 = true := by
  decide +kernel

private theorem rankTargetWindow24 : checkIndexWindow (checkRankTarget 32 codes ranks) 24 8 = true := by
  decide +kernel

private theorem ranksChecked : checkCodeRanks 32 codes ranks = true := by
  apply checkCodeRanks_of_parts
  · intro i hi
    change i < 8 at hi
    exact checkIndexWindow_at (checkRankSource 32 codes ranks) 0 8 rankSourceWindow0 (by omega) (by omega)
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

def group : EvaluatedRootGroup 25 8 89 89 :=
  EvaluatedRootGroup.fastOrbitMomentTwo (k := 2) (d := 32) 0x0
    (by decide) smallFlagCode_two_lt rows
    (vectorIndexedCoefficient codes vectors ranks)
    (vectorIndexedCoefficient_eq codes rows vectors vectorsCorrect covers ranks ranksCorrect)

end Erdos23Certificate89H8Group49
