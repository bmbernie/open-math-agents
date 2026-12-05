import DenseGramSourceRows
import VectorMomentReplay
import FastOrbitMomentGroup

namespace Erdos23Certificate89H8Group48
open Erdos23Enumeration Erdos23RegularEight
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def codes : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 20, 21, 22, 24, 25, 26, 28, 29, 30, 36, 38, 40, 41, 42, 43, 44, 46, 54, 56, 57, 58, 60, 62, 72, 74, 76, 78, 90, 92, 94, 108, 110, 126]

def vectors : DenseMomentVectors := [
    (2534158630000, #[0, 0, 31992, -23232, -15906, 11550, -3905, 22900, -16086, 11681, -3861, 22643, 7766, -45544, 0, 0, -17154, 12054, -1861, -17104, 11919, -1840, -17146, 29684, -6096, -17381, 8528, 14192, -23972, 3701, -14759, 3031, 2836, 8642, 4581, -14926, 3065, -6325, 3144, -4225, 8625, 14268, 2954, 8740, 4529, 3180, -4177, -9110, 8402, 0]),
    (23021694888000, #[5581, 8610, -8009, 18243, -8009, 18243, -9092, -12707, -8009, 18243, -9092, -12707, -9092, -12707, -2806, -21112, 15641, -32207, 11181, 16449, -32207, 11181, 16449, -6169, -8610, 6871, 15641, 16449, -32207, 11181, -6169, -8610, 16449, 6871, -2036, -6169, -8610, 1025, 1025, 19826, 15641, 16449, 16449, 6871, -2036, 1025, 19826, -2036, 19826, 811]),
    (203063200448300, #[4849, -17740, -3286, -10871, -3286, -10871, 13492, 10623, -3286, -10871, 13492, 10623, 13492, 10623, 11311, -8184, -7125, 7124, -6484, 8280, 7124, -6484, 8280, 3635, 9365, 10482, -7125, 8280, 7124, -6484, 3635, 9365, 8280, 10482, -19690, 3635, 9365, -34301, -34301, -25524, -7125, 8280, 8280, 10482, -19690, -34301, -25524, -19690, -25524, 8586])
  ]

def ranks : Array ℕ := #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 50, 50, 16, 50, 17, 18, 19, 50, 20, 21, 22, 50, 23, 24, 25, 50, 50, 50, 50, 50, 26, 50, 27, 50, 28, 29, 30, 31, 32, 50, 33, 50, 50, 50, 50, 50, 50, 50, 34, 50, 35, 36, 37, 50, 38, 50, 39, 50, 50, 50, 50, 50, 50, 50, 50, 50, 40, 50, 41, 50, 42, 50, 43, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 44, 50, 45, 50, 46, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 47, 50, 48, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 49, 50]

def rows : MomentBlockRows := momentRowsFromVectors codes vectors

private theorem rankSourceWindow0 : checkIndexWindow (checkRankSource 128 codes ranks) 0 24 = true := by
  decide +kernel

private theorem rankSourceWindow24 : checkIndexWindow (checkRankSource 128 codes ranks) 24 24 = true := by
  decide +kernel

private theorem rankSourceWindow48 : checkIndexWindow (checkRankSource 128 codes ranks) 48 2 = true := by
  decide +kernel

private theorem rankTargetWindow0 : checkIndexWindow (checkRankTarget 128 codes ranks) 0 24 = true := by
  decide +kernel

private theorem rankTargetWindow24 : checkIndexWindow (checkRankTarget 128 codes ranks) 24 24 = true := by
  decide +kernel

private theorem rankTargetWindow48 : checkIndexWindow (checkRankTarget 128 codes ranks) 48 24 = true := by
  decide +kernel

private theorem rankTargetWindow72 : checkIndexWindow (checkRankTarget 128 codes ranks) 72 24 = true := by
  decide +kernel

private theorem rankTargetWindow96 : checkIndexWindow (checkRankTarget 128 codes ranks) 96 24 = true := by
  decide +kernel

private theorem rankTargetWindow120 : checkIndexWindow (checkRankTarget 128 codes ranks) 120 8 = true := by
  decide +kernel

private theorem ranksChecked : checkCodeRanks 128 codes ranks = true := by
  apply checkCodeRanks_of_parts
  · intro i hi
    change i < 50 at hi
    by_cases hSource0 : i < 24
    · exact checkIndexWindow_at (checkRankSource 128 codes ranks) 0 24 rankSourceWindow0 (by omega) (by omega)
    by_cases hSource24 : i < 48
    · exact checkIndexWindow_at (checkRankSource 128 codes ranks) 24 24 rankSourceWindow24 (by omega) (by omega)
    exact checkIndexWindow_at (checkRankSource 128 codes ranks) 48 2 rankSourceWindow48 (by omega) (by omega)
  · intro i hi
    change i < 128 at hi
    by_cases hTarget0 : i < 24
    · exact checkIndexWindow_at (checkRankTarget 128 codes ranks) 0 24 rankTargetWindow0 (by omega) (by omega)
    by_cases hTarget24 : i < 48
    · exact checkIndexWindow_at (checkRankTarget 128 codes ranks) 24 24 rankTargetWindow24 (by omega) (by omega)
    by_cases hTarget48 : i < 72
    · exact checkIndexWindow_at (checkRankTarget 128 codes ranks) 48 24 rankTargetWindow48 (by omega) (by omega)
    by_cases hTarget72 : i < 96
    · exact checkIndexWindow_at (checkRankTarget 128 codes ranks) 72 24 rankTargetWindow72 (by omega) (by omega)
    by_cases hTarget96 : i < 120
    · exact checkIndexWindow_at (checkRankTarget 128 codes ranks) 96 24 rankTargetWindow96 (by omega) (by omega)
    exact checkIndexWindow_at (checkRankTarget 128 codes ranks) 120 8 rankTargetWindow120 (by omega) (by omega)

theorem vectorsCorrect : vectors = prepareVectors codes rows := by
  have sizes : ∀ vector ∈ vectors, vector.2.size = codes.length := by decide +kernel
  exact (prepareVectors_momentRowsFromVectors codes vectors (checkCodeRanks_nodup _ _ _ ranksChecked) sizes).symm

theorem covers : ∀ row ∈ rows, ∀ entry ∈ row.2, entry.1 ∈ codes :=
  momentRowsFromVectors_covers codes vectors

theorem ranksCorrect (i : Fin 128) : ranks[i.val]?.getD codes.length = codes.idxOf i.val :=
  checkCodeRanks_eq _ _ _ ranksChecked i

def group : EvaluatedRootGroup 25 8 89 89 :=
  EvaluatedRootGroup.fastOrbitMomentTwo (k := 3) (d := 128) 0x0
    (by decide) codeBound_two_three rows
    (vectorIndexedCoefficient codes vectors ranks)
    (vectorIndexedCoefficient_eq codes rows vectors vectorsCorrect covers ranks ranksCorrect)

end Erdos23Certificate89H8Group48
