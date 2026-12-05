import DenseGramSourceRows
import VectorMomentReplay
import FastOrbitMomentGroup

namespace Erdos23Certificate89H8Group37
open Erdos23Enumeration Erdos23RegularEight
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def codes : List ℕ := [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 18, 20, 21, 24, 25, 26, 28, 29, 36, 40, 41, 42, 43, 44, 72, 74, 76, 90, 92, 108]

def vectors : DenseMomentVectors := [
    (43030586444400, #[0, 0, -47526, 25611, 47526, -25611, 0, 0, -22242, 15799, 22242, -15799, -23626, 0, 0, 12082, 14181, 1775, 14820, -759, 23626, -12082, -14181, -14820, 759, -1775, 0, -13895, 13895, -4398, 0, 4398]),
    (7632381635400, #[-44168, 28068, 41377, 7194, 41377, 7194, 11785, -13437, -2722, -5826, -2722, -5826, 1284, -11695, -26311, -13340, -2182, -16456, -12254, -366, 1284, -13340, -2182, -12254, -366, -16456, 5490, -21178, -21178, 12131, 8374, 12131]),
    (55229781648900, #[-44131, 42580, 38814, -1782, 38814, -1782, -7073, -7423, -887, -17184, -887, -17184, -12384, 3670, -12667, -18111, -2532, -11359, 6614, 8870, -12384, -18111, -2532, 6614, 8870, -11359, 27826, -2044, -2044, -2295, 8779, -2295]),
    (244357038419100, #[0, 0, -5610, 24310, 5610, -24310, 0, 0, 6006, 11721, -6006, -11721, -50392, 0, 0, 14765, 15138, 11842, 7569, 9444, 50392, -14765, -15138, -7569, -9444, -11842, 0, -25021, 25021, -17458, 0, 17458]),
    (17357764413900, #[0, 0, 37919, -10923, -37919, 10923, 0, 0, 4183, -13231, -4183, 13231, -32065, 0, 0, 38777, -16822, 552, -7837, -12149, 32065, -38777, 16822, 7837, 12149, -552, 0, -3074, 3074, 14722, 0, -14722]),
    (336058709885700, #[-1825, -7496, 17587, -3129, 17587, -3129, -19392, 2965, -1321, -10153, -1321, -10153, -573, 12764, 16993, -25444, 3398, -33304, 7070, 898, -573, -25444, 3398, 7070, 898, -33304, 24845, 19112, 19112, -21915, 48055, -21915])
  ]

def ranks : Array ℕ := #[0, 1, 2, 3, 4, 5, 32, 32, 6, 7, 8, 9, 10, 11, 32, 32, 32, 32, 12, 32, 13, 14, 32, 32, 15, 16, 17, 32, 18, 19, 32, 32, 32, 32, 32, 32, 20, 32, 32, 32, 21, 22, 23, 24, 25, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 26, 32, 27, 32, 28, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 29, 32, 30, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32]

def rows : MomentBlockRows := momentRowsFromVectors codes vectors

private theorem rankSourceWindow0 : checkIndexWindow (checkRankSource 128 codes ranks) 0 24 = true := by
  decide +kernel

private theorem rankSourceWindow24 : checkIndexWindow (checkRankSource 128 codes ranks) 24 8 = true := by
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
    change i < 32 at hi
    by_cases hSource0 : i < 24
    · exact checkIndexWindow_at (checkRankSource 128 codes ranks) 0 24 rankSourceWindow0 (by omega) (by omega)
    exact checkIndexWindow_at (checkRankSource 128 codes ranks) 24 8 rankSourceWindow24 (by omega) (by omega)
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
  EvaluatedRootGroup.fastOrbitMomentTwo (k := 3) (d := 128) 0x1
    (by decide) codeBound_two_three rows
    (vectorIndexedCoefficient codes vectors ranks)
    (vectorIndexedCoefficient_eq codes rows vectors vectorsCorrect covers ranks ranksCorrect)

end Erdos23Certificate89H8Group37
