import CheckedCodeRanks
import VectorMomentReplay
import FastOrbitMomentGroup

namespace Erdos23Certificate101To102H8Group35
open Erdos23Enumeration Erdos23RegularEight
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def rows : MomentBlockRows := [
    (32630217013291200, [(0x0, 31246), (0x1, 31442), (0x2, -4105), (0x3, -7903), (0x4, -4134), (0x5, -3938), (0x8, -4134), (0x9, -3938), (0xc, -27631), (0xd, 662), (0x12, -14688), (0x14, 26799), (0x15, -21223), (0x18, 26799), (0x19, -21223), (0x1c, -9036), (0x1d, 30038), (0x24, -27532), (0x28, 44856), (0x29, -3456), (0x2c, 411), (0x48, -27532), (0x4c, 411), (0x6c, 7033)]),
    (284468449660444800, [(0x4, 41303), (0x5, 22628), (0x8, -41303), (0x9, -22628), (0x14, 27052), (0x15, 6477), (0x18, -27052), (0x19, -6477), (0x24, -29782), (0x2c, -33485), (0x48, 29782), (0x4c, 33485)])
  ]

def codes : List ℕ := [0, 1, 2, 3, 4, 5, 8, 9, 12, 13, 18, 20, 21, 24, 25, 28, 29, 36, 40, 41, 44, 72, 76, 108]

def vectors : DenseMomentVectors := [
    (32630217013291200, #[31246, 31442, -4105, -7903, -4134, -3938, -4134, -3938, -27631, 662, -14688, 26799, -21223, 26799, -21223, -9036, 30038, -27532, 44856, -3456, 411, -27532, 411, 7033]),
    (284468449660444800, #[0, 0, 0, 0, 41303, 22628, -41303, -22628, 0, 0, 0, 27052, 6477, -27052, -6477, 0, 0, -29782, 0, 0, -33485, 29782, 33485, 0])
  ]

def ranks : Array ℕ := #[0, 1, 2, 3, 4, 5, 24, 24, 6, 7, 24, 24, 8, 9, 24, 24, 24, 24, 10, 24, 11, 12, 24, 24, 13, 14, 24, 24, 15, 16, 24, 24, 24, 24, 24, 24, 17, 24, 24, 24, 18, 19, 24, 24, 20, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 21, 24, 24, 24, 22, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 23, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24]

theorem vectorsCorrect : vectors = prepareVectors codes rows := by
  unfold vectors rows prepareVectors
  simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, eq_self, and_true, true_and]
  repeat' apply And.intro
  all_goals decide +kernel

theorem covers : ∀ row ∈ rows, ∀ entry ∈ row.2, entry.1 ∈ codes := by decide +kernel

private theorem rankSourceWindow0 :
    checkIndexWindow (checkRankSource 128 codes ranks) 0 24 = true := by decide +kernel

private theorem rankTargetWindow0 :
    checkIndexWindow (checkRankTarget 128 codes ranks) 0 36 = true := by decide +kernel

private theorem rankTargetWindow36 :
    checkIndexWindow (checkRankTarget 128 codes ranks) 36 36 = true := by decide +kernel

private theorem rankTargetWindow72 :
    checkIndexWindow (checkRankTarget 128 codes ranks) 72 36 = true := by decide +kernel

private theorem rankTargetWindow108 :
    checkIndexWindow (checkRankTarget 128 codes ranks) 108 20 = true := by decide +kernel

private theorem rankOK : checkCodeRanks 128 codes ranks = true := by
  apply checkCodeRanks_of_parts
  · intro i hi
    change i < 24 at hi
    exact checkIndexWindow_at (checkRankSource 128 codes ranks) 0 24 rankSourceWindow0 (by omega) (by omega)
  · intro i hi
    change i < 128 at hi
    by_cases inWindow0 : i < 36
    · exact checkIndexWindow_at (checkRankTarget 128 codes ranks) 0 36 rankTargetWindow0 (by omega) (by omega)
    by_cases inWindow36 : i < 72
    · exact checkIndexWindow_at (checkRankTarget 128 codes ranks) 36 36 rankTargetWindow36 (by omega) (by omega)
    by_cases inWindow72 : i < 108
    · exact checkIndexWindow_at (checkRankTarget 128 codes ranks) 72 36 rankTargetWindow72 (by omega) (by omega)
    exact checkIndexWindow_at (checkRankTarget 128 codes ranks) 108 20 rankTargetWindow108 (by omega) (by omega)

theorem ranksCorrect (i : Fin 128) : ranks[i.val]?.getD codes.length = codes.idxOf i.val :=
  checkCodeRanks_eq 128 codes ranks rankOK i

def group : EvaluatedRootGroup 25 8 101 102 :=
  EvaluatedRootGroup.fastOrbitMomentTwo (k := 3) (d := 128) 0x3
    (by decide) codeBound_two_three rows
    (vectorIndexedCoefficient codes vectors ranks)
    (vectorIndexedCoefficient_eq codes rows vectors vectorsCorrect covers ranks ranksCorrect)

end Erdos23Certificate101To102H8Group35
