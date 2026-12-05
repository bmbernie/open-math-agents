import DenseGramSourceRows
import VectorMomentReplay

namespace Erdos23Certificate90H8Group45
open Erdos23Enumeration Erdos23RegularEight
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def codes : List ℕ := [0, 1, 3, 8, 9, 10, 11, 14, 24, 25, 27, 56]

def vectors : DenseMomentVectors := [
    (143374438105325, #[-7635, -24573, 6326, 33092, -13821, 33080, 18410, -26800, -38790, -40354, 26868, 44781]),
    (133774403768425, #[24992, -13348, 16551, -33691, 2333, 8760, -13179, -4534, -11376, 57049, -46647, -44179]),
    (65838418199750, #[6432, -43797, 11113, 41209, 9424, 33987, -41003, 15272, -36835, -926, -2159, -41208]),
    (411584184956000, #[-24197, 21040, -2575, 19631, -36910, -9505, 10496, -15027, 43371, -46367, 50511, 14452]),
    (6283238888893050, #[21695, -6010, -3742, -28464, 41255, -4409, -7765, 20636, -35309, 50479, -51251, -6320]),
    (349687694956950, #[12671, -37800, 1564, 20600, 40815, 19738, -3743, 13673, -68114, 8527, -25011, 19740]),
    (73184595334900, #[15525, -30624, 32201, 2116, -31470, 42576, -26007, -30016, -40098, 31181, -9927, -26845]),
    (4091738995050, #[-21283, 7999, -12636, 32199, -10709, -15137, 5805, 11867, 51572, -56997, 42356, -8116]),
    (3127692879268650, #[-12405, 15395, 8770, -1972, -54550, -520, 17281, -32866, 52386, -30593, 38530, -2968]),
    (140137260891425, #[-14393, 15213, -286, 5656, -39247, -12201, 12374, -12180, 66975, -36824, 36286, -19501]),
    (43102253861100, #[-768, -46372, 21013, 45328, -19470, 44797, -11068, -20123, -31255, -30106, 22674, -6492])
  ]

def ranks : Array ℕ := #[0, 1, 12, 2, 12, 12, 12, 12, 3, 4, 5, 6, 12, 12, 7, 12, 12, 12, 12, 12, 12, 12, 12, 12, 8, 9, 12, 10, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 11, 12, 12, 12, 12, 12, 12, 12]

def rows : MomentBlockRows := momentRowsFromVectors codes vectors

private theorem rankSourceWindow0 : checkIndexWindow (checkRankSource 64 codes ranks) 0 12 = true := by
  decide +kernel

private theorem rankTargetWindow0 : checkIndexWindow (checkRankTarget 64 codes ranks) 0 24 = true := by
  decide +kernel

private theorem rankTargetWindow24 : checkIndexWindow (checkRankTarget 64 codes ranks) 24 24 = true := by
  decide +kernel

private theorem rankTargetWindow48 : checkIndexWindow (checkRankTarget 64 codes ranks) 48 16 = true := by
  decide +kernel

private theorem ranksChecked : checkCodeRanks 64 codes ranks = true := by
  apply checkCodeRanks_of_parts
  · intro i hi
    change i < 12 at hi
    exact checkIndexWindow_at (checkRankSource 64 codes ranks) 0 12 rankSourceWindow0 (by omega) (by omega)
  · intro i hi
    change i < 64 at hi
    by_cases hTarget0 : i < 24
    · exact checkIndexWindow_at (checkRankTarget 64 codes ranks) 0 24 rankTargetWindow0 (by omega) (by omega)
    by_cases hTarget24 : i < 48
    · exact checkIndexWindow_at (checkRankTarget 64 codes ranks) 24 24 rankTargetWindow24 (by omega) (by omega)
    exact checkIndexWindow_at (checkRankTarget 64 codes ranks) 48 16 rankTargetWindow48 (by omega) (by omega)

theorem vectorsCorrect : vectors = prepareVectors codes rows := by
  have sizes : ∀ vector ∈ vectors, vector.2.size = codes.length := by decide +kernel
  exact (prepareVectors_momentRowsFromVectors codes vectors (checkCodeRanks_nodup _ _ _ ranksChecked) sizes).symm

theorem covers : ∀ row ∈ rows, ∀ entry ∈ row.2, entry.1 ∈ codes :=
  momentRowsFromVectors_covers codes vectors

theorem ranksCorrect (i : Fin 64) : ranks[i.val]?.getD codes.length = codes.idxOf i.val :=
  checkCodeRanks_eq _ _ _ ranksChecked i

def group : EvaluatedRootGroup 25 8 90 90 :=
  EvaluatedRootGroup.vectorBlock (k := 1) (r := 3) (d := 64) 0x0
    (by decide) codeBound_three_one rows codes vectors vectorsCorrect covers ranks ranksCorrect

end Erdos23Certificate90H8Group45
