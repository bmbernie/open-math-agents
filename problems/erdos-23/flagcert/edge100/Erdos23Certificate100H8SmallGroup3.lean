import VectorMomentReplay
import FastOrbitMomentGroup

namespace Erdos23Certificate100H8SmallGroup3
open Erdos23Enumeration Erdos23RegularEight
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def rows : MomentBlockRows := [
    (80937168181692739200, [(0x0, 39468), (0x1, 24919), (0x2, 18058), (0x3, -14514), (0x4, -254), (0x5, -14510), (0x8, -254), (0x9, -14510), (0xc, -46168), (0xd, -3754), (0x12, -14434), (0x14, 20666), (0x15, -5696), (0x18, 20666), (0x19, -5696), (0x1c, -5299), (0x1d, 33358), (0x24, -26095), (0x28, 24942), (0x29, 881), (0x2c, -13235), (0x48, -26095), (0x4c, -13235), (0x6c, 10691)]),
    (4110161422430885256000, [(0x4, -42927), (0x5, -32685), (0x8, 42927), (0x9, 32685), (0x14, -13903), (0x15, -209), (0x18, 13903), (0x19, 209), (0x24, 42799), (0x2c, -7997), (0x48, -42799), (0x4c, 7997)])
  ]

def codes : List ℕ := [0, 1, 2, 3, 4, 5, 8, 9, 12, 13, 18, 20, 21, 24, 25, 28, 29, 36, 40, 41, 44, 72, 76, 108]

def vectors : DenseMomentVectors := [
    (80937168181692739200, #[39468, 24919, 18058, -14514, -254, -14510, -254, -14510, -46168, -3754, -14434, 20666, -5696, 20666, -5696, -5299, 33358, -26095, 24942, 881, -13235, -26095, -13235, 10691]),
    (4110161422430885256000, #[0, 0, 0, 0, -42927, -32685, 42927, 32685, 0, 0, 0, -13903, -209, 13903, 209, 0, 0, 42799, 0, 0, -7997, -42799, 7997, 0])
  ]

def ranks : Array ℕ := #[0, 1, 2, 3, 4, 5, 24, 24, 6, 7, 24, 24, 8, 9, 24, 24, 24, 24, 10, 24, 11, 12, 24, 24, 13, 14, 24, 24, 15, 16, 24, 24, 24, 24, 24, 24, 17, 24, 24, 24, 18, 19, 24, 24, 20, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 21, 24, 24, 24, 22, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 23, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24]

theorem vectorsCorrect : vectors = prepareVectors codes rows := by
  unfold vectors rows prepareVectors
  simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, eq_self, and_true, true_and]
  repeat' apply And.intro
  all_goals decide +kernel

theorem covers : ∀ row ∈ rows, ∀ entry ∈ row.2, entry.1 ∈ codes := by decide +kernel

theorem ranksCorrect (i : Fin 128) : ranks[i.val]?.getD codes.length = codes.idxOf i.val := by
  have checked : (List.range 128).all (fun j => decide (ranks[j]?.getD codes.length = codes.idxOf j)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked i.val (List.mem_range.mpr i.isLt))

def group : EvaluatedRootGroup 25 8 100 100 :=
  EvaluatedRootGroup.fastOrbitMomentTwo (k := 3) (d := 128) 0x3
    (by decide) codeBound_two_three rows
    (vectorIndexedCoefficient codes vectors ranks)
    (vectorIndexedCoefficient_eq codes rows vectors vectorsCorrect covers ranks ranksCorrect)

end Erdos23Certificate100H8SmallGroup3
