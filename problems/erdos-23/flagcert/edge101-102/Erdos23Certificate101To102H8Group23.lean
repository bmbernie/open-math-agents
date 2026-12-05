import VectorMomentReplay
import FastOrbitMomentGroup

namespace Erdos23Certificate101To102H8Group23
open Erdos23Enumeration Erdos23RegularEight
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def rows : MomentBlockRows := [
    (29067868182124800, [(0x2, -58338), (0x3, -26310), (0x4, 58338), (0x5, 26310), (0xa, 30074), (0x14, -30074)])
  ]

def codes : List ℕ := [2, 3, 4, 5, 10, 20]

def vectors : DenseMomentVectors := [
    (29067868182124800, #[-58338, -26310, 58338, 26310, 30074, -30074])
  ]

def ranks : Array ℕ := #[6, 6, 0, 1, 2, 3, 6, 6, 6, 6, 4, 6, 6, 6, 6, 6, 6, 6, 6, 6, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6]

theorem vectorsCorrect : vectors = prepareVectors codes rows := by
  unfold vectors rows prepareVectors
  simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, eq_self, and_true, true_and]
  repeat' apply And.intro
  all_goals decide +kernel

theorem covers : ∀ row ∈ rows, ∀ entry ∈ row.2, entry.1 ∈ codes := by decide +kernel

theorem ranksCorrect (i : Fin 32) : ranks[i.val]?.getD codes.length = codes.idxOf i.val := by
  have checked : (List.range 32).all (fun j => decide (ranks[j]?.getD codes.length = codes.idxOf j)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked i.val (List.mem_range.mpr i.isLt))

def group : EvaluatedRootGroup 25 8 101 102 :=
  EvaluatedRootGroup.fastOrbitMomentTwo (k := 2) (d := 32) 0x1
    (by decide) smallFlagCode_two_lt rows
    (vectorIndexedCoefficient codes vectors ranks)
    (vectorIndexedCoefficient_eq codes rows vectors vectorsCorrect covers ranks ranksCorrect)

end Erdos23Certificate101To102H8Group23
