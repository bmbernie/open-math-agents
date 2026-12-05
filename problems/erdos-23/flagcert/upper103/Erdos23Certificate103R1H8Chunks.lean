import Erdos23Certificate103R1H8Score

namespace Erdos23Certificate103R1H8
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 12000

private abbrev Groups (B : AdjMatrix 8) := List (EvaluatedRootCache B 25 103 103)

private def blockSum (B : AdjMatrix 8) (groups : Groups B) : List ℕ → ℤ
  | [] => 0
  | width :: more => evaluateWithCache B (groups.take width) + blockSum B (groups.drop width) more

private theorem evaluate_append (B : AdjMatrix 8) (x y : Groups B) :
    evaluateWithCache B (x ++ y) = evaluateWithCache B x + evaluateWithCache B y := by
  simp [evaluateWithCache]

private theorem blockSum_eq (B : AdjMatrix 8) (groups : Groups B) (widths : List ℕ)
    (covered : groups.length ≤ widths.sum) : blockSum B groups widths = evaluateWithCache B groups := by
  induction widths generalizing groups with
  | nil =>
    have empty : groups.length = 0 := by simpa using covered
    simp [List.length_eq_zero_iff.mp empty, blockSum, evaluateWithCache]
  | cons w widths ih =>
    have rest : (groups.drop w).length ≤ widths.sum := by
      rw [List.length_drop]
      simp only [List.sum_cons] at covered
      omega
    rw [blockSum, ih _ rest, ← evaluate_append, List.take_append_drop]

def block0 (B : AdjMatrix 8) : ℤ :=
  evaluateWithCache B (((cachedGroups B).drop 0).take 3)

def block1 (B : AdjMatrix 8) : ℤ :=
  evaluateWithCache B (((cachedGroups B).drop 3).take 1)

def block2 (B : AdjMatrix 8) : ℤ :=
  evaluateWithCache B (((cachedGroups B).drop 4).take 3)

def block3 (B : AdjMatrix 8) : ℤ :=
  evaluateWithCache B (((cachedGroups B).drop 7).take 1)

def block4 (B : AdjMatrix 8) : ℤ :=
  evaluateWithCache B (((cachedGroups B).drop 8).take 1)

def block5 (B : AdjMatrix 8) : ℤ :=
  evaluateWithCache B (((cachedGroups B).drop 9).take 3)

def block6 (B : AdjMatrix 8) : ℤ :=
  evaluateWithCache B (((cachedGroups B).drop 12).take 3)

def block7 (B : AdjMatrix 8) : ℤ :=
  evaluateWithCache B (((cachedGroups B).drop 15).take 3)

def block8 (B : AdjMatrix 8) : ℤ :=
  evaluateWithCache B (((cachedGroups B).drop 18).take 3)

def block9 (B : AdjMatrix 8) : ℤ :=
  evaluateWithCache B (((cachedGroups B).drop 21).take 3)

def block10 (B : AdjMatrix 8) : ℤ :=
  evaluateWithCache B (((cachedGroups B).drop 24).take 3)

def block11 (B : AdjMatrix 8) : ℤ :=
  evaluateWithCache B (((cachedGroups B).drop 27).take 3)

def block12 (B : AdjMatrix 8) : ℤ :=
  evaluateWithCache B (((cachedGroups B).drop 30).take 3)

def block13 (B : AdjMatrix 8) : ℤ :=
  evaluateWithCache B (((cachedGroups B).drop 33).take 3)

def block14 (B : AdjMatrix 8) : ℤ :=
  evaluateWithCache B (((cachedGroups B).drop 36).take 3)

def block15 (B : AdjMatrix 8) : ℤ :=
  evaluateWithCache B (((cachedGroups B).drop 39).take 3)

def block16 (B : AdjMatrix 8) : ℤ :=
  evaluateWithCache B (((cachedGroups B).drop 42).take 3)

def block17 (B : AdjMatrix 8) : ℤ :=
  evaluateWithCache B (((cachedGroups B).drop 45).take 3)

def block18 (B : AdjMatrix 8) : ℤ :=
  evaluateWithCache B (((cachedGroups B).drop 48).take 3)

def block19 (B : AdjMatrix 8) : ℤ :=
  evaluateWithCache B (((cachedGroups B).drop 51).take 2)

theorem score_eq_blocks (B : AdjMatrix 8) : score B = block0 B + (block1 B + (block2 B + (block3 B + (block4 B + (block5 B + (block6 B + (block7 B + (block8 B + (block9 B + (block10 B + (block11 B + (block12 B + (block13 B + (block14 B + (block15 B + (block16 B + (block17 B + (block18 B + (block19 B))))))))))))))))))) := by
  have covered : (cachedGroups B).length ≤ ([3, 1, 3, 1, 1, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] : List ℕ).sum := by
    change 53 ≤ ([3, 1, 3, 1, 1, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] : List ℕ).sum
    decide +kernel
  rw [score, ← blockSum_eq B _ _ covered]
  simp only [blockSum, List.drop_drop, Nat.reduceAdd, List.drop_zero, add_zero,
    block0, block1, block2, block3, block4, block5, block6, block7, block8, block9, block10, block11, block12, block13, block14, block15, block16, block17, block18, block19]

def verifyPadded (word : ℕ) (padding : Array ℕ) : Bool :=
  (List.finRange 8).all fun i => (List.finRange 8).all fun j =>
    matrixFromRows 8 padding i j == matrix 8 word i j

theorem padded_eq (word : ℕ) (padding : Array ℕ) (checked : verifyPadded word padding = true) :
    matrixFromRows 8 padding = matrix 8 word := by
  funext i j
  have hi := List.all_eq_true.mp checked i (List.mem_finRange i)
  exact beq_iff_eq.mp (List.all_eq_true.mp hi j (List.mem_finRange j))

end Erdos23Certificate103R1H8


