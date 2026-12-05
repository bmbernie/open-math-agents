import Erdos23Certificate104To104MatrixIndexed

/-! A checked, rectangular bit layout for constant host graphs. -/
namespace Erdos23Certificate104To104MatrixPaddedReplay

open Erdos23Enumeration Erdos23Certificate104To104VectorCounted
open Erdos23Certificate104To104MatrixIndexed (matrixCache)

private def padded (word : ℕ) : AdjMatrix 7 :=
  fun i j => word.testBit (7 * i.val + j.val)

def valid (word padding : ℕ) : Bool :=
  (List.finRange 7).all fun i => (List.finRange 7).all fun j =>
    padded padding i j == matrix 7 word i j

private theorem padded_eq (word padding : ℕ) (h : valid word padding = true) :
    padded padding = matrix 7 word := by
  funext i j
  have hi := List.all_eq_true.mp h i (List.mem_finRange i)
  exact beq_iff_eq.mp (List.all_eq_true.mp hi j (List.mem_finRange j))

def scorePaddedChunk (padding i : ℕ) : ℤ :=
  evaluateWithCache (padded padding) (((matrixCache (padded padding)).drop (3 * i)).take 3)

theorem scorePaddedChunk_eq (word padding i : ℕ) (h : valid word padding = true) :
    scorePaddedChunk padding i = scoreChunk word i := by
  rw [scorePaddedChunk, padded_eq _ _ h]
  exact Erdos23Certificate104To104MatrixIndexed.scoreMatrixChunk_eq word i

end Erdos23Certificate104To104MatrixPaddedReplay
