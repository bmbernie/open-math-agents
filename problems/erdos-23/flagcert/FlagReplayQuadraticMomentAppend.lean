import FlagReplayQuadraticMomentProof
namespace Erd23Core
theorem gramSquareScore_append (n : ℕ) (B : Matrix h) (k d size autos : ℕ)
    (roots : List (List (Fin h))) (left right : List (ℕ × Array Int)) (ranks : Array ℕ) :
    gramSquareScore n B k d size autos roots (left ++ right) ranks =
      gramSquareScore n B k d size autos roots left ranks +
        gramSquareScore n B k d size autos roots right ranks := by
  simp only [gramSquareScore, gramSquareRoot, List.map_append, List.sum_append, List.sum_map_add, mul_add]
end Erd23Core
