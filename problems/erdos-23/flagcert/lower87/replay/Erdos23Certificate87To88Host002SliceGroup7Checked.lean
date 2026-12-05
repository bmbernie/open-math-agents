import Erdos23Certificate87To88Host002SliceGroup7Part0
import Erdos23Certificate87To88Host002SliceGroup7Part1
import Erdos23Certificate87To88Host002SliceGroup7Part2
import Erdos23Certificate87To88Host002SliceGroup7Part3
import Erdos23Certificate87To88Host002SliceGroup7Part4
import Erdos23Certificate87To88Host002SliceGroup7Part5
import Erdos23Certificate87To88Host002SliceGroup7Part6
import Erdos23Certificate87To88Host002SliceGroup7Part7

namespace Erdos23Certificate87To88
open Erdos23Enumeration Erdos23Certificate87To88Slices002Group7

theorem checked2Group7 : score7 (packedMatrix 8 0x21) = (-105271597574860082135040000) := by
  change (EvaluatedRootGroup.prunedPair 0x0 rows).evaluate B (degreePrunedRootSource B 6 0x0) = _
  rw [← sum_pairScoreSlice (k := 5) 0x0 rows B (degreePrunedRootSource B 6 0x0)]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change pairScoreSlice 0x0 rows B (0 : Fin 8) + (pairScoreSlice 0x0 rows B (1 : Fin 8) + (pairScoreSlice 0x0 rows B (2 : Fin 8) + (pairScoreSlice 0x0 rows B (3 : Fin 8) + (pairScoreSlice 0x0 rows B (4 : Fin 8) + (pairScoreSlice 0x0 rows B (5 : Fin 8) + (pairScoreSlice 0x0 rows B (6 : Fin 8) + (pairScoreSlice 0x0 rows B (7 : Fin 8) + 0))))))) = _
  rw [part0, part1, part2, part3, part4, part5, part6, part7]
  decide +kernel

end Erdos23Certificate87To88


