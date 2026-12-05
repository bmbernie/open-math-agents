import Erdos23Certificate101To102H8Wide7Data
import Erdos23Certificate101To102H8WideBridge
import FlagHosts8DeletionData
import FlagHosts7
import DeletionWordReplay

namespace Erdos23Certificate101To102H8Wide7

open Erdos23Enumeration Erdos23RegularEight Erdos23Certificate101To102H8Wide
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private def unionRowsAt (root : Fin 7) : List (List ℕ) :=
  let ts := (Erd23Core.orderedTriples 7).filter (Erd23Core.tripleOutside root)
  ts.map fun x => ts.map (Erd23Core.tripleUnion x)

private theorem unionRows_correct (root : Fin 7) : unionRows = unionRowsAt root := by
  fin_cases root <;> decide +kernel

private theorem rootPrepared_correct (A : AdjMatrix 7) (root : Fin 7) :
    rootPrepared (codeBank A root) = Erd23Core.threeRoot A root coeff factor := by
  unfold rootPrepared Erd23Core.threeRoot codeBank
  rw [unionRows_correct root]
  unfold unionRowsAt coeff
  rw [zip_map_sum]
  simp only [List.map_map]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  unfold rowPrepared
  rw [zip_map_sum]
  rfl

private theorem score_sem (A : AdjMatrix 7) :
    score A = Erd23Core.threeScore A coeff factor := by
  unfold score Erd23Core.threeScore
  exact congrArg List.sum (List.map_congr_left fun x _ => rootPrepared_correct A x)

private theorem factor_correct (u : ℕ) (lo : 3 ≤ u) (hi : u ≤ 6) :
    factor u = momentPairFactor 25 7 1 3 u := by
  have casesU : u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 := by omega
  rcases casesU with rfl | rfl | rfl | rfl <;> decide +kernel

private def group : RootedRowGroup 25 7 101 102 :=
  ⟨1, 0, momentBlockRows (r := 3) (by decide) 0 Erdos23Certificate101To102H8Group32.rows⟩

def graphRows : List (ℕ × GraphRow 25 7 101 102) :=
  group.plainRows.map fun (w,r) => (w,r.graphRow)

theorem score_eq (word : ℕ) : score (matrix 7 word) = certifiedScore graphRows (matrix 7 word) := by
  let A := matrix 7 word
  let roots := matchingFintype A 1 (matrix 1 0)
  have symm : Symmetric A := fun x y => adj_symm word x.val y.val
  have loopless (v : Fin 7) : A v v = false := by simp [A, matrix, adj]
  have coefficient : (fun a b : Fin 64 => coeff a.val b.val) =
      momentCoefficient Erdos23Certificate101To102H8Group32.rows := by
    funext a b
    rw [coeff_correct]
    exact congrFun (congrFun
      (vectorIndexedCoefficient_eq _ _ _ Erdos23Certificate101To102H8Group32.vectorsCorrect
        Erdos23Certificate101To102H8Group32.covers _ Erdos23Certificate101To102H8Group32.ranksCorrect) a) b
  change score A = _
  rw [score_sem, threeScore_eq 25 A symm loopless roots (by decide) codeBound_three_one coeff
    factor factor_correct, coefficient]
  rw [momentBlockExec_eq (lo := 101) (hi := 102) A roots (by decide) codeBound_three_one,
    cachedGroupedScoreExec_eq, groupedScoreExec_eq]
  rfl

theorem score8_eq_lookup (word : ℕ) (witnesses : Array (ℕ × ℕ))
    (checked : checkDeletionWords (h := 7) word FlagHosts7.masks7 witnesses = true)
    (valid : ∀ i : Fin FlagHosts7.masks7.size, values[i.val]?.getD 0 = score (matrix 7 FlagHosts7.masks7[i.val])) :
    Erdos23Certificate101To102H8Group32.group.evaluate (matrix 8 word)
      (degreePrunedRootSource (matrix 8 word) 1 0) =
        deletionLookupScore 7 values witnesses := by
  let B := matrix 8 word
  let big := Erdos23Certificate101To102H8Group32.group
  calc
    _ = cachedGroupedScoreExec B [⟨big.group, degreePrunedRootSource B 1 0⟩] := big.correct _ _
    _ = certifiedScore (graphRows.map fun (w,r) => (w,r.addHostVertex)) B := by
      rw [cachedGroupedScoreExec_eq, groupedScoreExec_eq]
      rfl
    _ = _ := by
      rw [certifiedScore_addHostVertex]
      exact (deletionLookupScore_eq word FlagHosts7.masks7 values witnesses (certifiedScore graphRows)
        (averageNumerator_relabel _) checked fun i => (valid i).trans (score_eq _)).symm

end Erdos23Certificate101To102H8Wide7


