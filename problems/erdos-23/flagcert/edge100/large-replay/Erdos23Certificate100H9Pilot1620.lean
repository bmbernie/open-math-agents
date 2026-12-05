import Erdos23Certificate100H9Criterion
import Erdos23Certificate100H9LargeChecked1620
import Erdos23Certificate100H8SmallPilot075Checked

namespace Erdos23Certificate100H9

open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private def smallMasks : Array ℕ := #[0x4082113]
private def smallScores : Array ℤ := #[-1980764687070632659589823685724173393920]
private def witnesses : Array (ℕ × ℕ) := #[(0, 7570801), (0, 11570391), (0, 13967128), (0, 14498316), (0, 14797909), (0, 2278899), (0, 4675132), (0, 5206824), (0, 7570801)]

private theorem allSmall (i : Fin smallMasks.size) :
    smallScores[i.val]?.getD 0 =
      Erdos23Certificate100H8Small.score (matrix 8 smallMasks[i.val]) := by
  have zero : i.val = 0 := by
    have small : i.val < 1 := i.isLt
    omega
  have index : i = ⟨0, by decide⟩ := Fin.ext zero
  subst i
  exact Erdos23Certificate100H8Small.smallChecked75.symm

private theorem lookupScore : score 0x181830c40 =
    Erdos23Certificate100H9Large.score (matrix 9 0x181830c40) +
      deletionLookupScore 8 smallScores witnesses := by
  unfold score rows
  rw [Erdos23Certificate100H9Large.score_eq]
  exact certifiedScore_withDeletionLookup Erdos23Certificate100H9Large.rows
    Erdos23Certificate100H8Small.graphRows 0x181830c40 smallMasks smallScores witnesses
    (by decide +kernel)
    (fun i => (allSmall i).trans (Erdos23Certificate100H8Small.score_eq _))

theorem checked1620 : score 0x181830c40 < 0 := by
  rw [lookupScore, largeChecked1620]
  decide +kernel

#print axioms checked1620
end Erdos23Certificate100H9

