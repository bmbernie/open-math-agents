import Erdos23Certificate100H9Criterion
import Erdos23Certificate100H8SmallEmpty
import Erdos23Certificate100H9LargeEmpty

namespace Erdos23Certificate100H9
open Erdos23Enumeration

private def sampleWords : Array ℕ := #[0]
private def sampleScores : Array ℤ := #[7510784905609501663601927191596810240000]
private def sampleWitnesses : Array (ℕ × ℕ) := #[(0, 16434824), (0, 16434824), (0, 16434824), (0, 16434824), (0, 16434824), (0, 16434824), (0, 16434824), (0, 16434824), (0, 16434824)]

private theorem scoreAtEmpty (i : Fin sampleWords.size) :
    sampleScores[i.val]?.getD 0 =
      certifiedScore Erdos23Certificate100H8Small.graphRows (matrix 8 sampleWords[i.val]) := by
  have hi : i.val = 0 := by
    have b : i.val < 1 := i.isLt
    omega
  have c : certifiedScore Erdos23Certificate100H8Small.graphRows (matrix 8 0) = (7510784905609501663601927191596810240000) :=
    (Erdos23Certificate100H8Small.score_eq _).symm.trans Erdos23Certificate100H8Small.score_empty
  simpa [sampleScores, sampleWords, hi] using c.symm

theorem checked0 : score 0 < 0 := by
  unfold score rows
  rw [certifiedScore_withDeletionLookup Erdos23Certificate100H9Large.rows
    Erdos23Certificate100H8Small.graphRows 0 sampleWords sampleScores sampleWitnesses
    (by decide +kernel) scoreAtEmpty]
  rw [← Erdos23Certificate100H9Large.score_eq, Erdos23Certificate100H9Large.score_empty]
  decide +kernel

#print axioms checked0

end Erdos23Certificate100H9
