import Erdos23Certificate100H8SmallScore
import Erdos23Certificate100H9LargeScore
import TriangleFreeTenCoverageLayer9
import FlagHosts8
import DeletionWordReplay

/-! Combine the nine-vertex scores with the lifted eight-vertex rows. -/
namespace Erdos23Certificate100H9

open Erdos23Enumeration FlagHosts8

def rows : List (ℕ × GraphRow 25 9 100 100) :=
  Erdos23Certificate100H9Large.rows ++
    Erdos23Certificate100H8Small.graphRows.map fun (weight, row) => (weight, row.addHostVertex)

noncomputable def score (word : ℕ) : ℤ := certifiedScore rows (matrix 9 word)

theorem score_eq_deletions (word : ℕ) (values : Array ℤ) (witnesses : Array (ℕ × ℕ))
    (valid : checkDeletionWords (h := 8) word masks8 witnesses = true)
    (checked : ∀ i : Fin masks8.size, values[i.val]?.getD 0 =
      Erdos23Certificate100H8Small.score (matrix 8 masks8[i.val])) :
    score word =
      Erdos23Certificate100H9Large.score (matrix 9 word) + deletionLookupScore 8 values witnesses := by
  unfold score rows
  rw [Erdos23Certificate100H9Large.score_eq]
  exact certifiedScore_withDeletionLookup Erdos23Certificate100H9Large.rows
    Erdos23Certificate100H8Small.graphRows word masks8 values witnesses valid
    (fun i => (checked i).trans (Erdos23Certificate100H8Small.score_eq _))

theorem eliminates_of_host_checks
    (checks : ∀ i : Fin TriangleFreeTenCoverage.masks9.maskArray.size,
      score TriangleFreeTenCoverage.masks9.maskArray[i.val] < 0)
    {A : AdjMatrix 25} (bad : CutObstruction 25 100 100 A) : False := by
  apply certificate_eliminates_obstruction (by decide) TriangleFreeTenCoverage.covered9 rows _ bad
  intro word member
  obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp member)
  exact checks ⟨i, hi⟩

end Erdos23Certificate100H9
