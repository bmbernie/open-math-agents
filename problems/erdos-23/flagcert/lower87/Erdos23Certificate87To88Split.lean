import Erdos23Certificate87To88Large
import Erdos23Certificate87To88SmallValues
import FlagHosts8DeletionData

namespace Erdos23Certificate87To88
open Erdos23Enumeration
set_option maxRecDepth 20000
set_option maxHeartbeats 0

def splitRows : List (ℕ × GraphRow 25 8 87 88) :=
  largeRows ++ Small.smallRows.map fun (weight, row) => (weight, row.addHostVertex)

private theorem originalRows_eq :
    ((groups.flatMap RootedRowGroup.plainRows).map fun (weight, row) => (weight, row.graphRow)) =
      (Small.smallRows.map fun (weight, row) => (weight, row.addHostVertex)) ++ largeRows := by
  rfl

theorem computedScore_eq_splitRows (word : ℕ) :
    computedScore word = certifiedScore splitRows (matrix 8 word) := by
  rw [computedScore_eq, originalRows_eq]
  simp only [splitRows, certifiedScore, averageNumerator, List.map_append, List.sum_append,
    Finset.sum_add_distrib]
  exact add_comm _ _

theorem split_estimate (word : ℕ) (witnesses : Array (ℕ × ℕ))
    (valid : checkDeletionWords (h := 7) word FlagHosts7.masks7 witnesses = true)
    (valuesCorrect : ∀ i : Fin FlagHosts7.masks7.size,
      Small.smallValues[i.val]?.getD 0 = Small.smallScore FlagHosts7.masks7[i.val]) :
    computedScore word = largeScore word + deletionLookupScore 7 Small.smallValues witnesses := by
  rw [computedScore_eq_splitRows, largeScore_eq]
  exact certifiedScore_withDeletionLookup largeRows Small.smallRows word FlagHosts7.masks7
    Small.smallValues witnesses valid fun i => (valuesCorrect i).trans (Small.smallScore_eq _)

end Erdos23Certificate87To88
