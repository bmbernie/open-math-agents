import Erdos23Certificate87To88Pruned

/-! Connect the order-eight score checks to the full 87–88 edge case. -/

namespace Erdos23Certificate87To88

open Erdos23Enumeration FlagHosts8

theorem eliminates_of_host_checks
    (checks : ∀ i : Fin masks8.size, computedScore masks8[i.val] < 0)
    {A : AdjMatrix 25} (bad : CutObstruction 25 87 88 A) : False := by
  apply certificate_eliminates_obstruction (by decide) covered8
    ((groups.flatMap RootedRowGroup.plainRows).map fun (w, row) => (w, row.graphRow)) _ bad
  intro word member
  rw [← computedScore_eq]
  obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp member)
  exact checks ⟨i, hi⟩

end Erdos23Certificate87To88
