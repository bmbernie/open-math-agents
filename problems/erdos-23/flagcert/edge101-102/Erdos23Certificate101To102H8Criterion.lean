import FlagHosts8
import Erdos23Certificate101To102H8Score

/-! Connect the order-eight score checks to the 101–102 edge case. -/

namespace Erdos23Certificate101To102H8

open Erdos23Enumeration FlagHosts8

theorem eliminates_of_host_checks
    (checks : ∀ i : Fin masks8.size, score (matrix 8 masks8[i.val]) < 0)
    {A : AdjMatrix 25} (bad : CutObstruction 25 101 102 A) : False := by
  apply certificate_eliminates_obstruction (by decide) covered8 graphRows _ bad
  intro word member
  rw [← score_eq]
  obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp member)
  exact checks ⟨i, hi⟩

end Erdos23Certificate101To102H8

