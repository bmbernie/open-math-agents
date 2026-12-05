import Erdos23Certificate90H8Score

namespace Erdos23Certificate90H8

open Erdos23Enumeration

theorem eliminates_of_hostChecks {A : AdjMatrix 25} (bad : CutObstruction 25 90 90 A)
    (checked : ∀ i : Fin FlagHosts8.masks8.size, score (matrix 8 FlagHosts8.masks8[i.val]) < 0) :
    False := by
  apply certificate_eliminates_obstruction (by decide : 8 ≤ 25) FlagHosts8.covered8 graphRows _ bad
  intro word hw
  rw [← score_eq]
  obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.1 hw)
  exact checked ⟨i, hi⟩

end Erdos23Certificate90H8

#print axioms Erdos23Certificate90H8.eliminates_of_hostChecks
