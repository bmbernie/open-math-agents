import Erdos23Certificate104To104Vector
import AggregateMomentTwoReplay

namespace Erdos23Certificate104To104IndexedGroup18
open Erdos23Enumeration Erdos23RegularEight Erdos23Certificate104To104Vector
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def coefficient (a b : ℕ) : ℤ := vectorIndexedCoefficient codes18 vectors18 ranks18 (Fin.ofNat 128 a) (Fin.ofNat 128 b)
def averaged := listAveragedTwo (matrix 3 0x3) coefficient

theorem averaged_eq : averaged = averagedTwoCoefficients (matrix 3 0x3) coefficient := by
  funext a b
  exact listAveragedTwo_eq _ _ a b

def group : EvaluatedRootGroup 25 7 104 104 where
  group := Erdos23Certificate104To104Vector.group18.group
  evaluate B roots :=
    let _ : Decidable (Symmetric B) := inferInstanceAs (Decidable (∀ x y, B x y = B y x))
    if h : Symmetric B then aggregateMomentTwoOrbitBlockIndexed 25 B (matrix 3 0x3) averaged
    else Erdos23Certificate104To104Vector.group18.evaluate B roots
  correct B roots := by
    let _ : Decidable (Symmetric B) := inferInstanceAs (Decidable (∀ x y, B x y = B y x))
    change (if h : Symmetric B then aggregateMomentTwoOrbitBlockIndexed 25 B (matrix 3 0x3) averaged
      else Erdos23Certificate104To104Vector.group18.evaluate B roots) = _
    split
    · rename_i hs
      let rt : CompactRootTable B 3 0x3 := ⟨compactRootLists B 3 (matrix 3 0x3), rfl⟩
      rw [aggregateMomentTwoOrbitBlockIndexed_eq, compactMomentTwoOrbitBlock_eq 25 hs rt coefficient averaged averaged_eq,
        compactMomentTwoBlock_eq 25 B rt roots codeBound_two_three]
      have identify (a : Fin 128) : Fin.ofNat 128 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      simp only [coefficient, identify]
      exact Erdos23Certificate104To104Vector.group18.correct B roots
    · exact Erdos23Certificate104To104Vector.group18.correct B roots

end Erdos23Certificate104To104IndexedGroup18
