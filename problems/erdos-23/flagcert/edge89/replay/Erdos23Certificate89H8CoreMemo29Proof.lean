import Erdos23Certificate89H8CoreMemo29Data

namespace Erdos23Certificate89H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core Erdos23Enumeration

private theorem window0 : checkIndexWindow checkOrbitMemo29 0 8 = true := by
  decide +kernel

private theorem window8 : checkIndexWindow checkOrbitMemo29 8 8 = true := by
  decide +kernel

private theorem window16 : checkIndexWindow checkOrbitMemo29 16 8 = true := by
  decide +kernel

private theorem window24 : checkIndexWindow checkOrbitMemo29 24 8 = true := by
  decide +kernel

private theorem window32 : checkIndexWindow checkOrbitMemo29 32 8 = true := by
  decide +kernel

private theorem window40 : checkIndexWindow checkOrbitMemo29 40 8 = true := by
  decide +kernel

private theorem window48 : checkIndexWindow checkOrbitMemo29 48 8 = true := by
  decide +kernel

private theorem window56 : checkIndexWindow checkOrbitMemo29 56 8 = true := by
  decide +kernel

private theorem window64 : checkIndexWindow checkOrbitMemo29 64 8 = true := by
  decide +kernel

private theorem window72 : checkIndexWindow checkOrbitMemo29 72 8 = true := by
  decide +kernel

private theorem window80 : checkIndexWindow checkOrbitMemo29 80 8 = true := by
  decide +kernel

private theorem window88 : checkIndexWindow checkOrbitMemo29 88 8 = true := by
  decide +kernel

private theorem window96 : checkIndexWindow checkOrbitMemo29 96 8 = true := by
  decide +kernel

private theorem window104 : checkIndexWindow checkOrbitMemo29 104 8 = true := by
  decide +kernel

private theorem window112 : checkIndexWindow checkOrbitMemo29 112 8 = true := by
  decide +kernel

private theorem window120 : checkIndexWindow checkOrbitMemo29 120 8 = true := by
  decide +kernel

private theorem memoChecked29 (a : Nat) (ha : a < memo29.size) : checkOrbitMemo29 a = true := by
  have bound : a < 128 := ha
  by_cases low8 : a < 8
  · exact checkIndexWindow_at checkOrbitMemo29 0 8 window0 (by omega) (by omega)
  by_cases low16 : a < 16
  · exact checkIndexWindow_at checkOrbitMemo29 8 8 window8 (by omega) (by omega)
  by_cases low24 : a < 24
  · exact checkIndexWindow_at checkOrbitMemo29 16 8 window16 (by omega) (by omega)
  by_cases low32 : a < 32
  · exact checkIndexWindow_at checkOrbitMemo29 24 8 window24 (by omega) (by omega)
  by_cases low40 : a < 40
  · exact checkIndexWindow_at checkOrbitMemo29 32 8 window32 (by omega) (by omega)
  by_cases low48 : a < 48
  · exact checkIndexWindow_at checkOrbitMemo29 40 8 window40 (by omega) (by omega)
  by_cases low56 : a < 56
  · exact checkIndexWindow_at checkOrbitMemo29 48 8 window48 (by omega) (by omega)
  by_cases low64 : a < 64
  · exact checkIndexWindow_at checkOrbitMemo29 56 8 window56 (by omega) (by omega)
  by_cases low72 : a < 72
  · exact checkIndexWindow_at checkOrbitMemo29 64 8 window64 (by omega) (by omega)
  by_cases low80 : a < 80
  · exact checkIndexWindow_at checkOrbitMemo29 72 8 window72 (by omega) (by omega)
  by_cases low88 : a < 88
  · exact checkIndexWindow_at checkOrbitMemo29 80 8 window80 (by omega) (by omega)
  by_cases low96 : a < 96
  · exact checkIndexWindow_at checkOrbitMemo29 88 8 window88 (by omega) (by omega)
  by_cases low104 : a < 104
  · exact checkIndexWindow_at checkOrbitMemo29 96 8 window96 (by omega) (by omega)
  by_cases low112 : a < 112
  · exact checkIndexWindow_at checkOrbitMemo29 104 8 window104 (by omega) (by omega)
  by_cases low120 : a < 120
  · exact checkIndexWindow_at checkOrbitMemo29 112 8 window112 (by omega) (by omega)
  exact checkIndexWindow_at checkOrbitMemo29 120 8 window120 (by omega) (by omega)

theorem memoGram_eq29 (B : Matrix 8) (tags : List (RootTag 8)) : memoGram29 B tags = fastTagged29 B tags := by
  have sym : ∀ a b, orbitFast29 a b = orbitFast29 b a := by
    apply core_orbitCoeff_symm
    intro a b
    simp only [indexed_eq29]
    exact core_denseCoeff_symm _ _ _ _ _ _
  unfold memoGram29
  rw [symmetricMemoCoefficient_eq memo29 orbitFast29 memoChecked29 sym, core_halfOrbitGramRoots _ _ _ _ _ sym]
  rfl

end Erdos23Certificate89H8Core
