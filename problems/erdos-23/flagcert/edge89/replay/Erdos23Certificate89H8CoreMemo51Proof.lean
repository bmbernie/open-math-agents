import Erdos23Certificate89H8CoreMemo51Data

namespace Erdos23Certificate89H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core Erdos23Enumeration

private theorem window0 : checkIndexWindow checkOrbitMemo51 0 8 = true := by
  decide +kernel

private theorem window8 : checkIndexWindow checkOrbitMemo51 8 8 = true := by
  decide +kernel

private theorem window16 : checkIndexWindow checkOrbitMemo51 16 8 = true := by
  decide +kernel

private theorem window24 : checkIndexWindow checkOrbitMemo51 24 8 = true := by
  decide +kernel

private theorem memoChecked51 (a : Nat) (ha : a < memo51.size) : checkOrbitMemo51 a = true := by
  have bound : a < 32 := ha
  by_cases low8 : a < 8
  · exact checkIndexWindow_at checkOrbitMemo51 0 8 window0 (by omega) (by omega)
  by_cases low16 : a < 16
  · exact checkIndexWindow_at checkOrbitMemo51 8 8 window8 (by omega) (by omega)
  by_cases low24 : a < 24
  · exact checkIndexWindow_at checkOrbitMemo51 16 8 window16 (by omega) (by omega)
  exact checkIndexWindow_at checkOrbitMemo51 24 8 window24 (by omega) (by omega)

theorem memoGram_eq51 (B : Matrix 8) (tags : List (RootTag 8)) : memoGram51 B tags = fastTagged51 B tags := by
  have sym : ∀ a b, orbitFast51 a b = orbitFast51 b a := by
    apply core_orbitCoeff_symm
    intro a b
    simp only [indexed_eq51]
    exact core_denseCoeff_symm _ _ _ _ _ _
  unfold memoGram51
  rw [symmetricMemoCoefficient_eq memo51 orbitFast51 memoChecked51 sym, core_halfOrbitGramRoots _ _ _ _ _ sym]
  rfl

end Erdos23Certificate89H8Core
