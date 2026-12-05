import Erdos23Certificate89H8Matrix30PackedVectors

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erdos23RegularEight Erdos23Certificate89H8Group30
set_option maxHeartbeats 0
set_option maxRecDepth 22000


theorem matrixRows30_104 (j : Fin 4) :
    preparedGramRowOK table30 vectors (j.val + 104) = true := by
  fin_cases j
  · apply preparedGramRowOK_of_packed table30 vectors radix30 51875 (by decide)
      (gramVectorBounds_spec _ _ _ digitBound30) ⟨104, by decide⟩ 17984208624561283809375000 (by decide)
      (by decide) dotBound30
    · decide +kernel
    · refine Eq.trans ?_ (packedGramRow_eq_cached radix30 110 vectors packedInputs30 _ packedInputsOK30).symm
      decide +kernel
  · apply preparedGramRowOK_of_packed table30 vectors radix30 51875 (by decide)
      (gramVectorBounds_spec _ _ _ digitBound30) ⟨105, by decide⟩ 17984208624561283809375000 (by decide)
      (by decide) dotBound30
    · decide +kernel
    · refine Eq.trans ?_ (packedGramRow_eq_cached radix30 110 vectors packedInputs30 _ packedInputsOK30).symm
      decide +kernel
  · apply preparedGramRowOK_of_packed table30 vectors radix30 51875 (by decide)
      (gramVectorBounds_spec _ _ _ digitBound30) ⟨106, by decide⟩ 17984208624561283809375000 (by decide)
      (by decide) dotBound30
    · decide +kernel
    · refine Eq.trans ?_ (packedGramRow_eq_cached radix30 110 vectors packedInputs30 _ packedInputsOK30).symm
      decide +kernel
  · apply preparedGramRowOK_of_packed table30 vectors radix30 51875 (by decide)
      (gramVectorBounds_spec _ _ _ digitBound30) ⟨107, by decide⟩ 17984208624561283809375000 (by decide)
      (by decide) dotBound30
    · decide +kernel
    · refine Eq.trans ?_ (packedGramRow_eq_cached radix30 110 vectors packedInputs30 _ packedInputsOK30).symm
      decide +kernel

end Erdos23Certificate89H8Core
