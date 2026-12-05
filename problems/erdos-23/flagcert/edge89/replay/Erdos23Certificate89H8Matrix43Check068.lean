import Erdos23Certificate89H8Matrix43PackedVectors

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erdos23RegularEight Erdos23Certificate89H8Group43
set_option maxHeartbeats 0
set_option maxRecDepth 22000


theorem matrixRows43_68 (j : Fin 4) :
    preparedGramRowOK table43 vectors (j.val + 68) = true := by
  fin_cases j
  · apply preparedGramRowOK_of_packed table43 vectors radix43 47035 (by decide)
      (gramVectorBounds_spec _ _ _ digitBound43) ⟨68, by decide⟩ 19172746438348304877269700 (by decide)
      (by decide) dotBound43
    · decide +kernel
    · refine Eq.trans ?_ (packedGramRow_eq_cached radix43 81 vectors packedInputs43 _ packedInputsOK43).symm
      decide +kernel
  · apply preparedGramRowOK_of_packed table43 vectors radix43 47035 (by decide)
      (gramVectorBounds_spec _ _ _ digitBound43) ⟨69, by decide⟩ 19172746438348304877269700 (by decide)
      (by decide) dotBound43
    · decide +kernel
    · refine Eq.trans ?_ (packedGramRow_eq_cached radix43 81 vectors packedInputs43 _ packedInputsOK43).symm
      decide +kernel
  · apply preparedGramRowOK_of_packed table43 vectors radix43 47035 (by decide)
      (gramVectorBounds_spec _ _ _ digitBound43) ⟨70, by decide⟩ 19172746438348304877269700 (by decide)
      (by decide) dotBound43
    · decide +kernel
    · refine Eq.trans ?_ (packedGramRow_eq_cached radix43 81 vectors packedInputs43 _ packedInputsOK43).symm
      decide +kernel
  · apply preparedGramRowOK_of_packed table43 vectors radix43 47035 (by decide)
      (gramVectorBounds_spec _ _ _ digitBound43) ⟨71, by decide⟩ 19172746438348304877269700 (by decide)
      (by decide) dotBound43
    · decide +kernel
    · refine Eq.trans ?_ (packedGramRow_eq_cached radix43 81 vectors packedInputs43 _ packedInputsOK43).symm
      decide +kernel

end Erdos23Certificate89H8Core
