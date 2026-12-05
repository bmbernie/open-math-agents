import TriangleFreeTenCoverageData

namespace TriangleFreeTenCoverage
open Erdos23Enumeration Erdos23Catalogue.LocalReplay

private def extensions : List Extension := [
  ⟨0x0, #[ 0x0 ], [0], (1,0x321000000000)⟩,
  ⟨0x2, #[ 0x8, 0x12 ], [1, 4], (2,0x321000010002000000000000231000000000)⟩,
  ⟨0x6, #[ 0x18, 0x38, 0x1a, 0x1e ], [2, 3, 5, 6], (5,0x231000010004000000000000321000030003000000000000230100020002000000000000231000020001000000000000231000000000)⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked : checkExtensions 3 0 masks4 extensions = true := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem sameWords : checkSources masks3 0 (extensions.map Extension.source) = true := by
  decide +kernel

theorem extensionWindow4x0 (i : Fin masks3.maskArray.size)
    (hi : 0 ≤ i.val ∧ i.val < 3) :
    ∃ (targets : Array ℕ) (witnesses : ℕ × ℕ),
      checkLocalExtensions 3 0 masks3.maskArray[i.val] targets witnesses = true ∧
        targets.toList ⊆ masks4.maskArray.toList :=
  checked_local_extensions checked sameWords i hi

end TriangleFreeTenCoverage
