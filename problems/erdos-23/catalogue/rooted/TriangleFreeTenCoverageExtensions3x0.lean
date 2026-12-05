import TriangleFreeTenCoverageData

namespace TriangleFreeTenCoverage
open Erdos23Enumeration Erdos23Catalogue.LocalReplay

private def extensions : List Extension := [
  ⟨0x0, #[ 0x0 ], [0], (1,0x21000000000)⟩,
  ⟨0x1, #[ 0x2, 0x6 ], [1, 2], (3,0x12000010002000000000000002100010001000000000000012000000000)⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked : checkExtensions 2 0 masks3 extensions = true := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem sameWords : checkSources masks2 0 (extensions.map Extension.source) = true := by
  decide +kernel

theorem extensionWindow3x0 (i : Fin masks2.maskArray.size)
    (hi : 0 ≤ i.val ∧ i.val < 2) :
    ∃ (targets : Array ℕ) (witnesses : ℕ × ℕ),
      checkLocalExtensions 2 0 masks2.maskArray[i.val] targets witnesses = true ∧
        targets.toList ⊆ masks3.maskArray.toList :=
  checked_local_extensions checked sameWords i hi

end TriangleFreeTenCoverage
