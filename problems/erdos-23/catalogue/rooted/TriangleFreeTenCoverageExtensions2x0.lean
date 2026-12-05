import TriangleFreeTenCoverageData

namespace TriangleFreeTenCoverage
open Erdos23Enumeration Erdos23Catalogue.LocalReplay

private def extensions : List Extension := [
  ⟨0x0, #[ 0x0, 0x1 ], [0, 1], (2,0x1000010001000000000000001000000000)⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked : checkExtensions 1 0 masks2 extensions = true := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem sameWords : checkSources masks1 0 (extensions.map Extension.source) = true := by
  decide +kernel

theorem extensionWindow2x0 (i : Fin masks1.maskArray.size)
    (hi : 0 ≤ i.val ∧ i.val < 1) :
    ∃ (targets : Array ℕ) (witnesses : ℕ × ℕ),
      checkLocalExtensions 1 0 masks1.maskArray[i.val] targets witnesses = true ∧
        targets.toList ⊆ masks2.maskArray.toList :=
  checked_local_extensions checked sameWords i hi

end TriangleFreeTenCoverage
