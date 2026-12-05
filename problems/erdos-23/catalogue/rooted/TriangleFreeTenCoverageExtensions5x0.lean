import TriangleFreeTenCoverageData

namespace TriangleFreeTenCoverage
open Erdos23Enumeration Erdos23Catalogue.LocalReplay

private def extensions : List Extension := [
  ⟨0x0, #[ 0x0 ], [0], (1,0x4321000000000)⟩,
  ⟨0x8, #[ 0x40 ], [1], (1,0x3421000000000)⟩,
  ⟨0x18, #[ 0xc0, 0x188 ], [2, 7], (2,0x3410200010004000000000003421000000000)⟩,
  ⟨0x38, #[ 0x1c0, 0x3c0, 0x1c8 ], [3, 4, 8], (5,0x3421000010008000000000003410200020004000000000003420100020002000000000003421000020001000000000003421000000000)⟩,
  ⟨0x12, #[ 0x88, 0x188 ], [5, 7], (5,0x3241000010008000000000002340100010004000000000001243000010002000000000000342100010001000000000003241000000000)⟩,
  ⟨0x1a, #[ 0xc8, 0x1c8, 0xd2, 0x19a ], [6, 8, 12, 13], (6,0x3241000010008000000000004321000030006000000000000412300020004000000000003421000020002000000000000142300010001000000000003241000000000)⟩,
  ⟨0x1e, #[ 0xd8, 0x1d8, 0x1f8 ], [9, 10, 11], (7,0x324100002000c000000000003241000010008000000000002341000010004000000000001043200020003000000000001043200010002000000000000143200010001000000000003241000000000)⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked : checkExtensions 4 0 masks5 extensions = true := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem sameWords : checkSources masks4 0 (extensions.map Extension.source) = true := by
  decide +kernel

theorem extensionWindow5x0 (i : Fin masks4.maskArray.size)
    (hi : 0 ≤ i.val ∧ i.val < 7) :
    ∃ (targets : Array ℕ) (witnesses : ℕ × ℕ),
      checkLocalExtensions 4 0 masks4.maskArray[i.val] targets witnesses = true ∧
        targets.toList ⊆ masks5.maskArray.toList :=
  checked_local_extensions checked sameWords i hi

end TriangleFreeTenCoverage
