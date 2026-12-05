import IndependentCoreMask

open N5Reduction.IndependentCoreMask
set_option maxRecDepth 15000
set_option maxHeartbeats 0

namespace Alpha12MaskChecks

def rows304 : List (Term 13) := [
  ⟨345982, .cut 0x79f, -17⟩,
  ⟨345982, .cut 0x5df, -17⟩,
  ⟨435268, .cut 0xa7f, -17⟩,
  ⟨558036, .cut 0x503, -16⟩,
  ⟨234375, .cut 0xa18, -16⟩,
  ⟨234375, .cut 0x238, -16⟩,
  ⟨468750, .cut 0x78, -16⟩,
  ⟨89286, .cut 0x87, -15⟩,
  ⟨189732, .cut 0x1f, -19⟩
]
theorem checked304 : verifies 85 9 4 12 0x7c438f1c2383028c00 rows304 = true := by decide +kernel

end Alpha12MaskChecks
