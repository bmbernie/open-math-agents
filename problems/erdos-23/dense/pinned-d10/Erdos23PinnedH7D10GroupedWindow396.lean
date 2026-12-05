import Erdos23PinnedH7D10Grouped

namespace Erdos23PinnedH7D10Grouped

set_option maxRecDepth 15000
set_option maxHeartbeats 0

def window396 : List ℕ := [0x19000b, 0x191103, 0x191113, 0x191123, 0x192100, 0x19210b, 0x193303, 0x1a0015, 0x1a220b, 0x1a2215, 0x1a2803, 0x1a2a00]

private theorem checked396 : score 0x19000b < 0 := by
  decide +kernel

private theorem checked397 : score 0x191103 < 0 := by
  decide +kernel

private theorem checked398 : score 0x191113 < 0 := by
  decide +kernel

private theorem checked399 : score 0x191123 < 0 := by
  decide +kernel

private theorem checked400 : score 0x192100 < 0 := by
  decide +kernel

private theorem checked401 : score 0x19210b < 0 := by
  decide +kernel

private theorem checked402 : score 0x193303 < 0 := by
  decide +kernel

private theorem checked403 : score 0x1a0015 < 0 := by
  decide +kernel

private theorem checked404 : score 0x1a220b < 0 := by
  decide +kernel

private theorem checked405 : score 0x1a2215 < 0 := by
  decide +kernel

private theorem checked406 : score 0x1a2803 < 0 := by
  decide +kernel

private theorem checked407 : score 0x1a2a00 < 0 := by
  decide +kernel

theorem checkedWindow396 (word : ℕ) (h : word ∈ window396) : score word < 0 := by
  simp only [window396, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked396
  · exact checked397
  · exact checked398
  · exact checked399
  · exact checked400
  · exact checked401
  · exact checked402
  · exact checked403
  · exact checked404
  · exact checked405
  · exact checked406
  · exact checked407

end Erdos23PinnedH7D10Grouped
