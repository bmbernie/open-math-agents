import Erdos23PinnedH7D10Grouped

namespace Erdos23PinnedH7D10Grouped

set_option maxRecDepth 15000
set_option maxHeartbeats 0

def window120 : List ℕ := [0x51003, 0x51203, 0x5188b, 0x52203, 0x5288b, 0x53303, 0x5330b, 0x54003, 0x54203, 0x60015, 0x60095, 0x60895]

private theorem checked120 : score 0x51003 < 0 := by
  decide +kernel

private theorem checked121 : score 0x51203 < 0 := by
  decide +kernel

private theorem checked122 : score 0x5188b < 0 := by
  decide +kernel

private theorem checked123 : score 0x52203 < 0 := by
  decide +kernel

private theorem checked124 : score 0x5288b < 0 := by
  decide +kernel

private theorem checked125 : score 0x53303 < 0 := by
  decide +kernel

private theorem checked126 : score 0x5330b < 0 := by
  decide +kernel

private theorem checked127 : score 0x54003 < 0 := by
  decide +kernel

private theorem checked128 : score 0x54203 < 0 := by
  decide +kernel

private theorem checked129 : score 0x60015 < 0 := by
  decide +kernel

private theorem checked130 : score 0x60095 < 0 := by
  decide +kernel

private theorem checked131 : score 0x60895 < 0 := by
  decide +kernel

theorem checkedWindow120 (word : ℕ) (h : word ∈ window120) : score word < 0 := by
  simp only [window120, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked120
  · exact checked121
  · exact checked122
  · exact checked123
  · exact checked124
  · exact checked125
  · exact checked126
  · exact checked127
  · exact checked128
  · exact checked129
  · exact checked130
  · exact checked131

end Erdos23PinnedH7D10Grouped
