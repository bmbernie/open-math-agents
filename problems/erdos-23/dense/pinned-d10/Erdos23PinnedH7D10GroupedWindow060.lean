import Erdos23PinnedH7D10Grouped

namespace Erdos23PinnedH7D10Grouped

set_option maxRecDepth 15000
set_option maxHeartbeats 0

def window060 : List ℕ := [0x30923, 0x30a03, 0x30a0b, 0x30a83, 0x30b03, 0x31083, 0x3108b, 0x31103, 0x3110b, 0x31123, 0x31803, 0x31883]

private theorem checked060 : score 0x30923 < 0 := by
  decide +kernel

private theorem checked061 : score 0x30a03 < 0 := by
  decide +kernel

private theorem checked062 : score 0x30a0b < 0 := by
  decide +kernel

private theorem checked063 : score 0x30a83 < 0 := by
  decide +kernel

private theorem checked064 : score 0x30b03 < 0 := by
  decide +kernel

private theorem checked065 : score 0x31083 < 0 := by
  decide +kernel

private theorem checked066 : score 0x3108b < 0 := by
  decide +kernel

private theorem checked067 : score 0x31103 < 0 := by
  decide +kernel

private theorem checked068 : score 0x3110b < 0 := by
  decide +kernel

private theorem checked069 : score 0x31123 < 0 := by
  decide +kernel

private theorem checked070 : score 0x31803 < 0 := by
  decide +kernel

private theorem checked071 : score 0x31883 < 0 := by
  decide +kernel

theorem checkedWindow060 (word : ℕ) (h : word ∈ window060) : score word < 0 := by
  simp only [window060, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked060
  · exact checked061
  · exact checked062
  · exact checked063
  · exact checked064
  · exact checked065
  · exact checked066
  · exact checked067
  · exact checked068
  · exact checked069
  · exact checked070
  · exact checked071

end Erdos23PinnedH7D10Grouped
