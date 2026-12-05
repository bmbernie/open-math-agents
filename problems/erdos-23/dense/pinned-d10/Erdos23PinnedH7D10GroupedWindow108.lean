import Erdos23PinnedH7D10Grouped

namespace Erdos23PinnedH7D10Grouped

set_option maxRecDepth 15000
set_option maxHeartbeats 0

def window108 : List ℕ := [0x41015, 0x4108b, 0x41125, 0x4200b, 0x42015, 0x4220b, 0x42215, 0x42225, 0x50003, 0x50203, 0x50803, 0x50a03]

private theorem checked108 : score 0x41015 < 0 := by
  decide +kernel

private theorem checked109 : score 0x4108b < 0 := by
  decide +kernel

private theorem checked110 : score 0x41125 < 0 := by
  decide +kernel

private theorem checked111 : score 0x4200b < 0 := by
  decide +kernel

private theorem checked112 : score 0x42015 < 0 := by
  decide +kernel

private theorem checked113 : score 0x4220b < 0 := by
  decide +kernel

private theorem checked114 : score 0x42215 < 0 := by
  decide +kernel

private theorem checked115 : score 0x42225 < 0 := by
  decide +kernel

private theorem checked116 : score 0x50003 < 0 := by
  decide +kernel

private theorem checked117 : score 0x50203 < 0 := by
  decide +kernel

private theorem checked118 : score 0x50803 < 0 := by
  decide +kernel

private theorem checked119 : score 0x50a03 < 0 := by
  decide +kernel

theorem checkedWindow108 (word : ℕ) (h : word ∈ window108) : score word < 0 := by
  simp only [window108, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked108
  · exact checked109
  · exact checked110
  · exact checked111
  · exact checked112
  · exact checked113
  · exact checked114
  · exact checked115
  · exact checked116
  · exact checked117
  · exact checked118
  · exact checked119

end Erdos23PinnedH7D10Grouped
