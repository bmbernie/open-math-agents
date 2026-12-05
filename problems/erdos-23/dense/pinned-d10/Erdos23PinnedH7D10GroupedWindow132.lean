import Erdos23PinnedH7D10Grouped

namespace Erdos23PinnedH7D10Grouped

set_option maxRecDepth 15000
set_option maxHeartbeats 0

def window132 : List ℕ := [0x61015, 0x61095, 0x6188b, 0x62115, 0x62215, 0x6280b, 0x6298b, 0x6300b, 0x63015, 0x6308b, 0x63115, 0x63303]

private theorem checked132 : score 0x61015 < 0 := by
  decide +kernel

private theorem checked133 : score 0x61095 < 0 := by
  decide +kernel

private theorem checked134 : score 0x6188b < 0 := by
  decide +kernel

private theorem checked135 : score 0x62115 < 0 := by
  decide +kernel

private theorem checked136 : score 0x62215 < 0 := by
  decide +kernel

private theorem checked137 : score 0x6280b < 0 := by
  decide +kernel

private theorem checked138 : score 0x6298b < 0 := by
  decide +kernel

private theorem checked139 : score 0x6300b < 0 := by
  decide +kernel

private theorem checked140 : score 0x63015 < 0 := by
  decide +kernel

private theorem checked141 : score 0x6308b < 0 := by
  decide +kernel

private theorem checked142 : score 0x63115 < 0 := by
  decide +kernel

private theorem checked143 : score 0x63303 < 0 := by
  decide +kernel

theorem checkedWindow132 (word : ℕ) (h : word ∈ window132) : score word < 0 := by
  simp only [window132, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked132
  · exact checked133
  · exact checked134
  · exact checked135
  · exact checked136
  · exact checked137
  · exact checked138
  · exact checked139
  · exact checked140
  · exact checked141
  · exact checked142
  · exact checked143

end Erdos23PinnedH7D10Grouped
