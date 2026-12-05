import Erdos23PinnedH7D10Grouped

namespace Erdos23PinnedH7D10Grouped

set_option maxRecDepth 15000
set_option maxHeartbeats 0

def window144 : List ℕ := [0x6330b, 0x63315, 0x64000, 0x64001, 0x64015, 0x64095, 0x64800, 0x6484b, 0x65015, 0x66115, 0x67015, 0x6708b]

private theorem checked144 : score 0x6330b < 0 := by
  decide +kernel

private theorem checked145 : score 0x63315 < 0 := by
  decide +kernel

private theorem checked146 : score 0x64000 < 0 := by
  decide +kernel

private theorem checked147 : score 0x64001 < 0 := by
  decide +kernel

private theorem checked148 : score 0x64015 < 0 := by
  decide +kernel

private theorem checked149 : score 0x64095 < 0 := by
  decide +kernel

private theorem checked150 : score 0x64800 < 0 := by
  decide +kernel

private theorem checked151 : score 0x6484b < 0 := by
  decide +kernel

private theorem checked152 : score 0x65015 < 0 := by
  decide +kernel

private theorem checked153 : score 0x66115 < 0 := by
  decide +kernel

private theorem checked154 : score 0x67015 < 0 := by
  decide +kernel

private theorem checked155 : score 0x6708b < 0 := by
  decide +kernel

theorem checkedWindow144 (word : ℕ) (h : word ∈ window144) : score word < 0 := by
  simp only [window144, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked144
  · exact checked145
  · exact checked146
  · exact checked147
  · exact checked148
  · exact checked149
  · exact checked150
  · exact checked151
  · exact checked152
  · exact checked153
  · exact checked154
  · exact checked155

end Erdos23PinnedH7D10Grouped
