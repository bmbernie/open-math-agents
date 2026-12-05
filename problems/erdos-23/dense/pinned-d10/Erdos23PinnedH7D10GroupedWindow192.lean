import Erdos23PinnedH7D10Grouped

namespace Erdos23PinnedH7D10Grouped

set_option maxRecDepth 15000
set_option maxHeartbeats 0

def window192 : List ℕ := [0x74003, 0x7400b, 0x7404b, 0x74203, 0x74803, 0x7480b, 0x7484b, 0x74a03, 0x74b03, 0x75083, 0x7580b, 0x76100]

private theorem checked192 : score 0x74003 < 0 := by
  decide +kernel

private theorem checked193 : score 0x7400b < 0 := by
  decide +kernel

private theorem checked194 : score 0x7404b < 0 := by
  decide +kernel

private theorem checked195 : score 0x74203 < 0 := by
  decide +kernel

private theorem checked196 : score 0x74803 < 0 := by
  decide +kernel

private theorem checked197 : score 0x7480b < 0 := by
  decide +kernel

private theorem checked198 : score 0x7484b < 0 := by
  decide +kernel

private theorem checked199 : score 0x74a03 < 0 := by
  decide +kernel

private theorem checked200 : score 0x74b03 < 0 := by
  decide +kernel

private theorem checked201 : score 0x75083 < 0 := by
  decide +kernel

private theorem checked202 : score 0x7580b < 0 := by
  decide +kernel

private theorem checked203 : score 0x76100 < 0 := by
  decide +kernel

theorem checkedWindow192 (word : ℕ) (h : word ∈ window192) : score word < 0 := by
  simp only [window192, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked192
  · exact checked193
  · exact checked194
  · exact checked195
  · exact checked196
  · exact checked197
  · exact checked198
  · exact checked199
  · exact checked200
  · exact checked201
  · exact checked202
  · exact checked203

end Erdos23PinnedH7D10Grouped
