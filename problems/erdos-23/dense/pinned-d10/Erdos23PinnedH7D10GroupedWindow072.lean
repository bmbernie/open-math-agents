import Erdos23PinnedH7D10Grouped

namespace Erdos23PinnedH7D10Grouped

set_option maxRecDepth 15000
set_option maxHeartbeats 0

def window072 : List ℕ := [0x31913, 0x31923, 0x31983, 0x31993, 0x319b3, 0x31a03, 0x31a83, 0x31b13, 0x31b83, 0x3200b, 0x3204b, 0x3220b]

private theorem checked072 : score 0x31913 < 0 := by
  decide +kernel

private theorem checked073 : score 0x31923 < 0 := by
  decide +kernel

private theorem checked074 : score 0x31983 < 0 := by
  decide +kernel

private theorem checked075 : score 0x31993 < 0 := by
  decide +kernel

private theorem checked076 : score 0x319b3 < 0 := by
  decide +kernel

private theorem checked077 : score 0x31a03 < 0 := by
  decide +kernel

private theorem checked078 : score 0x31a83 < 0 := by
  decide +kernel

private theorem checked079 : score 0x31b13 < 0 := by
  decide +kernel

private theorem checked080 : score 0x31b83 < 0 := by
  decide +kernel

private theorem checked081 : score 0x3200b < 0 := by
  decide +kernel

private theorem checked082 : score 0x3204b < 0 := by
  decide +kernel

private theorem checked083 : score 0x3220b < 0 := by
  decide +kernel

theorem checkedWindow072 (word : ℕ) (h : word ∈ window072) : score word < 0 := by
  simp only [window072, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked072
  · exact checked073
  · exact checked074
  · exact checked075
  · exact checked076
  · exact checked077
  · exact checked078
  · exact checked079
  · exact checked080
  · exact checked081
  · exact checked082
  · exact checked083

end Erdos23PinnedH7D10Grouped
