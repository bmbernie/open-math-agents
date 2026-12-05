import Erdos23PinnedH7D10Grouped

namespace Erdos23PinnedH7D10Grouped

set_option maxRecDepth 15000
set_option maxHeartbeats 0

def window096 : List ℕ := [0x34b03, 0x35083, 0x3508b, 0x3580b, 0x36003, 0x3600b, 0x36803, 0x3680b, 0x36923, 0x3708b, 0x40125, 0x4100b]

private theorem checked096 : score 0x34b03 < 0 := by
  decide +kernel

private theorem checked097 : score 0x35083 < 0 := by
  decide +kernel

private theorem checked098 : score 0x3508b < 0 := by
  decide +kernel

private theorem checked099 : score 0x3580b < 0 := by
  decide +kernel

private theorem checked100 : score 0x36003 < 0 := by
  decide +kernel

private theorem checked101 : score 0x3600b < 0 := by
  decide +kernel

private theorem checked102 : score 0x36803 < 0 := by
  decide +kernel

private theorem checked103 : score 0x3680b < 0 := by
  decide +kernel

private theorem checked104 : score 0x36923 < 0 := by
  decide +kernel

private theorem checked105 : score 0x3708b < 0 := by
  decide +kernel

private theorem checked106 : score 0x40125 < 0 := by
  decide +kernel

private theorem checked107 : score 0x4100b < 0 := by
  decide +kernel

theorem checkedWindow096 (word : ℕ) (h : word ∈ window096) : score word < 0 := by
  simp only [window096, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked096
  · exact checked097
  · exact checked098
  · exact checked099
  · exact checked100
  · exact checked101
  · exact checked102
  · exact checked103
  · exact checked104
  · exact checked105
  · exact checked106
  · exact checked107

end Erdos23PinnedH7D10Grouped
