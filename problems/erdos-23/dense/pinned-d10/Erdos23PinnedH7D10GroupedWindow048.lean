import Erdos23PinnedH7D10Grouped

namespace Erdos23PinnedH7D10Grouped

set_option maxRecDepth 15000
set_option maxHeartbeats 0

def window048 : List ℕ := [0x22215, 0x24015, 0x25015, 0x25283, 0x26015, 0x30003, 0x3000b, 0x3004b, 0x3044b, 0x30803, 0x3080b, 0x3084b]

private theorem checked048 : score 0x22215 < 0 := by
  decide +kernel

private theorem checked049 : score 0x24015 < 0 := by
  decide +kernel

private theorem checked050 : score 0x25015 < 0 := by
  decide +kernel

private theorem checked051 : score 0x25283 < 0 := by
  decide +kernel

private theorem checked052 : score 0x26015 < 0 := by
  decide +kernel

private theorem checked053 : score 0x30003 < 0 := by
  decide +kernel

private theorem checked054 : score 0x3000b < 0 := by
  decide +kernel

private theorem checked055 : score 0x3004b < 0 := by
  decide +kernel

private theorem checked056 : score 0x3044b < 0 := by
  decide +kernel

private theorem checked057 : score 0x30803 < 0 := by
  decide +kernel

private theorem checked058 : score 0x3080b < 0 := by
  decide +kernel

private theorem checked059 : score 0x3084b < 0 := by
  decide +kernel

theorem checkedWindow048 (word : ℕ) (h : word ∈ window048) : score word < 0 := by
  simp only [window048, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked048
  · exact checked049
  · exact checked050
  · exact checked051
  · exact checked052
  · exact checked053
  · exact checked054
  · exact checked055
  · exact checked056
  · exact checked057
  · exact checked058
  · exact checked059

end Erdos23PinnedH7D10Grouped
