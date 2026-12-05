import Erdos23PinnedH7D10Grouped

namespace Erdos23PinnedH7D10Grouped

set_option maxRecDepth 15000
set_option maxHeartbeats 0

def window084 : List ℕ := [0x32803, 0x32a03, 0x33283, 0x33303, 0x33883, 0x33a83, 0x33b83, 0x34003, 0x3400b, 0x3480b, 0x34923, 0x34a0b]

private theorem checked084 : score 0x32803 < 0 := by
  decide +kernel

private theorem checked085 : score 0x32a03 < 0 := by
  decide +kernel

private theorem checked086 : score 0x33283 < 0 := by
  decide +kernel

private theorem checked087 : score 0x33303 < 0 := by
  decide +kernel

private theorem checked088 : score 0x33883 < 0 := by
  decide +kernel

private theorem checked089 : score 0x33a83 < 0 := by
  decide +kernel

private theorem checked090 : score 0x33b83 < 0 := by
  decide +kernel

private theorem checked091 : score 0x34003 < 0 := by
  decide +kernel

private theorem checked092 : score 0x3400b < 0 := by
  decide +kernel

private theorem checked093 : score 0x3480b < 0 := by
  decide +kernel

private theorem checked094 : score 0x34923 < 0 := by
  decide +kernel

private theorem checked095 : score 0x34a0b < 0 := by
  decide +kernel

theorem checkedWindow084 (word : ℕ) (h : word ∈ window084) : score word < 0 := by
  simp only [window084, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked084
  · exact checked085
  · exact checked086
  · exact checked087
  · exact checked088
  · exact checked089
  · exact checked090
  · exact checked091
  · exact checked092
  · exact checked093
  · exact checked094
  · exact checked095

end Erdos23PinnedH7D10Grouped
