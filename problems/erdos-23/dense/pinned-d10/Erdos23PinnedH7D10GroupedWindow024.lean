import Erdos23PinnedH7D10Grouped

namespace Erdos23PinnedH7D10Grouped

set_option maxRecDepth 15000
set_option maxHeartbeats 0

def window024 : List ℕ := [0x11123, 0x11283, 0x12a83, 0x12b03, 0x13303, 0x14003, 0x1400b, 0x1480b, 0x1500b, 0x15283, 0x16003, 0x20015]

private theorem checked024 : score 0x11123 < 0 := by
  decide +kernel

private theorem checked025 : score 0x11283 < 0 := by
  decide +kernel

private theorem checked026 : score 0x12a83 < 0 := by
  decide +kernel

private theorem checked027 : score 0x12b03 < 0 := by
  decide +kernel

private theorem checked028 : score 0x13303 < 0 := by
  decide +kernel

private theorem checked029 : score 0x14003 < 0 := by
  decide +kernel

private theorem checked030 : score 0x1400b < 0 := by
  decide +kernel

private theorem checked031 : score 0x1480b < 0 := by
  decide +kernel

private theorem checked032 : score 0x1500b < 0 := by
  decide +kernel

private theorem checked033 : score 0x15283 < 0 := by
  decide +kernel

private theorem checked034 : score 0x16003 < 0 := by
  decide +kernel

private theorem checked035 : score 0x20015 < 0 := by
  decide +kernel

theorem checkedWindow024 (word : ℕ) (h : word ∈ window024) : score word < 0 := by
  simp only [window024, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked024
  · exact checked025
  · exact checked026
  · exact checked027
  · exact checked028
  · exact checked029
  · exact checked030
  · exact checked031
  · exact checked032
  · exact checked033
  · exact checked034
  · exact checked035

end Erdos23PinnedH7D10Grouped
