import Erdos23PinnedH7D10Grouped

namespace Erdos23PinnedH7D10Grouped

set_option maxRecDepth 15000
set_option maxHeartbeats 0

def window156 : List ℕ := [0x70003, 0x7000b, 0x7004b, 0x70203, 0x7044b, 0x70803, 0x7080b, 0x7084b, 0x70a03, 0x70a83, 0x70b03, 0x71083]

private theorem checked156 : score 0x70003 < 0 := by
  decide +kernel

private theorem checked157 : score 0x7000b < 0 := by
  decide +kernel

private theorem checked158 : score 0x7004b < 0 := by
  decide +kernel

private theorem checked159 : score 0x70203 < 0 := by
  decide +kernel

private theorem checked160 : score 0x7044b < 0 := by
  decide +kernel

private theorem checked161 : score 0x70803 < 0 := by
  decide +kernel

private theorem checked162 : score 0x7080b < 0 := by
  decide +kernel

private theorem checked163 : score 0x7084b < 0 := by
  decide +kernel

private theorem checked164 : score 0x70a03 < 0 := by
  decide +kernel

private theorem checked165 : score 0x70a83 < 0 := by
  decide +kernel

private theorem checked166 : score 0x70b03 < 0 := by
  decide +kernel

private theorem checked167 : score 0x71083 < 0 := by
  decide +kernel

theorem checkedWindow156 (word : ℕ) (h : word ∈ window156) : score word < 0 := by
  simp only [window156, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked156
  · exact checked157
  · exact checked158
  · exact checked159
  · exact checked160
  · exact checked161
  · exact checked162
  · exact checked163
  · exact checked164
  · exact checked165
  · exact checked166
  · exact checked167

end Erdos23PinnedH7D10Grouped
