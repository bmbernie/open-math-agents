import Erdos23PinnedH7D10Grouped

namespace Erdos23PinnedH7D10Grouped

set_option maxRecDepth 15000
set_option maxHeartbeats 0

def window036 : List ℕ := [0x20095, 0x20803, 0x20895, 0x20a03, 0x21003, 0x21093, 0x21103, 0x21123, 0x21125, 0x21203, 0x21283, 0x2220b]

private theorem checked036 : score 0x20095 < 0 := by
  decide +kernel

private theorem checked037 : score 0x20803 < 0 := by
  decide +kernel

private theorem checked038 : score 0x20895 < 0 := by
  decide +kernel

private theorem checked039 : score 0x20a03 < 0 := by
  decide +kernel

private theorem checked040 : score 0x21003 < 0 := by
  decide +kernel

private theorem checked041 : score 0x21093 < 0 := by
  decide +kernel

private theorem checked042 : score 0x21103 < 0 := by
  decide +kernel

private theorem checked043 : score 0x21123 < 0 := by
  decide +kernel

private theorem checked044 : score 0x21125 < 0 := by
  decide +kernel

private theorem checked045 : score 0x21203 < 0 := by
  decide +kernel

private theorem checked046 : score 0x21283 < 0 := by
  decide +kernel

private theorem checked047 : score 0x2220b < 0 := by
  decide +kernel

theorem checkedWindow036 (word : ℕ) (h : word ∈ window036) : score word < 0 := by
  simp only [window036, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked036
  · exact checked037
  · exact checked038
  · exact checked039
  · exact checked040
  · exact checked041
  · exact checked042
  · exact checked043
  · exact checked044
  · exact checked045
  · exact checked046
  · exact checked047

end Erdos23PinnedH7D10Grouped
