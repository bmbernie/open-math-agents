import Erdos23PinnedH7D10Grouped

namespace Erdos23PinnedH7D10Grouped

set_option maxRecDepth 15000
set_option maxHeartbeats 0

def window000 : List ℕ := [0x0, 0x1, 0x3, 0x5, 0xb, 0x15, 0x25, 0x4b, 0x95, 0x125, 0x225, 0x44b]

private theorem checked000 : score 0x0 < 0 := by
  decide +kernel

private theorem checked001 : score 0x1 < 0 := by
  decide +kernel

private theorem checked002 : score 0x3 < 0 := by
  decide +kernel

private theorem checked003 : score 0x5 < 0 := by
  decide +kernel

private theorem checked004 : score 0xb < 0 := by
  decide +kernel

private theorem checked005 : score 0x15 < 0 := by
  decide +kernel

private theorem checked006 : score 0x25 < 0 := by
  decide +kernel

private theorem checked007 : score 0x4b < 0 := by
  decide +kernel

private theorem checked008 : score 0x95 < 0 := by
  decide +kernel

private theorem checked009 : score 0x125 < 0 := by
  decide +kernel

private theorem checked010 : score 0x225 < 0 := by
  decide +kernel

private theorem checked011 : score 0x44b < 0 := by
  decide +kernel

theorem checkedWindow000 (word : ℕ) (h : word ∈ window000) : score word < 0 := by
  simp only [window000, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked000
  · exact checked001
  · exact checked002
  · exact checked003
  · exact checked004
  · exact checked005
  · exact checked006
  · exact checked007
  · exact checked008
  · exact checked009
  · exact checked010
  · exact checked011

end Erdos23PinnedH7D10Grouped
