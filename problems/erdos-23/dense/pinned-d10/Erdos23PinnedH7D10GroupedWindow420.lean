import Erdos23PinnedH7D10Grouped

namespace Erdos23PinnedH7D10Grouped

set_option maxRecDepth 15000
set_option maxHeartbeats 0

def window420 : List ℕ := [0x1d1123, 0x1e0000, 0x1e0001, 0x1e0015, 0x1e0095, 0x1e0895, 0x1f0000, 0x1f0003, 0x1f000b, 0x1f004b, 0x1f044b]

private theorem checked420 : score 0x1d1123 < 0 := by
  decide +kernel

private theorem checked421 : score 0x1e0000 < 0 := by
  decide +kernel

private theorem checked422 : score 0x1e0001 < 0 := by
  decide +kernel

private theorem checked423 : score 0x1e0015 < 0 := by
  decide +kernel

private theorem checked424 : score 0x1e0095 < 0 := by
  decide +kernel

private theorem checked425 : score 0x1e0895 < 0 := by
  decide +kernel

private theorem checked426 : score 0x1f0000 < 0 := by
  decide +kernel

private theorem checked427 : score 0x1f0003 < 0 := by
  decide +kernel

private theorem checked428 : score 0x1f000b < 0 := by
  decide +kernel

private theorem checked429 : score 0x1f004b < 0 := by
  decide +kernel

private theorem checked430 : score 0x1f044b < 0 := by
  decide +kernel

theorem checkedWindow420 (word : ℕ) (h : word ∈ window420) : score word < 0 := by
  simp only [window420, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked420
  · exact checked421
  · exact checked422
  · exact checked423
  · exact checked424
  · exact checked425
  · exact checked426
  · exact checked427
  · exact checked428
  · exact checked429
  · exact checked430

end Erdos23PinnedH7D10Grouped
