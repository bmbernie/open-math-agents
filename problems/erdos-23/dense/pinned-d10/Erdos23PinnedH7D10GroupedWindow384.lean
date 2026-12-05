import Erdos23PinnedH7D10Grouped

namespace Erdos23PinnedH7D10Grouped

set_option maxRecDepth 15000
set_option maxHeartbeats 0

def window384 : List ℕ := [0x182005, 0x18204b, 0x182095, 0x182120, 0x182121, 0x182125, 0x182200, 0x182201, 0x182203, 0x182204, 0x182205, 0x182225]

private theorem checked384 : score 0x182005 < 0 := by
  decide +kernel

private theorem checked385 : score 0x18204b < 0 := by
  decide +kernel

private theorem checked386 : score 0x182095 < 0 := by
  decide +kernel

private theorem checked387 : score 0x182120 < 0 := by
  decide +kernel

private theorem checked388 : score 0x182121 < 0 := by
  decide +kernel

private theorem checked389 : score 0x182125 < 0 := by
  decide +kernel

private theorem checked390 : score 0x182200 < 0 := by
  decide +kernel

private theorem checked391 : score 0x182201 < 0 := by
  decide +kernel

private theorem checked392 : score 0x182203 < 0 := by
  decide +kernel

private theorem checked393 : score 0x182204 < 0 := by
  decide +kernel

private theorem checked394 : score 0x182205 < 0 := by
  decide +kernel

private theorem checked395 : score 0x182225 < 0 := by
  decide +kernel

theorem checkedWindow384 (word : ℕ) (h : word ∈ window384) : score word < 0 := by
  simp only [window384, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked384
  · exact checked385
  · exact checked386
  · exact checked387
  · exact checked388
  · exact checked389
  · exact checked390
  · exact checked391
  · exact checked392
  · exact checked393
  · exact checked394
  · exact checked395

end Erdos23PinnedH7D10Grouped
