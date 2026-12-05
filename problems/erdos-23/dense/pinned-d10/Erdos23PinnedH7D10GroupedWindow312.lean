import Erdos23PinnedH7D10Grouped

namespace Erdos23PinnedH7D10Grouped

set_option maxRecDepth 15000
set_option maxHeartbeats 0

def window312 : List ℕ := [0xf480b, 0xf580b, 0xf6000, 0xf6003, 0xf6803, 0xf7000, 0xf7800, 0xf7803, 0xf780b, 0xf784b, 0x100000, 0x100001]

private theorem checked312 : score 0xf480b < 0 := by
  decide +kernel

private theorem checked313 : score 0xf580b < 0 := by
  decide +kernel

private theorem checked314 : score 0xf6000 < 0 := by
  decide +kernel

private theorem checked315 : score 0xf6003 < 0 := by
  decide +kernel

private theorem checked316 : score 0xf6803 < 0 := by
  decide +kernel

private theorem checked317 : score 0xf7000 < 0 := by
  decide +kernel

private theorem checked318 : score 0xf7800 < 0 := by
  decide +kernel

private theorem checked319 : score 0xf7803 < 0 := by
  decide +kernel

private theorem checked320 : score 0xf780b < 0 := by
  decide +kernel

private theorem checked321 : score 0xf784b < 0 := by
  decide +kernel

private theorem checked322 : score 0x100000 < 0 := by
  decide +kernel

private theorem checked323 : score 0x100001 < 0 := by
  decide +kernel

theorem checkedWindow312 (word : ℕ) (h : word ∈ window312) : score word < 0 := by
  simp only [window312, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked312
  · exact checked313
  · exact checked314
  · exact checked315
  · exact checked316
  · exact checked317
  · exact checked318
  · exact checked319
  · exact checked320
  · exact checked321
  · exact checked322
  · exact checked323

end Erdos23PinnedH7D10Grouped
