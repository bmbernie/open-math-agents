import Erdos23PinnedH7D10Grouped

namespace Erdos23PinnedH7D10Grouped

set_option maxRecDepth 15000
set_option maxHeartbeats 0

def window204 : List ℕ := [0x7610b, 0x76803, 0x7708b, 0x7780b, 0x8204b, 0x82095, 0x82125, 0x82225, 0x8404b, 0x84095, 0x84125, 0x84225]

private theorem checked204 : score 0x7610b < 0 := by
  decide +kernel

private theorem checked205 : score 0x76803 < 0 := by
  decide +kernel

private theorem checked206 : score 0x7708b < 0 := by
  decide +kernel

private theorem checked207 : score 0x7780b < 0 := by
  decide +kernel

private theorem checked208 : score 0x8204b < 0 := by
  decide +kernel

private theorem checked209 : score 0x82095 < 0 := by
  decide +kernel

private theorem checked210 : score 0x82125 < 0 := by
  decide +kernel

private theorem checked211 : score 0x82225 < 0 := by
  decide +kernel

private theorem checked212 : score 0x8404b < 0 := by
  decide +kernel

private theorem checked213 : score 0x84095 < 0 := by
  decide +kernel

private theorem checked214 : score 0x84125 < 0 := by
  decide +kernel

private theorem checked215 : score 0x84225 < 0 := by
  decide +kernel

theorem checkedWindow204 (word : ℕ) (h : word ∈ window204) : score word < 0 := by
  simp only [window204, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked204
  · exact checked205
  · exact checked206
  · exact checked207
  · exact checked208
  · exact checked209
  · exact checked210
  · exact checked211
  · exact checked212
  · exact checked213
  · exact checked214
  · exact checked215

end Erdos23PinnedH7D10Grouped
