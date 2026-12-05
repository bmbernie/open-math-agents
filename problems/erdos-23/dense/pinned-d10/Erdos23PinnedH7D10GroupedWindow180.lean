import Erdos23PinnedH7D10Grouped

namespace Erdos23PinnedH7D10Grouped

set_option maxRecDepth 15000
set_option maxHeartbeats 0

def window180 : List ℕ := [0x73283, 0x7328b, 0x73303, 0x7330b, 0x7380b, 0x73883, 0x7388b, 0x7398b, 0x73a83, 0x73b83, 0x73b8b, 0x74000]

private theorem checked180 : score 0x73283 < 0 := by
  decide +kernel

private theorem checked181 : score 0x7328b < 0 := by
  decide +kernel

private theorem checked182 : score 0x73303 < 0 := by
  decide +kernel

private theorem checked183 : score 0x7330b < 0 := by
  decide +kernel

private theorem checked184 : score 0x7380b < 0 := by
  decide +kernel

private theorem checked185 : score 0x73883 < 0 := by
  decide +kernel

private theorem checked186 : score 0x7388b < 0 := by
  decide +kernel

private theorem checked187 : score 0x7398b < 0 := by
  decide +kernel

private theorem checked188 : score 0x73a83 < 0 := by
  decide +kernel

private theorem checked189 : score 0x73b83 < 0 := by
  decide +kernel

private theorem checked190 : score 0x73b8b < 0 := by
  decide +kernel

private theorem checked191 : score 0x74000 < 0 := by
  decide +kernel

theorem checkedWindow180 (word : ℕ) (h : word ∈ window180) : score word < 0 := by
  simp only [window180, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked180
  · exact checked181
  · exact checked182
  · exact checked183
  · exact checked184
  · exact checked185
  · exact checked186
  · exact checked187
  · exact checked188
  · exact checked189
  · exact checked190
  · exact checked191

end Erdos23PinnedH7D10Grouped
