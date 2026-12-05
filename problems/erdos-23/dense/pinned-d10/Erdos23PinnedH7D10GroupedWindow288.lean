import Erdos23PinnedH7D10Grouped

namespace Erdos23PinnedH7D10Grouped

set_option maxRecDepth 15000
set_option maxHeartbeats 0

def window288 : List ℕ := [0xe700b, 0xe7015, 0xe704b, 0xe7080, 0xe708b, 0xe7090, 0xe7093, 0xe7094, 0xe7095, 0xf0003, 0xf000b, 0xf004b]

private theorem checked288 : score 0xe700b < 0 := by
  decide +kernel

private theorem checked289 : score 0xe7015 < 0 := by
  decide +kernel

private theorem checked290 : score 0xe704b < 0 := by
  decide +kernel

private theorem checked291 : score 0xe7080 < 0 := by
  decide +kernel

private theorem checked292 : score 0xe708b < 0 := by
  decide +kernel

private theorem checked293 : score 0xe7090 < 0 := by
  decide +kernel

private theorem checked294 : score 0xe7093 < 0 := by
  decide +kernel

private theorem checked295 : score 0xe7094 < 0 := by
  decide +kernel

private theorem checked296 : score 0xe7095 < 0 := by
  decide +kernel

private theorem checked297 : score 0xf0003 < 0 := by
  decide +kernel

private theorem checked298 : score 0xf000b < 0 := by
  decide +kernel

private theorem checked299 : score 0xf004b < 0 := by
  decide +kernel

theorem checkedWindow288 (word : ℕ) (h : word ∈ window288) : score word < 0 := by
  simp only [window288, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked288
  · exact checked289
  · exact checked290
  · exact checked291
  · exact checked292
  · exact checked293
  · exact checked294
  · exact checked295
  · exact checked296
  · exact checked297
  · exact checked298
  · exact checked299

end Erdos23PinnedH7D10Grouped
