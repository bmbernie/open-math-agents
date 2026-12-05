import Erdos23PinnedH7D10Grouped

namespace Erdos23PinnedH7D10Grouped

set_option maxRecDepth 15000
set_option maxHeartbeats 0

def window276 : List ℕ := [0xe4015, 0xe5015, 0xe6000, 0xe6001, 0xe6800, 0xe6803, 0xe6804, 0xe680b, 0xe684b, 0xe7000, 0xe7001, 0xe7003]

private theorem checked276 : score 0xe4015 < 0 := by
  decide +kernel

private theorem checked277 : score 0xe5015 < 0 := by
  decide +kernel

private theorem checked278 : score 0xe6000 < 0 := by
  decide +kernel

private theorem checked279 : score 0xe6001 < 0 := by
  decide +kernel

private theorem checked280 : score 0xe6800 < 0 := by
  decide +kernel

private theorem checked281 : score 0xe6803 < 0 := by
  decide +kernel

private theorem checked282 : score 0xe6804 < 0 := by
  decide +kernel

private theorem checked283 : score 0xe680b < 0 := by
  decide +kernel

private theorem checked284 : score 0xe684b < 0 := by
  decide +kernel

private theorem checked285 : score 0xe7000 < 0 := by
  decide +kernel

private theorem checked286 : score 0xe7001 < 0 := by
  decide +kernel

private theorem checked287 : score 0xe7003 < 0 := by
  decide +kernel

theorem checkedWindow276 (word : ℕ) (h : word ∈ window276) : score word < 0 := by
  simp only [window276, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked276
  · exact checked277
  · exact checked278
  · exact checked279
  · exact checked280
  · exact checked281
  · exact checked282
  · exact checked283
  · exact checked284
  · exact checked285
  · exact checked286
  · exact checked287

end Erdos23PinnedH7D10Grouped
