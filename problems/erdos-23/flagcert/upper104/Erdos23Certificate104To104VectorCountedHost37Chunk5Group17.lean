import Erdos23Certificate104To104Indexed
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem host37group17 : scoreOne 0x182113 17 = 729642231637920186576462595200 := by
  rw [← Erdos23Certificate104To104Indexed.scoreIndexedOne_eq]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
