import Erdos23Certificate104To104Indexed
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem host8group17 : scoreOne 0x10461 17 = -483182750521817127760465132800 := by
  rw [← Erdos23Certificate104To104Indexed.scoreIndexedOne_eq]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
