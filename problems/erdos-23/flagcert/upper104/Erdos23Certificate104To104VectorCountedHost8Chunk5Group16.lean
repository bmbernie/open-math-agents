import Erdos23Certificate104To104Indexed
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem host8group16 : scoreOne 0x10461 16 = 530179212805061297401628812800 := by
  rw [← Erdos23Certificate104To104Indexed.scoreIndexedOne_eq]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
