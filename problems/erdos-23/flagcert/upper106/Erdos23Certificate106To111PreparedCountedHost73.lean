import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked73_0 : scoreChunk 0x82073 0 = 28081396143520000120802400 := by
  decide +kernel

theorem checked73_1 : scoreChunk 0x82073 1 = -16144588511689529355350400 := by
  decide +kernel

theorem checked73_2 : scoreChunk 0x82073 2 = -5720820083730105804336000 := by
  decide +kernel

theorem checked73_3 : scoreChunk 0x82073 3 = -6216189015733194762408000 := by
  decide +kernel

theorem checked73_4 : scoreChunk 0x82073 4 = 0 := by
  decide +kernel
theorem checked73 : computedScore 0x82073 < 0 := by
  rw [← sumChunks, checked73_0, checked73_1, checked73_2, checked73_3, checked73_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
