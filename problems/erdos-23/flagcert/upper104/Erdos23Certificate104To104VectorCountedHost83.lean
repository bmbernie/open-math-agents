import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK83 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x1001b3 0x820060c64c86 = true := by
  decide +kernel

theorem checked83_0 : scoreChunk 0x1001b3 0 = 215372909567781504000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x1001b3 0x820060c64c86 _ paddedOK83]
  decide +kernel

theorem checked83_1 : scoreChunk 0x1001b3 1 = -67334670721425661021546848000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x1001b3 0x820060c64c86 _ paddedOK83]
  decide +kernel

theorem checked83_2 : scoreChunk 0x1001b3 2 = 977479243887736283593047825600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x1001b3 0x820060c64c86 _ paddedOK83]
  decide +kernel

theorem checked83_3 : scoreChunk 0x1001b3 3 = 0 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x1001b3 0x820060c64c86 _ paddedOK83]
  decide +kernel

theorem checked83_4 : scoreChunk 0x1001b3 4 = -557234472807048960000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x1001b3 0x820060c64c86 _ paddedOK83]
  decide +kernel

theorem checked83_5 : scoreChunk 0x1001b3 5 = -458162178287857876004503161600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x1001b3 0x820060c64c86 _ paddedOK83]
  decide +kernel

theorem checked83_6 : scoreChunk 0x1001b3 6 = -110131582912238139788234160000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x1001b3 0x820060c64c86 _ paddedOK83]
  decide +kernel

theorem checked83 : computedScore 0x1001b3 < 0 := by
  rw [← sumChunks, checked83_0, checked83_1, checked83_2, checked83_3, checked83_4, checked83_5, checked83_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
