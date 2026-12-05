import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK23 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x10084b 0x82101020509e = true := by
  decide +kernel

theorem checked23_0 : scoreChunk 0x10084b 0 = 10293006294027072000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x10084b 0x82101020509e _ paddedOK23]
  decide +kernel

theorem checked23_1 : scoreChunk 0x10084b 1 = 464895205870784650113521476800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x10084b 0x82101020509e _ paddedOK23]
  decide +kernel

theorem checked23_2 : scoreChunk 0x10084b 2 = -374514238242139359651348045600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x10084b 0x82101020509e _ paddedOK23]
  decide +kernel

theorem checked23_3 : scoreChunk 0x10084b 3 = -137188379395161019547610912000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x10084b 0x82101020509e _ paddedOK23]
  decide +kernel

theorem checked23_4 : scoreChunk 0x10084b 4 = 0 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x10084b 0x82101020509e _ paddedOK23]
  decide +kernel

theorem checked23_5 : scoreChunk 0x10084b 5 = -61506160241508388223638128000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x10084b 0x82101020509e _ paddedOK23]
  decide +kernel

theorem checked23_6 : scoreChunk 0x10084b 6 = 98009812687048349432983545600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x10084b 0x82101020509e _ paddedOK23]
  decide +kernel

theorem checked23 : computedScore 0x10084b < 0 := by
  rw [← sumChunks, checked23_0, checked23_1, checked23_2, checked23_3, checked23_4, checked23_5, checked23_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
