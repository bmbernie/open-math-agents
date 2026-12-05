import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK36 : Erdos23Certificate85To86PaddedReplay.valid 0x82113 0x404444444486 = true := by
  decide +kernel

theorem chunkValue36_0 : scoreChunk 0x82113 0 = -107498000177750952000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x82113 0x404444444486 _ paddedOK36]
  decide +kernel

theorem chunkValue36_1 : scoreChunk 0x82113 1 = 333845700091662528000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x82113 0x404444444486 _ paddedOK36]
  decide +kernel

theorem chunkValue36_2 : scoreChunk 0x82113 2 = 7368165022858060841681184000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x82113 0x404444444486 _ paddedOK36]
  decide +kernel

theorem chunkValue36_3 : scoreChunk 0x82113 3 = -137631545934830820608148262080000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x82113 0x404444444486 _ paddedOK36]
  decide +kernel

theorem chunkValue36_4 : scoreChunk 0x82113 4 = -87947253011678488594470279360000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x82113 0x404444444486 _ paddedOK36]
  decide +kernel

theorem chunkValue36_5 : scoreChunk 0x82113 5 = -76538078510826100869666282240000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x82113 0x404444444486 _ paddedOK36]
  decide +kernel

theorem chunkValue36_6 : scoreChunk 0x82113 6 = 46484652751332491230449776400000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x82113 0x404444444486 _ paddedOK36]
  decide +kernel

theorem chunkValue36_7 : scoreChunk 0x82113 7 = 0 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x82113 0x404444444486 _ paddedOK36]
  decide +kernel

theorem chunkValue36_8 : scoreChunk 0x82113 8 = 21774047600497169671037799840000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x82113 0x404444444486 _ paddedOK36]
  decide +kernel

theorem checked36 : compactScore 0x82113 < 0 := by
  rw [← sumChunks, chunkValue36_0, chunkValue36_1, chunkValue36_2, chunkValue36_3, chunkValue36_4, chunkValue36_5, chunkValue36_6, chunkValue36_7, chunkValue36_8]
  decide +kernel

end Erdos23Certificate85To86Counted
