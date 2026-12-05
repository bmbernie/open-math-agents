import Erdos23Certificate104To104Prepared17
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK105 : Erdos23Certificate104To104Prepared17.valid 0x365b3 0x18ca64d66ca6 = true := by
  decide +kernel

theorem checked105_0 : scoreChunk 0x365b3 0 = 134959524433671168000000000000 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x365b3 0x18ca64d66ca6 _ paddedOK105]
  decide +kernel

theorem checked105_1 : scoreChunk 0x365b3 1 = 0 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x365b3 0x18ca64d66ca6 _ paddedOK105]
  decide +kernel

theorem checked105_2 : scoreChunk 0x365b3 2 = 18617235257411448931250208000 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x365b3 0x18ca64d66ca6 _ paddedOK105]
  decide +kernel

theorem checked105_3 : scoreChunk 0x365b3 3 = -56530037560550400000000000000 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x365b3 0x18ca64d66ca6 _ paddedOK105]
  decide +kernel

theorem checked105_4 : scoreChunk 0x365b3 4 = -2834627535583683840000000000000 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x365b3 0x18ca64d66ca6 _ paddedOK105]
  decide +kernel

theorem checked105_5 : scoreChunk 0x365b3 5 = 1305769122388641842407234281600 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x365b3 0x18ca64d66ca6 _ paddedOK105]
  decide +kernel

theorem checked105_6 : scoreChunk 0x365b3 6 = 1431800930204993882203102540800 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x365b3 0x18ca64d66ca6 _ paddedOK105]
  decide +kernel

theorem checked105 : computedScore 0x365b3 < 0 := by
  rw [← sumChunks, checked105_0, checked105_1, checked105_2, checked105_3, checked105_4, checked105_5, checked105_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
