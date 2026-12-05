import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK31 : Erdos23Certificate85To86PaddedReplay.valid 0x8408b 0x40862020488e = true := by
  decide +kernel

theorem chunkValue31_0 : scoreChunk 0x8408b 0 = -12174480946637856000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x8408b 0x40862020488e _ paddedOK31]
  decide +kernel

theorem chunkValue31_1 : scoreChunk 0x8408b 1 = 213294340249163712000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x8408b 0x40862020488e _ paddedOK31]
  decide +kernel

theorem chunkValue31_2 : scoreChunk 0x8408b 2 = -6587882337628334485941327360000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x8408b 0x40862020488e _ paddedOK31]
  decide +kernel

theorem chunkValue31_3 : scoreChunk 0x8408b 3 = 4826356788051458928147116160000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x8408b 0x40862020488e _ paddedOK31]
  decide +kernel

theorem chunkValue31_4 : scoreChunk 0x8408b 4 = -352635705125411126650417882080000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x8408b 0x40862020488e _ paddedOK31]
  decide +kernel

theorem chunkValue31_5 : scoreChunk 0x8408b 5 = 109308245343602658703842492000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x8408b 0x40862020488e _ paddedOK31]
  decide +kernel

theorem chunkValue31_6 : scoreChunk 0x8408b 6 = -37304588684704512915597860160000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x8408b 0x40862020488e _ paddedOK31]
  decide +kernel

theorem chunkValue31_7 : scoreChunk 0x8408b 7 = 0 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x8408b 0x40862020488e _ paddedOK31]
  decide +kernel

theorem chunkValue31_8 : scoreChunk 0x8408b 8 = 81131761590564184600993200000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x8408b 0x40862020488e _ paddedOK31]
  decide +kernel

theorem checked31 : compactScore 0x8408b < 0 := by
  rw [← sumChunks, chunkValue31_0, chunkValue31_1, chunkValue31_2, chunkValue31_3, chunkValue31_4, chunkValue31_5, chunkValue31_6, chunkValue31_7, chunkValue31_8]
  decide +kernel

end Erdos23Certificate85To86Counted
