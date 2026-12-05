import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK44 : Erdos23Certificate85To86PaddedReplay.valid 0x713 0x8c24444a6 = true := by
  decide +kernel

theorem chunkValue44_0 : scoreChunk 0x713 0 = 99071963625733560000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x713 0x8c24444a6 _ paddedOK44]
  decide +kernel

theorem chunkValue44_1 : scoreChunk 0x713 1 = 605369899337919408000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x713 0x8c24444a6 _ paddedOK44]
  decide +kernel

theorem chunkValue44_2 : scoreChunk 0x713 2 = -6587882337628334485941327360000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x713 0x8c24444a6 _ paddedOK44]
  decide +kernel

theorem chunkValue44_3 : scoreChunk 0x713 3 = -293109592084574770132049046240000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x713 0x8c24444a6 _ paddedOK44]
  decide +kernel

theorem chunkValue44_4 : scoreChunk 0x713 4 = -203722558167786618141583229520000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x713 0x8c24444a6 _ paddedOK44]
  decide +kernel

theorem chunkValue44_5 : scoreChunk 0x713 5 = 23794758511967858005725472800000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x713 0x8c24444a6 _ paddedOK44]
  decide +kernel

theorem chunkValue44_6 : scoreChunk 0x713 6 = -196280555837677539220568877840000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x713 0x8c24444a6 _ paddedOK44]
  decide +kernel

theorem chunkValue44_7 : scoreChunk 0x713 7 = 395276314817033781670893816000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x713 0x8c24444a6 _ paddedOK44]
  decide +kernel

theorem chunkValue44_8 : scoreChunk 0x713 8 = -29073543145633352720506743360000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x713 0x8c24444a6 _ paddedOK44]
  decide +kernel

theorem checked44 : compactScore 0x713 < 0 := by
  rw [← sumChunks, chunkValue44_0, chunkValue44_1, chunkValue44_2, chunkValue44_3, chunkValue44_4, chunkValue44_5, chunkValue44_6, chunkValue44_7, chunkValue44_8]
  decide +kernel

end Erdos23Certificate85To86Counted
