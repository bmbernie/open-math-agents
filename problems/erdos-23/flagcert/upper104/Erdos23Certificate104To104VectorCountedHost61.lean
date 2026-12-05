import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK61 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x84033 0x408600c24486 = true := by
  decide +kernel

theorem checked61_0 : scoreChunk 0x84033 0 = 34374406188519936000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x84033 0x408600c24486 _ paddedOK61]
  decide +kernel

theorem checked61_1 : scoreChunk 0x84033 1 = -1038141656033771520000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x84033 0x408600c24486 _ paddedOK61]
  decide +kernel

theorem checked61_2 : scoreChunk 0x84033 2 = 25775951369329282301988192000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x84033 0x408600c24486 _ paddedOK61]
  decide +kernel

theorem checked61_3 : scoreChunk 0x84033 3 = 0 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x84033 0x408600c24486 _ paddedOK61]
  decide +kernel

theorem checked61_4 : scoreChunk 0x84033 4 = 0 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x84033 0x408600c24486 _ paddedOK61]
  decide +kernel

theorem checked61_5 : scoreChunk 0x84033 5 = 1148580708589060577752616217600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x84033 0x408600c24486 _ paddedOK61]
  decide +kernel

theorem checked61_6 : scoreChunk 0x84033 6 = -170600166446394149592591340800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x84033 0x408600c24486 _ paddedOK61]
  decide +kernel

theorem checked61 : computedScore 0x84033 < 0 := by
  rw [← sumChunks, checked61_0, checked61_1, checked61_2, checked61_3, checked61_4, checked61_5, checked61_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
