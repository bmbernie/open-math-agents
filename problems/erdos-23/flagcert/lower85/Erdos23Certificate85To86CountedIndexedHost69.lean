import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK69 : Erdos23Certificate85To86PaddedReplay.valid 0x873 0x1010c25496 = true := by
  decide +kernel

theorem chunkValue69_0 : scoreChunk 0x873 0 = -43057046089788192000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x873 0x1010c25496 _ paddedOK69]
  decide +kernel

theorem chunkValue69_1 : scoreChunk 0x873 1 = -269168981941784232000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x873 0x1010c25496 _ paddedOK69]
  decide +kernel

theorem chunkValue69_2 : scoreChunk 0x873 2 = 196858437005591651850247416960000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x873 0x1010c25496 _ paddedOK69]
  decide +kernel

theorem chunkValue69_3 : scoreChunk 0x873 3 = -260259377367800975630245496640000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x873 0x1010c25496 _ paddedOK69]
  decide +kernel

theorem chunkValue69_4 : scoreChunk 0x873 4 = 331902818641044307470085272000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x873 0x1010c25496 _ paddedOK69]
  decide +kernel

theorem chunkValue69_5 : scoreChunk 0x873 5 = 22025513509504634734623849600000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x873 0x1010c25496 _ paddedOK69]
  decide +kernel

theorem chunkValue69_6 : scoreChunk 0x873 6 = 26292886045698968141350193520000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x873 0x1010c25496 _ paddedOK69]
  decide +kernel

theorem chunkValue69_7 : scoreChunk 0x873 7 = -4736544852296103415194225600000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x873 0x1010c25496 _ paddedOK69]
  decide +kernel

theorem chunkValue69_8 : scoreChunk 0x873 8 = 0 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x873 0x1010c25496 _ paddedOK69]
  decide +kernel

theorem checked69 : compactScore 0x873 < 0 := by
  rw [← sumChunks, chunkValue69_0, chunkValue69_1, chunkValue69_2, chunkValue69_3, chunkValue69_4, chunkValue69_5, chunkValue69_6, chunkValue69_7, chunkValue69_8]
  decide +kernel

end Erdos23Certificate85To86Counted
