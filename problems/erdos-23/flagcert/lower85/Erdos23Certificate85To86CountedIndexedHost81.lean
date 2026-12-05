import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK81 : Erdos23Certificate85To86PaddedReplay.valid 0xa4873 0x509610d25496 = true := by
  decide +kernel

theorem chunkValue81_0 : scoreChunk 0xa4873 0 = 43076387894146992000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0xa4873 0x509610d25496 _ paddedOK81]
  decide +kernel

theorem chunkValue81_1 : scoreChunk 0xa4873 1 = 250528926021442992000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0xa4873 0x509610d25496 _ paddedOK81]
  decide +kernel

theorem chunkValue81_2 : scoreChunk 0xa4873 2 = -33386787355247616070942318080000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0xa4873 0x509610d25496 _ paddedOK81]
  decide +kernel

theorem chunkValue81_3 : scoreChunk 0xa4873 3 = 168186067137695392187831241120000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0xa4873 0x509610d25496 _ paddedOK81]
  decide +kernel

theorem chunkValue81_4 : scoreChunk 0xa4873 4 = -445901459260317807117547249920000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0xa4873 0x509610d25496 _ paddedOK81]
  decide +kernel

theorem chunkValue81_5 : scoreChunk 0xa4873 5 = 72370760118019258114712077200000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0xa4873 0x509610d25496 _ paddedOK81]
  decide +kernel

theorem chunkValue81_6 : scoreChunk 0xa4873 6 = -36887848314735700807796612880000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0xa4873 0x509610d25496 _ paddedOK81]
  decide +kernel

theorem chunkValue81_7 : scoreChunk 0xa4873 7 = 30701205950724924228540816120000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0xa4873 0x509610d25496 _ paddedOK81]
  decide +kernel

theorem chunkValue81_8 : scoreChunk 0xa4873 8 = -48829827438156875336564073120000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0xa4873 0x509610d25496 _ paddedOK81]
  decide +kernel

theorem checked81 : compactScore 0xa4873 < 0 := by
  rw [← sumChunks, chunkValue81_0, chunkValue81_1, chunkValue81_2, chunkValue81_3, chunkValue81_4, chunkValue81_5, chunkValue81_6, chunkValue81_7, chunkValue81_8]
  decide +kernel

end Erdos23Certificate85To86Counted
