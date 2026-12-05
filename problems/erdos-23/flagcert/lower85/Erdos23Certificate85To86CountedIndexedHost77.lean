import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK77 : Erdos23Certificate85To86PaddedReplay.valid 0x4873 0x9210c25496 = true := by
  decide +kernel

theorem chunkValue77_0 : scoreChunk 0x4873 0 = 138515331967972344000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x4873 0x9210c25496 _ paddedOK77]
  decide +kernel

theorem chunkValue77_1 : scoreChunk 0x4873 1 = 304671648354076080000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x4873 0x9210c25496 _ paddedOK77]
  decide +kernel

theorem chunkValue77_2 : scoreChunk 0x4873 2 = 402867887539205180619796389120000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x4873 0x9210c25496 _ paddedOK77]
  decide +kernel

theorem chunkValue77_3 : scoreChunk 0x4873 3 = -90529130747011175157195180000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x4873 0x9210c25496 _ paddedOK77]
  decide +kernel

theorem chunkValue77_4 : scoreChunk 0x4873 4 = -471539656950191984947614766560000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x4873 0x9210c25496 _ paddedOK77]
  decide +kernel

theorem chunkValue77_5 : scoreChunk 0x4873 5 = -279916912997175925201930879680000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x4873 0x9210c25496 _ paddedOK77]
  decide +kernel

theorem chunkValue77_6 : scoreChunk 0x4873 6 = 58139013093632009366421390720000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x4873 0x9210c25496 _ paddedOK77]
  decide +kernel

theorem chunkValue77_7 : scoreChunk 0x4873 7 = -8859190971340824547471481520000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x4873 0x9210c25496 _ paddedOK77]
  decide +kernel

theorem chunkValue77_8 : scoreChunk 0x4873 8 = -53491043574674368273598304240000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x4873 0x9210c25496 _ paddedOK77]
  decide +kernel

theorem checked77 : compactScore 0x4873 < 0 := by
  rw [← sumChunks, chunkValue77_0, chunkValue77_1, chunkValue77_2, chunkValue77_3, chunkValue77_4, chunkValue77_5, chunkValue77_6, chunkValue77_7, chunkValue77_8]
  decide +kernel

end Erdos23Certificate85To86Counted
