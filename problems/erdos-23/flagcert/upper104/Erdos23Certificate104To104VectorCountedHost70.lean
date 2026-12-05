import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK70 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x20873 0x101010d25496 = true := by
  decide +kernel

theorem checked70_0 : scoreChunk 0x20873 0 = -34678027905022656000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x20873 0x101010d25496 _ paddedOK70]
  decide +kernel

theorem checked70_1 : scoreChunk 0x20873 1 = 369315669228357013903092844800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x20873 0x101010d25496 _ paddedOK70]
  decide +kernel

theorem checked70_2 : scoreChunk 0x20873 2 = 21594834630092672428203662400 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x20873 0x101010d25496 _ paddedOK70]
  decide +kernel

theorem checked70_3 : scoreChunk 0x20873 3 = -373373667912235225722228957600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x20873 0x101010d25496 _ paddedOK70]
  decide +kernel

theorem checked70_4 : scoreChunk 0x20873 4 = -28701124410971212989549314400 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x20873 0x101010d25496 _ paddedOK70]
  decide +kernel

theorem checked70_5 : scoreChunk 0x20873 5 = 167515368626084588991088099200 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x20873 0x101010d25496 _ paddedOK70]
  decide +kernel

theorem checked70_6 : scoreChunk 0x20873 6 = -121683826984351063496534870400 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x20873 0x101010d25496 _ paddedOK70]
  decide +kernel

theorem checked70 : computedScore 0x20873 < 0 := by
  rw [← sumChunks, checked70_0, checked70_1, checked70_2, checked70_3, checked70_4, checked70_5, checked70_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
