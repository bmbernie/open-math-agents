import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK94 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x99b3 0x43060ce5cc6 = true := by
  decide +kernel

theorem checked94_0 : scoreChunk 0x99b3 0 = 104410347818470848000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x99b3 0x43060ce5cc6 _ paddedOK94]
  decide +kernel

theorem checked94_1 : scoreChunk 0x99b3 1 = -3418501581064552946771808000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x99b3 0x43060ce5cc6 _ paddedOK94]
  decide +kernel

theorem checked94_2 : scoreChunk 0x99b3 2 = -551888583375910402079159486400 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x99b3 0x43060ce5cc6 _ paddedOK94]
  decide +kernel

theorem checked94_3 : scoreChunk 0x99b3 3 = -460912577196234240000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x99b3 0x43060ce5cc6 _ paddedOK94]
  decide +kernel

theorem checked94_4 : scoreChunk 0x99b3 4 = 557234472807048960000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x99b3 0x43060ce5cc6 _ paddedOK94]
  decide +kernel

theorem checked94_5 : scoreChunk 0x99b3 5 = 508018606825551391206320745600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x99b3 0x43060ce5cc6 _ paddedOK94]
  decide +kernel

theorem checked94_6 : scoreChunk 0x99b3 6 = -153454537310448516134711241600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x99b3 0x43060ce5cc6 _ paddedOK94]
  decide +kernel

theorem checked94 : computedScore 0x99b3 < 0 := by
  rw [← sumChunks, checked94_0, checked94_1, checked94_2, checked94_3, checked94_4, checked94_5, checked94_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
