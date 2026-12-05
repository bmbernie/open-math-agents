import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK59 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x4033 0x8200c24486 = true := by
  decide +kernel

theorem checked59_0 : scoreChunk 0x4033 0 = 307477436032343808000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x4033 0x8200c24486 _ paddedOK59]
  decide +kernel

theorem checked59_1 : scoreChunk 0x4033 1 = -2222309193414869811594691641600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x4033 0x8200c24486 _ paddedOK59]
  decide +kernel

theorem checked59_2 : scoreChunk 0x4033 2 = -443418431821906870143061632000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x4033 0x8200c24486 _ paddedOK59]
  decide +kernel

theorem checked59_3 : scoreChunk 0x4033 3 = 0 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x4033 0x8200c24486 _ paddedOK59]
  decide +kernel

theorem checked59_4 : scoreChunk 0x4033 4 = 1614328740359066871541712217600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x4033 0x8200c24486 _ paddedOK59]
  decide +kernel

theorem checked59_5 : scoreChunk 0x4033 5 = 882890466083915571825981715200 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x4033 0x8200c24486 _ paddedOK59]
  decide +kernel

theorem checked59_6 : scoreChunk 0x4033 6 = -138979799530359794551994803200 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x4033 0x8200c24486 _ paddedOK59]
  decide +kernel

theorem checked59 : computedScore 0x4033 < 0 := by
  rw [← sumChunks, checked59_0, checked59_1, checked59_2, checked59_3, checked59_4, checked59_5, checked59_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
