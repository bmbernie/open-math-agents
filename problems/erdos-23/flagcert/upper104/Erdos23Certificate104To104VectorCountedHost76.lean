import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK76 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x104073 0x828210c24496 = true := by
  decide +kernel

theorem checked76_0 : scoreChunk 0x104073 0 = 6701522868532800000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x104073 0x828210c24496 _ paddedOK76]
  decide +kernel

theorem checked76_1 : scoreChunk 0x104073 1 = -378669281149992938629122799200 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x104073 0x828210c24496 _ paddedOK76]
  decide +kernel

theorem checked76_2 : scoreChunk 0x104073 2 = 608454049374852339022212340800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x104073 0x828210c24496 _ paddedOK76]
  decide +kernel

theorem checked76_3 : scoreChunk 0x104073 3 = -197896573730883248286329880000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x104073 0x828210c24496 _ paddedOK76]
  decide +kernel

theorem checked76_4 : scoreChunk 0x104073 4 = 0 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x104073 0x828210c24496 _ paddedOK76]
  decide +kernel

theorem checked76_5 : scoreChunk 0x104073 5 = -62474496989077272821888812800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x104073 0x828210c24496 _ paddedOK76]
  decide +kernel

theorem checked76_6 : scoreChunk 0x104073 6 = 23874026339413035227869257600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x104073 0x828210c24496 _ paddedOK76]
  decide +kernel

theorem checked76 : computedScore 0x104073 < 0 := by
  rw [← sumChunks, checked76_0, checked76_1, checked76_2, checked76_3, checked76_4, checked76_5, checked76_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
