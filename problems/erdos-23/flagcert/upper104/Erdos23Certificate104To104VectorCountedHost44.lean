import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK44 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x713 0x8c24444a6 = true := by
  decide +kernel

theorem checked44_0 : scoreChunk 0x713 0 = -205932793624588800000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x713 0x8c24444a6 _ paddedOK44]
  decide +kernel

theorem checked44_1 : scoreChunk 0x713 1 = -833508500013043215656529326400 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x713 0x8c24444a6 _ paddedOK44]
  decide +kernel

theorem checked44_2 : scoreChunk 0x713 2 = -26974764089382320829791712000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x713 0x8c24444a6 _ paddedOK44]
  decide +kernel

theorem checked44_3 : scoreChunk 0x713 3 = -123433277976896586170534092800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x713 0x8c24444a6 _ paddedOK44]
  decide +kernel

theorem checked44_4 : scoreChunk 0x713 4 = -611250700656215613008550981600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x713 0x8c24444a6 _ paddedOK44]
  decide +kernel

theorem checked44_5 : scoreChunk 0x713 5 = 1999308785288982605042881768800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x713 0x8c24444a6 _ paddedOK44]
  decide +kernel

theorem checked44_6 : scoreChunk 0x713 6 = -198219506673938828821430688000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x713 0x8c24444a6 _ paddedOK44]
  decide +kernel

theorem checked44 : computedScore 0x713 < 0 := by
  rw [← sumChunks, checked44_0, checked44_1, checked44_2, checked44_3, checked44_4, checked44_5, checked44_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
