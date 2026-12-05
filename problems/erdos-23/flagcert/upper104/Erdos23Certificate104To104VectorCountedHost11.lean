import Erdos23Certificate104To104Prepared17
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK11 : Erdos23Certificate104To104Prepared17.valid 0x20861 0x101010921092 = true := by
  decide +kernel

theorem checked11_0 : scoreChunk 0x20861 0 = 7075201464999360000000000000 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x20861 0x101010921092 _ paddedOK11]
  decide +kernel

theorem checked11_1 : scoreChunk 0x20861 1 = -501453212913924830505407260800 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x20861 0x101010921092 _ paddedOK11]
  decide +kernel

theorem checked11_2 : scoreChunk 0x20861 2 = -53109196080324238146592238400 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x20861 0x101010921092 _ paddedOK11]
  decide +kernel

theorem checked11_3 : scoreChunk 0x20861 3 = 0 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x20861 0x101010921092 _ paddedOK11]
  decide +kernel

theorem checked11_4 : scoreChunk 0x20861 4 = -62012274049962552601889049600 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x20861 0x101010921092 _ paddedOK11]
  decide +kernel

theorem checked11_5 : scoreChunk 0x20861 5 = 373715281416147642067464984000 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x20861 0x101010921092 _ paddedOK11]
  decide +kernel

theorem checked11_6 : scoreChunk 0x20861 6 = 235773458333561915424776764800 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x20861 0x101010921092 _ paddedOK11]
  decide +kernel

theorem checked11 : computedScore 0x20861 < 0 := by
  rw [← sumChunks, checked11_0, checked11_1, checked11_2, checked11_3, checked11_4, checked11_5, checked11_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
