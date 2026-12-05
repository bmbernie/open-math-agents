import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK71 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x80873 0x401410c25496 = true := by
  decide +kernel

theorem checked71_0 : scoreChunk 0x80873 0 = 47609658979964928000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x80873 0x401410c25496 _ paddedOK71]
  decide +kernel

theorem checked71_1 : scoreChunk 0x80873 1 = 284015847326441029794983973600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x80873 0x401410c25496 _ paddedOK71]
  decide +kernel

theorem checked71_2 : scoreChunk 0x80873 2 = 97802937198774396995979988800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x80873 0x401410c25496 _ paddedOK71]
  decide +kernel

theorem checked71_3 : scoreChunk 0x80873 3 = -345419718456712693834032300000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x80873 0x401410c25496 _ paddedOK71]
  decide +kernel

theorem checked71_4 : scoreChunk 0x80873 4 = 214337404589077663211777659200 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x80873 0x401410c25496 _ paddedOK71]
  decide +kernel

theorem checked71_5 : scoreChunk 0x80873 5 = -299705624636266252748745878400 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x80873 0x401410c25496 _ paddedOK71]
  decide +kernel

theorem checked71_6 : scoreChunk 0x80873 6 = 1348735533675285828856291200 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x80873 0x401410c25496 _ paddedOK71]
  decide +kernel

theorem checked71 : computedScore 0x80873 < 0 := by
  rw [← sumChunks, checked71_0, checked71_1, checked71_2, checked71_3, checked71_4, checked71_5, checked71_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
