import Erdos23Certificate104To104Prepared17
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK104 : Erdos23Certificate104To104Prepared17.valid 0xe5b3 0x4ca64c64ce6 = true := by
  decide +kernel

theorem checked104_0 : scoreChunk 0xe5b3 0 = -107727047334998784000000000000 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0xe5b3 0x4ca64c64ce6 _ paddedOK104]
  decide +kernel

theorem checked104_1 : scoreChunk 0xe5b3 1 = 0 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0xe5b3 0x4ca64c64ce6 _ paddedOK104]
  decide +kernel

theorem checked104_2 : scoreChunk 0xe5b3 2 = -957027371642495616712863398400 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0xe5b3 0x4ca64c64ce6 _ paddedOK104]
  decide +kernel

theorem checked104_3 : scoreChunk 0xe5b3 3 = -350167230947761920000000000000 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0xe5b3 0x4ca64c64ce6 _ paddedOK104]
  decide +kernel

theorem checked104_4 : scoreChunk 0xe5b3 4 = 1017558602517219840000000000000 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0xe5b3 0x4ca64c64ce6 _ paddedOK104]
  decide +kernel

theorem checked104_5 : scoreChunk 0xe5b3 5 = 291318909719161066190065094400 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0xe5b3 0x4ca64c64ce6 _ paddedOK104]
  decide +kernel

theorem checked104_6 : scoreChunk 0xe5b3 6 = 106033388043271181249571091200 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0xe5b3 0x4ca64c64ce6 _ paddedOK104]
  decide +kernel

theorem checked104 : computedScore 0xe5b3 < 0 := by
  rw [← sumChunks, checked104_0, checked104_1, checked104_2, checked104_3, checked104_4, checked104_5, checked104_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
