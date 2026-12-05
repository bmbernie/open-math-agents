import Erdos23Certificate104To104Prepared17
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK18 : Erdos23Certificate104To104Prepared17.valid 0x844b 0x408102040fe = true := by
  decide +kernel

theorem checked18_0 : scoreChunk 0x844b 0 = 0 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x844b 0x408102040fe _ paddedOK18]
  decide +kernel

theorem checked18_1 : scoreChunk 0x844b 1 = -1318076985760186300730427931200 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x844b 0x408102040fe _ paddedOK18]
  decide +kernel

theorem checked18_2 : scoreChunk 0x844b 2 = 0 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x844b 0x408102040fe _ paddedOK18]
  decide +kernel

theorem checked18_3 : scoreChunk 0x844b 3 = -1130600751211008000000000000000 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x844b 0x408102040fe _ paddedOK18]
  decide +kernel

theorem checked18_4 : scoreChunk 0x844b 4 = 0 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x844b 0x408102040fe _ paddedOK18]
  decide +kernel

theorem checked18_5 : scoreChunk 0x844b 5 = -693369686494898031152007936000 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x844b 0x408102040fe _ paddedOK18]
  decide +kernel

theorem checked18_6 : scoreChunk 0x844b 6 = 3142036658107064062990526112000 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x844b 0x408102040fe _ paddedOK18]
  decide +kernel

theorem checked18 : computedScore 0x844b < 0 := by
  rw [← sumChunks, checked18_0, checked18_1, checked18_2, checked18_3, checked18_4, checked18_5, checked18_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
