import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK34 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x113 0x40444486 = true := by
  decide +kernel

theorem checked34_0 : scoreChunk 0x113 0 = 8505436682679552000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x113 0x40444486 _ paddedOK34]
  decide +kernel

theorem checked34_1 : scoreChunk 0x113 1 = -78391487245265208412457875200 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x113 0x40444486 _ paddedOK34]
  decide +kernel

theorem checked34_2 : scoreChunk 0x113 2 = 0 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x113 0x40444486 _ paddedOK34]
  decide +kernel

theorem checked34_3 : scoreChunk 0x113 3 = 31389972754251574876289184000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x113 0x40444486 _ paddedOK34]
  decide +kernel

theorem checked34_4 : scoreChunk 0x113 4 = -123548542761451683674446956000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x113 0x40444486 _ paddedOK34]
  decide +kernel

theorem checked34_5 : scoreChunk 0x113 5 = -89133714151820953208742086400 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x113 0x40444486 _ paddedOK34]
  decide +kernel

theorem checked34_6 : scoreChunk 0x113 6 = 251167582706494119449880096000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x113 0x40444486 _ paddedOK34]
  decide +kernel

theorem checked34 : computedScore 0x113 < 0 := by
  rw [← sumChunks, checked34_0, checked34_1, checked34_2, checked34_3, checked34_4, checked34_5, checked34_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
