import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK68 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x180473 0xc20c10c244b6 = true := by
  decide +kernel

theorem checked68_0 : scoreChunk 0x180473 0 = -21905148369823488000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x180473 0xc20c10c244b6 _ paddedOK68]
  decide +kernel

theorem checked68_1 : scoreChunk 0x180473 1 = -529775308672727040000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x180473 0xc20c10c244b6 _ paddedOK68]
  decide +kernel

theorem checked68_2 : scoreChunk 0x180473 2 = 1308547504564140100453509254400 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x180473 0xc20c10c244b6 _ paddedOK68]
  decide +kernel

theorem checked68_3 : scoreChunk 0x180473 3 = -382401885672809435274057216000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x180473 0xc20c10c244b6 _ paddedOK68]
  decide +kernel

theorem checked68_4 : scoreChunk 0x180473 4 = 0 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x180473 0xc20c10c244b6 _ paddedOK68]
  decide +kernel

theorem checked68_5 : scoreChunk 0x180473 5 = -1205057882663816930441481465600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x180473 0xc20c10c244b6 _ paddedOK68]
  decide +kernel

theorem checked68_6 : scoreChunk 0x180473 6 = 830581970119153993047463833600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x180473 0xc20c10c244b6 _ paddedOK68]
  decide +kernel

theorem checked68 : computedScore 0x180473 < 0 := by
  rw [← sumChunks, checked68_0, checked68_1, checked68_2, checked68_3, checked68_4, checked68_5, checked68_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
