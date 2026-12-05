import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK67 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x80473 0x400c10c244b6 = true := by
  decide +kernel

theorem checked67_0 : scoreChunk 0x80473 0 = 75425752121448960000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x80473 0x400c10c244b6 _ paddedOK67]
  decide +kernel

theorem checked67_1 : scoreChunk 0x80473 1 = -501997066741145960204048690400 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x80473 0x400c10c244b6 _ paddedOK67]
  decide +kernel

theorem checked67_2 : scoreChunk 0x80473 2 = 234103760905617135659026454400 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x80473 0x400c10c244b6 _ paddedOK67]
  decide +kernel

theorem checked67_3 : scoreChunk 0x80473 3 = -480990227982784900860813379200 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x80473 0x400c10c244b6 _ paddedOK67]
  decide +kernel

theorem checked67_4 : scoreChunk 0x80473 4 = -152561622582836236769563317600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x80473 0x400c10c244b6 _ paddedOK67]
  decide +kernel

theorem checked67_5 : scoreChunk 0x80473 5 = 1180900204657176879532919169600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x80473 0x400c10c244b6 _ paddedOK67]
  decide +kernel

theorem checked67_6 : scoreChunk 0x80473 6 = -354891551550099468089777222400 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x80473 0x400c10c244b6 _ paddedOK67]
  decide +kernel

theorem checked67 : computedScore 0x80473 < 0 := by
  rw [← sumChunks, checked67_0, checked67_1, checked67_2, checked67_3, checked67_4, checked67_5, checked67_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
