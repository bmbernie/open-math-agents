import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK67 : Erdos23Certificate85To86PaddedReplay.valid 0x80473 0x400c10c244b6 = true := by
  decide +kernel

theorem chunkValue67_0 : scoreChunk 0x80473 0 = 273433720405889736000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x80473 0x400c10c244b6 _ paddedOK67]
  decide +kernel

theorem chunkValue67_1 : scoreChunk 0x80473 1 = -21679076804643720000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x80473 0x400c10c244b6 _ paddedOK67]
  decide +kernel

theorem chunkValue67_2 : scoreChunk 0x80473 2 = -211148303740654803380203610880000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x80473 0x400c10c244b6 _ paddedOK67]
  decide +kernel

theorem chunkValue67_3 : scoreChunk 0x80473 3 = -48000889166874172654694294880000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x80473 0x400c10c244b6 _ paddedOK67]
  decide +kernel

theorem chunkValue67_4 : scoreChunk 0x80473 4 = 161829556635679484488624028880000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x80473 0x400c10c244b6 _ paddedOK67]
  decide +kernel

theorem chunkValue67_5 : scoreChunk 0x80473 5 = 4596226983603411888323592000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x80473 0x400c10c244b6 _ paddedOK67]
  decide +kernel

theorem chunkValue67_6 : scoreChunk 0x80473 6 = -180242582299827262457629685760000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x80473 0x400c10c244b6 _ paddedOK67]
  decide +kernel

theorem chunkValue67_7 : scoreChunk 0x80473 7 = 17501957113433425364862969300000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x80473 0x400c10c244b6 _ paddedOK67]
  decide +kernel

theorem chunkValue67_8 : scoreChunk 0x80473 8 = 3567032628712948876203732240000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x80473 0x400c10c244b6 _ paddedOK67]
  decide +kernel

theorem checked67 : compactScore 0x80473 < 0 := by
  rw [← sumChunks, chunkValue67_0, chunkValue67_1, chunkValue67_2, chunkValue67_3, chunkValue67_4, chunkValue67_5, chunkValue67_6, chunkValue67_7, chunkValue67_8]
  decide +kernel

end Erdos23Certificate85To86Counted
