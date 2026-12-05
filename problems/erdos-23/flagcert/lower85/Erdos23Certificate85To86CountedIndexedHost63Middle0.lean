import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK63 : Erdos23Certificate85To86PaddedReplay.valid 0x473 0x810c244b6 = true := by
  decide +kernel

theorem chunkValue63_0 : scoreChunk 0x473 0 = -256166946144448416000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x473 0x810c244b6 _ paddedOK63]
  decide +kernel

theorem chunkValue63_1 : scoreChunk 0x473 1 = -237813230902639392000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x473 0x810c244b6 _ paddedOK63]
  decide +kernel

theorem chunkValue63_2 : scoreChunk 0x473 2 = 189880413325348454186436161280000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x473 0x810c244b6 _ paddedOK63]
  decide +kernel

theorem chunkValue63_3 : scoreChunk 0x473 3 = -239075872229708866748201319360000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x473 0x810c244b6 _ paddedOK63]
  decide +kernel

end Erdos23Certificate85To86Counted
