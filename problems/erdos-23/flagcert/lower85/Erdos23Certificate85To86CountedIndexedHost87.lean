import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK87 : Erdos23Certificate85To86PaddedReplay.valid 0x405b3 0x200868c64ca6 = true := by
  decide +kernel

theorem chunkValue87_0 : scoreChunk 0x405b3 0 = -39632631454613736000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x405b3 0x200868c64ca6 _ paddedOK87]
  decide +kernel

theorem chunkValue87_1 : scoreChunk 0x405b3 1 = 653770961994804192000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x405b3 0x200868c64ca6 _ paddedOK87]
  decide +kernel

theorem chunkValue87_2 : scoreChunk 0x405b3 2 = -152996473305548797796474359680000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x405b3 0x200868c64ca6 _ paddedOK87]
  decide +kernel

theorem chunkValue87_3 : scoreChunk 0x405b3 3 = -256469063811037217976094680960000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x405b3 0x200868c64ca6 _ paddedOK87]
  decide +kernel

theorem chunkValue87_4 : scoreChunk 0x405b3 4 = -389914400260972385513714371680000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x405b3 0x200868c64ca6 _ paddedOK87]
  decide +kernel

theorem chunkValue87_5 : scoreChunk 0x405b3 5 = 37336424118342448693334257440000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x405b3 0x200868c64ca6 _ paddedOK87]
  decide +kernel

theorem chunkValue87_6 : scoreChunk 0x405b3 6 = 158980121360963378550622076760000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x405b3 0x200868c64ca6 _ paddedOK87]
  decide +kernel

theorem chunkValue87_7 : scoreChunk 0x405b3 7 = -3683207718762281049265999920000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x405b3 0x200868c64ca6 _ paddedOK87]
  decide +kernel

theorem chunkValue87_8 : scoreChunk 0x405b3 8 = -7534063434574474618229584560000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x405b3 0x200868c64ca6 _ paddedOK87]
  decide +kernel

theorem checked87 : compactScore 0x405b3 < 0 := by
  rw [← sumChunks, chunkValue87_0, chunkValue87_1, chunkValue87_2, chunkValue87_3, chunkValue87_4, chunkValue87_5, chunkValue87_6, chunkValue87_7, chunkValue87_8]
  decide +kernel

end Erdos23Certificate85To86Counted
