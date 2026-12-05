import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK71 : Erdos23Certificate85To86PaddedReplay.valid 0x80873 0x401410c25496 = true := by
  decide +kernel

theorem chunkValue71_0 : scoreChunk 0x80873 0 = 155143213235350956000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x80873 0x401410c25496 _ paddedOK71]
  decide +kernel

theorem chunkValue71_1 : scoreChunk 0x80873 1 = 377178882787925064000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x80873 0x401410c25496 _ paddedOK71]
  decide +kernel

theorem chunkValue71_2 : scoreChunk 0x80873 2 = -130703088503477045716392355200000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x80873 0x401410c25496 _ paddedOK71]
  decide +kernel

theorem chunkValue71_3 : scoreChunk 0x80873 3 = -273773402889537151870945996320000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x80873 0x401410c25496 _ paddedOK71]
  decide +kernel

theorem chunkValue71_4 : scoreChunk 0x80873 4 = 80332584430900031615103586560000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x80873 0x401410c25496 _ paddedOK71]
  decide +kernel

theorem chunkValue71_5 : scoreChunk 0x80873 5 = -32443646927720578314354152640000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x80873 0x401410c25496 _ paddedOK71]
  decide +kernel

theorem chunkValue71_6 : scoreChunk 0x80873 6 = -133441841346597607603043168520000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x80873 0x401410c25496 _ paddedOK71]
  decide +kernel

theorem chunkValue71_7 : scoreChunk 0x80873 7 = -7068557920439569321256268780000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x80873 0x401410c25496 _ paddedOK71]
  decide +kernel

theorem chunkValue71_8 : scoreChunk 0x80873 8 = -35366438796208654071135429000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x80873 0x401410c25496 _ paddedOK71]
  decide +kernel

theorem checked71 : compactScore 0x80873 < 0 := by
  rw [← sumChunks, chunkValue71_0, chunkValue71_1, chunkValue71_2, chunkValue71_3, chunkValue71_4, chunkValue71_5, chunkValue71_6, chunkValue71_7, chunkValue71_8]
  decide +kernel

end Erdos23Certificate85To86Counted
