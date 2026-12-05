import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK73 : Erdos23Certificate85To86PaddedReplay.valid 0x82073 0x404414c24496 = true := by
  decide +kernel

theorem chunkValue73_0 : scoreChunk 0x82073 0 = 15608939093182512000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x82073 0x404414c24496 _ paddedOK73]
  decide +kernel

theorem chunkValue73_1 : scoreChunk 0x82073 1 = 552983364063134928000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x82073 0x404414c24496 _ paddedOK73]
  decide +kernel

theorem chunkValue73_2 : scoreChunk 0x82073 2 = 138031561873786794283607644800000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x82073 0x404414c24496 _ paddedOK73]
  decide +kernel

theorem chunkValue73_3 : scoreChunk 0x82073 3 = -201323472635521106245831690080000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x82073 0x404414c24496 _ paddedOK73]
  decide +kernel

theorem chunkValue73_4 : scoreChunk 0x82073 4 = 62421326815261794167849846400000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x82073 0x404414c24496 _ paddedOK73]
  decide +kernel

theorem chunkValue73_5 : scoreChunk 0x82073 5 = -244847892114531481161530168640000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x82073 0x404414c24496 _ paddedOK73]
  decide +kernel

theorem chunkValue73_6 : scoreChunk 0x82073 6 = -294498088170697025105766724680000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x82073 0x404414c24496 _ paddedOK73]
  decide +kernel

theorem chunkValue73_7 : scoreChunk 0x82073 7 = 644911907104858655865792420000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x82073 0x404414c24496 _ paddedOK73]
  decide +kernel

theorem chunkValue73_8 : scoreChunk 0x82073 8 = -29162764066007605336906569120000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x82073 0x404414c24496 _ paddedOK73]
  decide +kernel

theorem checked73 : compactScore 0x82073 < 0 := by
  rw [← sumChunks, chunkValue73_0, chunkValue73_1, chunkValue73_2, chunkValue73_3, chunkValue73_4, chunkValue73_5, chunkValue73_6, chunkValue73_7, chunkValue73_8]
  decide +kernel

end Erdos23Certificate85To86Counted
