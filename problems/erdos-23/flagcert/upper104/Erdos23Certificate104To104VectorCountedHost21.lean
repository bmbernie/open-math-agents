import Erdos23Certificate104To104Prepared17
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK21 : Erdos23Certificate104To104Prepared17.valid 0x1084b 0x8101020709e = true := by
  decide +kernel

theorem checked21_0 : scoreChunk 0x1084b 0 = -301851177642774144000000000000 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x1084b 0x8101020709e _ paddedOK21]
  decide +kernel

theorem checked21_1 : scoreChunk 0x1084b 1 = 1311861701412265281673922049600 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x1084b 0x8101020709e _ paddedOK21]
  decide +kernel

theorem checked21_2 : scoreChunk 0x1084b 2 = -67489177576803398274649190400 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x1084b 0x8101020709e _ paddedOK21]
  decide +kernel

theorem checked21_3 : scoreChunk 0x1084b 3 = -1103967435449007360000000000000 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x1084b 0x8101020709e _ paddedOK21]
  decide +kernel

theorem checked21_4 : scoreChunk 0x1084b 4 = 0 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x1084b 0x8101020709e _ paddedOK21]
  decide +kernel

theorem checked21_5 : scoreChunk 0x1084b 5 = 170001766136946441345509030400 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x1084b 0x8101020709e _ paddedOK21]
  decide +kernel

theorem checked21_6 : scoreChunk 0x1084b 6 = -8566435091382928712497036800 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x1084b 0x8101020709e _ paddedOK21]
  decide +kernel

theorem checked21 : computedScore 0x1084b < 0 := by
  rw [← sumChunks, checked21_0, checked21_1, checked21_2, checked21_3, checked21_4, checked21_5, checked21_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
