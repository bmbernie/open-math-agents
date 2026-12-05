import Erdos23Certificate104To104Prepared17
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK20 : Erdos23Certificate104To104Prepared17.valid 0x84b 0x101020509e = true := by
  decide +kernel

theorem checked20_0 : scoreChunk 0x84b 0 = 130409190454346496000000000000 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x84b 0x101020509e _ paddedOK20]
  decide +kernel

theorem checked20_1 : scoreChunk 0x84b 1 = 306711656710533741480179889600 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x84b 0x101020509e _ paddedOK20]
  decide +kernel

theorem checked20_2 : scoreChunk 0x84b 2 = 62410347336516920774739367200 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x84b 0x101020509e _ paddedOK20]
  decide +kernel

theorem checked20_3 : scoreChunk 0x84b 3 = -435255776545201920000000000000 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x84b 0x101020509e _ paddedOK20]
  decide +kernel

theorem checked20_4 : scoreChunk 0x84b 4 = 0 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x84b 0x101020509e _ paddedOK20]
  decide +kernel

theorem checked20_5 : scoreChunk 0x84b 5 = 366676806867036647714267673600 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x84b 0x101020509e _ paddedOK20]
  decide +kernel

theorem checked20_6 : scoreChunk 0x84b 6 = -430962965482739413322928067200 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x84b 0x101020509e _ paddedOK20]
  decide +kernel

theorem checked20 : computedScore 0x84b < 0 := by
  rw [← sumChunks, checked20_0, checked20_1, checked20_2, checked20_3, checked20_4, checked20_5, checked20_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
