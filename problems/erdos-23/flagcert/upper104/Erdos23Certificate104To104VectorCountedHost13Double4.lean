import Erdos23Certificate104To104Prepared17
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK13 : Erdos23Certificate104To104Prepared17.valid 0x1061 0x20108a0092 = true := by
  decide +kernel

theorem checked13_4 : scoreChunk 0x1061 4 = -7456768884759501761247763200 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x1061 0x20108a0092 _ paddedOK13]
  decide +kernel

theorem checked13_5 : scoreChunk 0x1061 5 = 816614663863009165666067001600 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x1061 0x20108a0092 _ paddedOK13]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
