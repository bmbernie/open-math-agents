import Erdos23Certificate100H9CoreBridge
import Erdos23Certificate100H9CoreHost1620

namespace Erdos23Certificate100H9
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 15000

theorem largeChecked1620 : Erdos23Certificate100H9Large.score (matrix 9 0x181830c40) = (5397089328132365711448575995618870272000) := by
  rw [← packedMatrix_eq]
  change Erdos23Certificate100H9Large.score Erdos23Certificate100H9Core.B1620 = _
  rw [← total_eq Erdos23Certificate100H9Core.B1620 Erdos23Certificate100H9Core.tags1620 Erdos23Certificate100H9Core.valid1620 Erdos23Certificate100H9Core.known1620]
  unfold Erdos23Certificate100H9Core.total
  rw [Erdos23Certificate100H9Core.score1620_0, Erdos23Certificate100H9Core.score1620_10, Erdos23Certificate100H9Core.score1620_20, Erdos23Certificate100H9Core.score1620_30, Erdos23Certificate100H9Core.score1620_40, Erdos23Certificate100H9Core.score1620_50, Erdos23Certificate100H9Core.score1620_60, Erdos23Certificate100H9Core.score1620_70, Erdos23Certificate100H9Core.score1620_80, Erdos23Certificate100H9Core.score1620_90, Erdos23Certificate100H9Core.score1620_100]
  decide +kernel

end Erdos23Certificate100H9
