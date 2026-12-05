import Erdos23Certificate100H8SmallCorePackedSign4Row0

namespace Erdos23Certificate100H8SmallCore
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erdos23Enumeration

theorem packSignWin4_0_224 : checkIndexWindow packSignCheck4_0 224 32 = true := by decide +kernel

end Erdos23Certificate100H8SmallCore
