import Erdos23Certificate103R1H8CoreData
import Erdos23Certificate103R1H8CorePadding
import Erdos23Certificate103R1H8CoreHost35ValueGroup42
import Erdos23Certificate103R1H8CoreHost35ValueGroup43
import Erdos23Certificate103R1H8CoreHost35Group44Pinned

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

theorem value35_16 : b16 host35 = -22532289925824000000000000 := by
  have h := congrArg₂ Int.add groupValue35_42 (congrArg₂ Int.add groupValue35_43 (congrArg₂ Int.add groupValue35_44 ((rfl : (0 : Int) = 0))))
  exact h.trans (by decide +kernel)

end Erdos23Certificate103R1H8Core
