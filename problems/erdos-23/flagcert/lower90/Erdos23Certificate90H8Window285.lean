import Erdos23Certificate90H8HostBundle285
import Erdos23Certificate90H8HostBundle290
import Erdos23Certificate90H8HostBundle295

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erdos23Enumeration

theorem checkedWindow285 (i : Fin 15) :
    score (matrix 8 (FlagHosts8.masks8[285+i.val]?.getD 0)) < 0 := by
  fin_cases i
  · exact checked285
  · exact checked286
  · exact checked287
  · exact checked288
  · exact checked289
  · exact checked290
  · exact checked291
  · exact checked292
  · exact checked293
  · exact checked294
  · exact checked295
  · exact checked296
  · exact checked297
  · exact checked298
  · exact checked299

end Erdos23Certificate90H8
