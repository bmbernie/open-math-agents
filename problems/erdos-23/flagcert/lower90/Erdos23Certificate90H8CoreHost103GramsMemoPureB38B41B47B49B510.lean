import Erdos23Certificate90H8CoreHost103Tags
import Erdos23Certificate90H8CoreQuad54Data
import Erdos23Certificate90H8CoreQuad53Data
import Erdos23Certificate90H8CoreHalf50Data
import Erdos23Certificate90H8CoreBoost41Data
import Erdos23Certificate90H8CoreBoost49Data
import Erdos23Certificate90H8CoreBoost38Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erd23Core

theorem halfNumber103_54 : quadFast54 host103 tags103_3 = -19904165011270718351071507729612800 := by
  decide +kernel

theorem halfNumber103_53 : quadFast53 host103 tags103_3 = 556467211407229745148982705774694400 := by
  decide +kernel

theorem halfNumber103_50 : halfFast50 host103 tags103_4 = -223472350579558221981645317097062400 := by
  decide +kernel

theorem halfNumber103_41 : boostFast41 host103 tags103_4 = -454019269764346512168246531880181760 := by
  decide +kernel

theorem halfNumber103_49 : boostFast49 host103 tags103_4 = -889005655649626157052829702249021440 := by
  decide +kernel

theorem halfNumber103_38 : boostFast38 host103 tags103_4 = 28363563513324836702508653026099200 := by
  decide +kernel

end Erdos23Certificate90H8Core
