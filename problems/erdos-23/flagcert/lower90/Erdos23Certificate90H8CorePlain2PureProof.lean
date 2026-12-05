import Erdos23Certificate90H8CorePlain2
import Erdos23Certificate90H8CorePlain2Pure

namespace Erdos23Certificate90H8Core

theorem fastPlain2Pure_eq (B : Erd23Core.Matrix 8) (tags : List (Erd23Core.RootTag 8))
    (verified : Erd23Core.checkFootprintTags B 5 tags = true) :
    fastPlain2Pure B tags = tg2 B tags :=
  fastPlain2_eq B tags verified

end Erdos23Certificate90H8Core

