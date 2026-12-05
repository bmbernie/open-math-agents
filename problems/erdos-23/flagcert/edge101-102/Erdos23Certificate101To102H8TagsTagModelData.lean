import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate101To102H8Tags
open Erd23Core
def models2 : List Nat := [0, 1]
theorem modelSeparation2 : checkModelSeparation 2 models2 = true := by decide +kernel
def models3 : List Nat := [0, 1, 3]
theorem modelSeparation3 : checkModelSeparation 3 models3 = true := by decide +kernel
abbrev models4 := Erdos23Certificate103R1H8Core.models4
abbrev models5 := Erdos23Certificate103R1H8Core.models5
abbrev models6 := Erdos23Certificate103R1H8Core.models6
theorem modelSeparation4 : checkModelSeparation 4 models4 = true := Erdos23Certificate103R1H8Core.modelSeparation4
theorem modelSeparation5 : checkModelSeparation 5 models5 = true := Erdos23Certificate103R1H8Core.modelSeparation5
theorem modelSeparation6 : checkModelSeparation 6 models6 = true := Erdos23Certificate103R1H8Core.modelSeparation6
end Erdos23Certificate101To102H8Tags


