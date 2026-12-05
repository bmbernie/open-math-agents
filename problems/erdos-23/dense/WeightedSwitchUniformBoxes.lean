import WeightedSwitchUniformLinear
import WeightedSwitchBoxes

namespace Erdos23SwitchSat.Uniform

def boxRows (mode : Mode) (box : GainBox) : List LinearRow :=
  baseRows mode ++ (List.finRange 6).map (fun i => countRow (i.val+1) (box i))

end Erdos23SwitchSat.Uniform
