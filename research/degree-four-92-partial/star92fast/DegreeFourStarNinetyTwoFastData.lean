import DegreeFourStarComplementHostsBase
import DegreeFourStarNinetyTwoGroups0
import DegreeFourStarNinetyTwoGroups1
import DegreeFourStarNinetyTwoGroups2
import DegreeFourStarNinetyTwoGroups3
import DegreeFourStarNinetyTwoGroups4
import DegreeFourStarNinetyTwoGroups5
import DegreeFourStarNinetyTwoGroups6
import DegreeFourStarNinetyTwoGroups7
import DegreeFourStarNinetyTwoGroups8
import DegreeFourStarNinetyTwoGroups9
import DegreeFourStarNinetyTwoGroups10
import DegreeFourStarNinetyTwoGroups11
import DegreeFourStarNinetyTwoGroups12
import DegreeFourStarNinetyTwoGroups13
import DegreeFourStarNinetyTwoGroups14
import DegreeFourStarNinetyTwoGroups15
import DegreeFourStarNinetyTwoGroups16
import DegreeFourStarNinetyTwoGroups17
import DegreeFourStarNinetyTwoGroups18

import DegreeFourStarNinetyTwoData

namespace DegreeFourStarNinetyTwo
open Erdos23Catalogue.DegreeFourStarCoverage

def orbitGroups : List (OrbitTaggedGroup 25 8 Facts models) := [orbitGroup0, orbitGroup1, orbitGroup2, orbitGroup3, orbitGroup4, orbitGroup5, orbitGroup6, orbitGroup7, orbitGroup8, orbitGroup9, orbitGroup10, orbitGroup11, orbitGroup12, orbitGroup13, orbitGroup14, orbitGroup15, orbitGroup16, orbitGroup17, orbitGroup18, orbitGroup19, orbitGroup20, orbitGroup21, orbitGroup22, orbitGroup23, orbitGroup24, orbitGroup25, orbitGroup26, orbitGroup27, orbitGroup28, orbitGroup29, orbitGroup30, orbitGroup31, orbitGroup32, orbitGroup33, orbitGroup34, orbitGroup35, orbitGroup36, orbitGroup37]
theorem orbitGroups_bases : orbitGroups.map (·.base) = groups := rfl
end DegreeFourStarNinetyTwo
