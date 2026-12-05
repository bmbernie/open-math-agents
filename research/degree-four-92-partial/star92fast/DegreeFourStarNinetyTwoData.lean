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

namespace DegreeFourStarNinetyTwo
export DegreeFourStarComplementHosts (hostIndex)
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def groups : List (TaggedGroup 25 8 Facts models) := [group0, group1, group2, group3, group4, group5, group6, group7, group8, group9, group10, group11, group12, group13, group14, group15, group16, group17, group18, group19, group20, group21, group22, group23, group24, group25, group26, group27, group28, group29, group30, group31, group32, group33, group34, group35, group36, group37]
def rows : List (ℕ × PreparedRow 25 8 Facts) := groups.flatMap (·.source.rows)
end DegreeFourStarNinetyTwo
