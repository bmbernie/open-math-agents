import DegreeFourStarComplementHostsBase
import DegreeFourStarNinetyOneGroups0
import DegreeFourStarNinetyOneGroups1
import DegreeFourStarNinetyOneGroups2
import DegreeFourStarNinetyOneGroups3
import DegreeFourStarNinetyOneGroups4
import DegreeFourStarNinetyOneGroups5
import DegreeFourStarNinetyOneGroups6
import DegreeFourStarNinetyOneGroups7
import DegreeFourStarNinetyOneGroups8
import DegreeFourStarNinetyOneGroups9
import DegreeFourStarNinetyOneGroups10
import DegreeFourStarNinetyOneGroups11
import DegreeFourStarNinetyOneGroups12
import DegreeFourStarNinetyOneGroups13
import DegreeFourStarNinetyOneGroups14
import DegreeFourStarNinetyOneGroups15
import DegreeFourStarNinetyOneGroups16
import DegreeFourStarNinetyOneGroups17
import DegreeFourStarNinetyOneGroups18

namespace DegreeFourStarNinetyOne
export DegreeFourStarComplementHosts (hostIndex)
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def groups : List (TaggedGroup 25 8 Facts models) := [group0, group1, group2, group3, group4, group5, group6, group7, group8, group9, group10, group11, group12, group13, group14, group15, group16, group17, group18, group19, group20, group21, group22, group23, group24, group25, group26, group27, group28, group29, group30, group31, group32, group33, group34, group35, group36, group37]
def rows : List (ℕ × PreparedRow 25 8 Facts) := groups.flatMap (·.source.rows)
end DegreeFourStarNinetyOne
