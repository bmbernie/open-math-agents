import Erdos23Certificate90H8CorePack50Data
import FlagReplayPackedCoefficientProof

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration Erdos23RegularEight

def inputVectors50_36 : DenseMomentVectors :=
  [(4602518305223560128, #[-11230, -6133, -1168, 15737, -1168, 15737, -15505, -18224, 11832, 3833, -15505, -18224, 11832, 3833, 12314, 5114, -3297, -29712, -6051, 6666, -3049, 22409, -1640, 5570, -4152, 2509, -3203, 6953, -3297, -1640, 5570, -4152, 2509, 6666, -3049, 22409, -3203, 6953, -15714, 9215, 12812, 2138, 2669, 2315, 26800, 6939, 2669, 2315, -19186, -32068, -28537, -15714, 9215, 26800, 6939, -28537, -2457])]

def packedPart50_36 : List Int := [-0x99900000000000000000000037bc7fffffffffffffffffffff9393fffffffffffffffffffff2e9ffffffffffffffffffffffdc010000000000000000000001eb10000000000000000000001bde4000000000000000000000fa880000000000000000000004af1ffffffffffffffffffffffb7a7fffffffffffffffffffffd64bfffffffffffffffffffffc9c9fffffffffffffffffffff974fffffffffffffffffffffffb7a7fffffffffffffffffffffd64bfffffffffffffffffffffef4bfffffffffffffffffffffcdf3fffffffffffffffffffffee008000000000000000000000f587fffffffffffffffffffffc9ae0000000000000000000000c82fffffffffffffffffffffd43b80000000000000000000002fa3fffffffffffffffffffffcbebffffffffffffffffffffff633000000000000000000000081bffffffffffffffffffffffa8f80000000000000000000000cd00000000000000000000000ce0ffffffffffffffffffffff26b8000000000000000000000320bfffffffffffffffffffffec660000000000000000000001037ffffffffffffffffffffff51f0000000000000000000000199ffffffffffffffffffffff50ee0000000000000000000000be8ffffffffffffffffffffff2fb00000000000000000000005e8c000000000000000000000e8200000000000000000000000ce0ffffffffffffffffffffff602ffffffffffffffffffffff3f97fffffffffffffffffffffe20dfffffffffffffffffffffd1c800000000000000000000023980000000000000000000000f243fffffffffffffffffffffe20dfffffffffffffffffffffd1c800000000000000000000023980000000000000000000000f243fffffffffffffffffffff850e000000000000000000000048ffffffffffffffffffffffe143800000000000000000000012400000000000000000000002fea0000000000000000000002bde]

theorem packedPartOK50_36 : packedPart50_36 =
    inputVectors50_36.map (fun (_, a) => packRow ((2 : Int) ^ 101) (fun j : Fin 57 => a[j.val]?.getD 0)) := by
  decide +kernel

theorem packedPartBound50_36 : gramVectorBounds 57 51569 inputVectors50_36 = true := by
  decide +kernel

end Erdos23Certificate90H8Core
