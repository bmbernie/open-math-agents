import Erdos23Certificate90H8CorePack50Data
import FlagReplayPackedCoefficientProof

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration Erdos23RegularEight

def inputVectors50_10 : DenseMomentVectors :=
  [(22045192966325276352, #[0, 0, -10552, -4176, 10552, 4176, 22274, -20675, -11123, -5980, -22274, 20675, 11123, 5980, 0, 0, 757, 0, 0, 22002, 435, 1234, -214, 12515, 6716, -24173, 14345, -6883, -757, 214, -12515, -6716, 24173, -22002, -435, -1234, -14345, 6883, 8075, 16787, 0, 0, -952, -27834, -33364, 4085, 952, 27834, 0, 0, 3174, -8075, -16787, 33364, -4085, -3174, 0]), (19819396054443205440, #[0, 0, 28301, 1590, -28301, -1590, 18811, 15007, 30042, -4593, -18811, -15007, -30042, 4593, 0, 0, 1270, 0, 0, 9146, -9591, -10733, 7654, -1682, -9100, -15207, -4634, -6075, -1270, -7654, 1682, 9100, 15207, -9146, 9591, 10733, 4634, 6075, 5038, -18305, 0, 0, -6374, -24677, 8208, -28819, 6374, 24677, 0, 0, 7719, -5038, 18305, -8208, 28819, -7719, 0])]

def packedPart50_10 : List Int := [-0x63300000000000000000000003fd3ffffffffffffffffffffefb5800000000000000000000041930000000000000000000000fc57fffffffffffffffffffffce67fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc9a2fffffffffffffffffffffff11ffffffffffffffffffffffe0160000000000000000000008254000000000000000000000365d00000000000000000000000edffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdf367fffffffffffffffffffff81d3fffffffffffffffffffffca3a00000000000000000000038090000000000000000000000269000000000000000000000006cc000000000000000000000abe3fffffffffffffffffffffa1930000000000000000000000d1e0000000000000000000000c38bffffffffffffffffffffffe5400000000000000000000002f50000000000000000000000d717fffffffffffffffffffff1fdc000000000000000000000bcd9fffffffffffffffffffffe5c3fffffffffffffffffffffe78e80000000000000000000000357ffffffffffffffffffffff65bffffffffffffffffffffffe4cfffffffffffffffffffffd506fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd0affffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd147fffffffffffffffffffffd48cfffffffffffffffffffffd79e80000000000000000000015c080000000000000000000002eb80000000000000000000002b7300000000000000000000028617ffffffffffffffffffffea3f7fffffffffffffffffffffdf5ffffffffffffffffffffffd6c800000000000000000000008280000000000000000000000a4e000000000000000000000000000000000000000000000000000, -0xf137ffffffffffffffffffffe3db4000000000000000000000401ffffffffffffffffffffffb87f00000000000000000000009d6ffffffffffffffffffffff8763fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffcfcd7fffffffffffffffffffff9c68000000000000000000000e125fffffffffffffffffffffdff00000000000000000000003032800000000000000000000063980000000000000000000000000000000000000000000000000000000000000000000000023c07fffffffffffffffffffffb147fffffffffffffffffffffd089fffffffffffffffffffffede5fffffffffffffffffffffeb097fffffffffffffffffffff6a240000000000000000000004773fffffffffffffffffffffc498fffffffffffffffffffffee39ffffffffffffffffffffffe5b80000000000000000000003bcc00000000000000000000004f60000000000000000000000bdd8000000000000000000000486800000000000000000000076ce000000000000000000000238c0000000000000000000000348ffffffffffffffffffffff886800000000000000000000053da0000000000000000000002576fffffffffffffffffffffee22fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb09ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdc1e000000000000000000000755a0000000000000000000001d4f800000000000000000000125ec00000000000000000000023e1fffffffffffffffffffff8aa5fffffffffffffffffffffe2b07ffffffffffffffffffffeda140000000000000000000000c6c0000000000000000000006e8cffffffffffffffffffffffce4fffffffffffffffffffffe45cc00000000000000000000000000000000000000000000000000]

theorem packedPartOK50_10 : packedPart50_10 =
    inputVectors50_10.map (fun (_, a) => packRow ((2 : Int) ^ 101) (fun j : Fin 57 => a[j.val]?.getD 0)) := by
  decide +kernel

theorem packedPartBound50_10 : gramVectorBounds 57 51569 inputVectors50_10 = true := by
  decide +kernel

end Erdos23Certificate90H8Core
