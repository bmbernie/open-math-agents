import IndependentCoreFastMasks

namespace Alpha12ExtraMaskChecks
open N5Reduction.IndependentCoreMask
set_option maxRecDepth 15000
set_option maxHeartbeats 0

def rows64 : List (Term 13) := [
  ⟨1666667, .cut 0x3ff, -15⟩,
  ⟨1666667, .cut 0x9b, -18⟩,
  ⟨833333, .cut 0x383, -18⟩
]
theorem checked64 : verifies 85 9 4 12 0xe0c4d936646408c6000 rows64 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows65 : List (Term 13) := [
  ⟨333333, .cut 0x380, -12⟩,
  ⟨1333333, .cut 0x3fb, -18⟩,
  ⟨666667, .cut 0x24b, -18⟩,
  ⟨666667, .cut 0x233, -18⟩,
  ⟨333333, .cut 0x383, -18⟩
]
theorem checked65 : verifies 85 9 4 12 0xe0d19c9604349982200 rows65 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows66 : List (Term 13) := [
  ⟨1176471, .cut 0x3ff, -14⟩,
  ⟨588235, .cut 0x30c, -16⟩,
  ⟨882353, .cut 0x79f, -18⟩,
  ⟨1764706, .cut 0x383, -18⟩
]
theorem checked66 : verifies 85 9 4 12 0xe0dc181e60506063300 rows66 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows67 : List (Term 13) := [
  ⟨710660, .cut 0x600, -10⟩,
  ⟨346870, .cut 0x3ff, -15⟩,
  ⟨42301, .cut 0x560, -17⟩,
  ⟨245347, .cut 0x298, -17⟩,
  ⟨642978, .cut 0x79f, -18⟩,
  ⟨338409, .cut 0x7e7, -18⟩,
  ⟨465313, .cut 0x386, -19⟩
]
theorem checked67 : verifies 85 9 4 12 0xe19c303e6118c0c6000 rows67 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows68 : List (Term 13) := [
  ⟨416667, .cut 0x7bf, -14⟩,
  ⟨833333, .cut 0x352, -20⟩,
  ⟨833333, .cut 0x3a4, -21⟩
]
theorem checked68 : verifies 85 9 4 12 0xe91d26a40909a064801 rows68 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows69 : List (Term 13) := [
  ⟨457516, .cut 0x7df, -14⟩,
  ⟨163399, .cut 0x7e7, -16⟩,
  ⟨65359, .cut 0x3f9, -21⟩,
  ⟨784314, .cut 0x338, -20⟩,
  ⟨915033, .cut 0x3c1, -21⟩
]
theorem checked69 : verifies 85 9 4 12 0xf05e0e70060630c1c00 rows69 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows70 : List (Term 13) := [
  ⟨44643, .cut 0x3e7, -22⟩,
  ⟨758929, .cut 0x3e0, -21⟩,
  ⟨312500, .cut 0x307, -19⟩,
  ⟨535714, .cut 0x3c3, -24⟩
]
theorem checked70 : verifies 85 9 4 12 0xf0d83fc018182860c00 rows70 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows71 : List (Term 13) := [
  ⟨373444, .cut 0x700, -14⟩,
  ⟨912863, .cut 0x3ff, -15⟩,
  ⟨165975, .cut 0x4e0, -17⟩,
  ⟨311203, .cut 0x7e7, -18⟩,
  ⟨82988, .cut 0x7dc, -19⟩,
  ⟨622407, .cut 0x3c4, -20⟩
]
theorem checked71 : verifies 85 9 4 12 0xf11e203e232230c6000 rows71 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows72 : List (Term 13) := [
  ⟨588235, .cut 0x5ff, -14⟩,
  ⟨588235, .cut 0xc88, -18⟩,
  ⟨588235, .cut 0xe8f, -21⟩
]
theorem checked72 : verifies 85 9 4 12 0x103cba2e08703e042200 rows72 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows73 : List (Term 13) := [
  ⟨45662, .cut 0x77f, -14⟩,
  ⟨182648, .cut 0xcff, -13⟩,
  ⟨913242, .cut 0xc88, -18⟩,
  ⟨45662, .cut 0xd08, -18⟩,
  ⟨684932, .cut 0xd8f, -21⟩
]
theorem checked73 : verifies 85 9 4 12 0x103d38ce006c66242200 rows73 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows74 : List (Term 13) := [
  ⟨169173, .cut 0xd7f, -13⟩,
  ⟨281955, .cut 0x6ff, -14⟩,
  ⟨300752, .cut 0xc88, -18⟩,
  ⟨432331, .cut 0xd08, -18⟩,
  ⟨18797, .cut 0x131, -15⟩,
  ⟨131579, .cut 0xc03, -16⟩,
  ⟨526316, .cut 0xd8f, -21⟩
]
theorem checked74 : verifies 85 9 4 12 0x103d3a4e003c66242200 rows74 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows75 : List (Term 13) := [
  ⟨619048, .cut 0x5ff, -14⟩,
  ⟨571429, .cut 0x720, -17⟩,
  ⟨428571, .cut 0x528, -17⟩,
  ⟨428571, .cut 0xd4, -15⟩,
  ⟨476190, .cut 0x72f, -22⟩,
  ⟨285714, .cut 0x40f, -18⟩
]
theorem checked75 : verifies 85 9 4 12 0x103e139a01bd45144000 rows75 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows76 : List (Term 13) := [
  ⟨869565, .cut 0xe7f, -13⟩,
  ⟨434783, .cut 0x588, -17⟩,
  ⟨869565, .cut 0x74, -15⟩,
  ⟨434783, .cut 0x59f, -22⟩
]
theorem checked76 : verifies 85 9 4 12 0x103e89cc01364e842200 rows76 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows77 : List (Term 13) := [
  ⟨465116, .cut 0xcff, -13⟩,
  ⟨465116, .cut 0x77f, -14⟩,
  ⟨697674, .cut 0x588, -17⟩,
  ⟨1395349, .cut 0x74, -15⟩,
  ⟨930233, .cut 0x59f, -22⟩
]
theorem checked77 : verifies 85 9 4 12 0x103e8acc01362e842200 rows77 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows78 : List (Term 13) := [
  ⟨1181435, .cut 0xcff, -13⟩,
  ⟨590717, .cut 0x588, -17⟩,
  ⟨295359, .cut 0x47, -13⟩,
  ⟨759494, .cut 0x78f, -22⟩,
  ⟨84388, .cut 0x40f, -18⟩
]
theorem checked78 : verifies 85 9 4 12 0x103ec30e04731e042200 rows78 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows79 : List (Term 13) := [
  ⟨218978, .edgesLower, -59⟩,
  ⟨218978, .cut 0x6ff, -14⟩,
  ⟨145985, .cut 0xd7f, -14⟩,
  ⟨145985, .cut 0xc40, -14⟩,
  ⟨510949, .cut 0xc54, -21⟩,
  ⟨510949, .cut 0xd57, -21⟩,
  ⟨437956, .cut 0x22b, -18⟩,
  ⟨437956, .cut 0x417, -18⟩
]
theorem checked79 : verifies 85 9 4 12 0x105d15d5054c32944000 rows79 = true := by rw [← verifiesThirteen_eq]; decide +kernel

end Alpha12ExtraMaskChecks
