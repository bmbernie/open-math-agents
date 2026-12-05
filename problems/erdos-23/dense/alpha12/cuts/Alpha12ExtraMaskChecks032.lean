import IndependentCoreFastMasks

namespace Alpha12ExtraMaskChecks
open N5Reduction.IndependentCoreMask
set_option maxRecDepth 15000
set_option maxHeartbeats 0

def rows32 : List (Term 13) := [
  ⟨400000, .edgesLower, -59⟩,
  ⟨200000, .cut 0xcfd, -16⟩,
  ⟨800000, .cut 0x2ff, -19⟩,
  ⟨400000, .cut 0x1ff, -19⟩,
  ⟨600000, .cut 0xf1, -18⟩,
  ⟨600000, .cut 0xec, -20⟩
]
theorem checked32 : verifies 85 9 4 12 0x3b0789e29c6c0000094 rows32 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows33 : List (Term 13) := [
  ⟨2500000, .cut 0x7ff, -10⟩,
  ⟨1250000, .cut 0x709, -18⟩,
  ⟨1250000, .cut 0xf1, -18⟩
]
theorem checked33 : verifies 85 9 4 12 0x3c784864c2c20823310 rows33 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows34 : List (Term 13) := [
  ⟨384615, .cut 0x7ff, -10⟩,
  ⟨192308, .cut 0xbf3, -17⟩,
  ⟨192308, .cut 0xcfb, -17⟩,
  ⟨192308, .cut 0x852, -17⟩,
  ⟨192308, .cut 0x8a2, -17⟩,
  ⟨576923, .cut 0x709, -18⟩,
  ⟨576923, .cut 0xf1, -18⟩
]
theorem checked34 : verifies 85 9 4 12 0x3c78494452c20823310 rows34 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows35 : List (Term 13) := [
  ⟨370370, .cut 0xef7, -14⟩,
  ⟨370370, .cut 0x1ff, -20⟩,
  ⟨740741, .cut 0x1f0, -20⟩,
  ⟨370370, .cut 0xf7, -25⟩
]
theorem checked35 : verifies 85 9 4 12 0x3dcf81e0f0070000038 rows35 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows36 : List (Term 13) := [
  ⟨416667, .edgesLower, -59⟩,
  ⟨833333, .cut 0x3df, -19⟩,
  ⟨625000, .cut 0x624, -16⟩,
  ⟨1041667, .cut 0x1d8, -20⟩,
  ⟨208333, .cut 0x11b, -18⟩
]
theorem checked36 : verifies 85 9 4 12 0x46c8dbb0c3044926000 rows36 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows37 : List (Term 13) := [
  ⟨192308, .cut 0x7ff, -11⟩,
  ⟨192308, .cut 0x7f7, -14⟩,
  ⟨576923, .cut 0x17f, -25⟩,
  ⟨576923, .cut 0x178, -20⟩
]
theorem checked37 : verifies 85 9 4 12 0x4dca3af17880e000020 rows37 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows38 : List (Term 13) := [
  ⟨99010, .cut 0x340, -14⟩,
  ⟨717822, .cut 0xc40, -14⟩,
  ⟨198020, .cut 0x3ef, -18⟩,
  ⟨198020, .cut 0x350, -17⟩,
  ⟨420792, .cut 0x37b, -22⟩,
  ⟨470297, .cut 0x32a, -20⟩
]
theorem checked38 : verifies 85 9 4 12 0x58d956548584a064040 rows38 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows39 : List (Term 13) := [
  ⟨500000, .cut 0x3ff, -15⟩,
  ⟨750000, .cut 0x3df, -19⟩,
  ⟨250000, .cut 0x198, -16⟩,
  ⟨1125000, .cut 0x21b, -18⟩
]
theorem checked39 : verifies 85 9 4 12 0x62d0dc364464c886000 rows39 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows40 : List (Term 13) := [
  ⟨555556, .cut 0x1ff, -20⟩,
  ⟨277778, .cut 0xdf3, -16⟩,
  ⟨555556, .cut 0x1f0, -20⟩,
  ⟨555556, .cut 0x73, -18⟩
]
theorem checked40 : verifies 85 9 4 12 0x64c398e7f00c1841000 rows40 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows41 : List (Term 13) := [
  ⟨737023, .cut 0xbbf, -14⟩,
  ⟨37281, .cut 0x230, -12⟩,
  ⟨117580, .cut 0x7f5, -17⟩,
  ⟨329796, .cut 0xa09, -16⟩,
  ⟨189274, .cut 0x9fb, -17⟩,
  ⟨14339, .cut 0x1c2, -15⟩,
  ⟨516203, .cut 0x989, -20⟩,
  ⟨258102, .cut 0x474, -20⟩,
  ⟨243763, .cut 0x1b1, -19⟩
]
theorem checked41 : verifies 85 9 4 12 0x6c63a313c204084aa80 rows41 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows42 : List (Term 13) := [
  ⟨285566, .cut 0x640, -14⟩,
  ⟨98650, .cut 0x580, -13⟩,
  ⟨368640, .cut 0x3df, -19⟩,
  ⟨462098, .cut 0x258, -17⟩,
  ⟨306334, .cut 0x7dd, -17⟩,
  ⟨197300, .cut 0x5fb, -18⟩,
  ⟨441329, .cut 0x1d8, -20⟩
]
theorem checked42 : verifies 85 9 4 12 0x760ec03fa3040916000 rows42 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows43 : List (Term 13) := [
  ⟨507614, .cut 0x320, -14⟩,
  ⟨558376, .cut 0x3ef, -18⟩,
  ⟨609137, .cut 0x3f3, -21⟩,
  ⟨355330, .cut 0x3c1, -21⟩
]
theorem checked43 : verifies 85 9 4 12 0x785e0f820e0c2083880 rows43 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows44 : List (Term 13) := [
  ⟨144718, .cut 0xdef, -13⟩,
  ⟨434153, .cut 0x320, -14⟩,
  ⟨513748, .cut 0xc20, -14⟩,
  ⟨28944, .cut 0xff1, -14⟩,
  ⟨144718, .cut 0x3ef, -18⟩,
  ⟨455861, .cut 0x3f9, -21⟩,
  ⟨383502, .cut 0x3c8, -21⟩
]
theorem checked44 : verifies 85 9 4 12 0x785e479007062083840 rows44 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows45 : List (Term 13) := [
  ⟨840517, .cut 0x700, -14⟩,
  ⟨193966, .cut 0x5f7, -19⟩,
  ⟨452586, .cut 0x3f7, -19⟩,
  ⟨247845, .cut 0x7f9, -16⟩,
  ⟨129310, .cut 0x67, -16⟩,
  ⟨689655, .cut 0x1f0, -20⟩
]
theorem checked45 : verifies 85 9 4 12 0x7c0f80ce97061042200 rows45 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows46 : List (Term 13) := [
  ⟨370370, .cut 0x3ff, -15⟩,
  ⟨740741, .cut 0x3df, -19⟩,
  ⟨370370, .cut 0x2d0, -17⟩,
  ⟨185185, .cut 0x528, -16⟩,
  ⟨925926, .cut 0x217, -18⟩
]
theorem checked46 : verifies 85 9 4 12 0x85d0b9a728c45144000 rows46 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows47 : List (Term 13) := [
  ⟨1000000, .cut 0x3ff, -15⟩,
  ⟨750000, .cut 0x6df, -18⟩,
  ⟨500000, .cut 0x2d0, -17⟩,
  ⟨1500000, .cut 0x217, -18⟩
]
theorem checked47 : verifies 85 9 4 12 0x85d0bd8628d45144000 rows47 = true := by rw [← verifiesThirteen_eq]; decide +kernel

end Alpha12ExtraMaskChecks
