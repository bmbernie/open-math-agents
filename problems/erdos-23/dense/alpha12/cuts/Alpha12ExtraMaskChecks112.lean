import IndependentCoreFastMasks

namespace Alpha12ExtraMaskChecks
open N5Reduction.IndependentCoreMask
set_option maxRecDepth 15000
set_option maxHeartbeats 0

def rows112 : List (Term 13) := [
  ⟨736842, .cut 0x5bf, -18⟩,
  ⟨578947, .cut 0x5c0, -17⟩,
  ⟨157895, .cut 0x3c, -15⟩,
  ⟨473684, .cut 0x5cf, -22⟩,
  ⟨315789, .cut 0x48b, -19⟩,
  ⟨315789, .cut 0x50b, -19⟩
]
theorem checked112 : verifies 85 9 4 12 0x142e45c600b3469e0000 rows112 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows113 : List (Term 13) := [
  ⟨802239, .cut 0x5bf, -18⟩,
  ⟨503731, .cut 0x5c0, -17⟩,
  ⟨130597, .cut 0x3c, -15⟩,
  ⟨18657, .cut 0x832, -16⟩,
  ⟨186567, .cut 0xfcd, -16⟩,
  ⟨205224, .cut 0x40b, -15⟩,
  ⟨279851, .cut 0x5cf, -22⟩,
  ⟨167910, .cut 0x50d, -19⟩
]
theorem checked113 : verifies 85 9 4 12 0x143646c600b3265e0000 rows113 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows114 : List (Term 13) := [
  ⟨769231, .cut 0x600, -10⟩,
  ⟨769231, .cut 0x73f, -18⟩,
  ⟨769231, .cut 0x538, -21⟩
]
theorem checked114 : verifies 85 9 4 12 0x14e19c10e470671c0000 rows114 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows115 : List (Term 13) := [
  ⟨792079, .cut 0x700, -15⟩,
  ⟨841584, .cut 0x76f, -17⟩,
  ⟨297030, .cut 0x7f8, -19⟩,
  ⟨742574, .cut 0x568, -21⟩
]
theorem checked115 : verifies 85 9 4 12 0x15a1b410e8707c084200 rows115 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows116 : List (Term 13) := [
  ⟨512821, .cut 0x680, -14⟩,
  ⟨256410, .cut 0x76f, -17⟩,
  ⟨256410, .cut 0x164, -16⟩,
  ⟨598291, .cut 0x698, -20⟩,
  ⟨427350, .cut 0x6bb, -22⟩,
  ⟨341880, .cut 0x623, -20⟩
]
theorem checked116 : verifies 85 9 4 12 0x188f11a894498c844050 rows116 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows117 : List (Term 13) := [
  ⟨714286, .cut 0x600, -10⟩,
  ⟨1428571, .cut 0x7e7, -18⟩,
  ⟨1428571, .cut 0x73e, -20⟩
]
theorem checked117 : verifies 85 9 4 12 0x189b13182c11e30c6000 rows117 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows118 : List (Term 13) := [
  ⟨149254, .cut 0x7fe, -13⟩,
  ⟨746269, .cut 0x690, -17⟩,
  ⟨746269, .cut 0x168, -16⟩,
  ⟨522388, .cut 0x691, -20⟩,
  ⟨223881, .cut 0x6b7, -22⟩,
  ⟨373134, .cut 0x626, -20⟩
]
theorem checked118 : verifies 85 9 4 12 0x189b132914891d084003 rows118 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows119 : List (Term 13) := [
  ⟨274510, .cut 0x7fe, -13⟩,
  ⟨58824, .cut 0x601, -13⟩,
  ⟨490196, .cut 0x76f, -17⟩,
  ⟨392157, .cut 0x168, -16⟩,
  ⟨411765, .cut 0x691, -20⟩,
  ⟨196078, .cut 0x6bb, -22⟩,
  ⟨313725, .cut 0x62a, -20⟩
]
theorem checked119 : verifies 85 9 4 12 0x18ab152894491d084003 rows119 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows120 : List (Term 13) := [
  ⟨928382, .cut 0x7bf, -15⟩,
  ⟨265252, .cut 0x640, -14⟩,
  ⟨159151, .cut 0xe3f, -18⟩,
  ⟨265252, .cut 0x624, -17⟩,
  ⟨503979, .cut 0x677, -22⟩,
  ⟨318302, .cut 0x633, -23⟩
]
theorem checked120 : verifies 85 9 4 12 0x18cf09b11882449d0100 rows120 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows121 : List (Term 13) := [
  ⟨147059, .cut 0x7f7, -13⟩,
  ⟨220588, .cut 0x680, -14⟩,
  ⟨73529, .cut 0x160, -13⟩,
  ⟨220588, .cut 0x76f, -17⟩,
  ⟨882353, .cut 0x698, -20⟩,
  ⟨294118, .cut 0x6db, -22⟩,
  ⟨661765, .cut 0x643, -20⟩
]
theorem checked121 : verifies 85 9 4 12 0x190f21a4924988c86008 rows121 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows122 : List (Term 13) := [
  ⟨563380, .cut 0x700, -15⟩,
  ⟨845070, .cut 0x6ff, -15⟩,
  ⟨140845, .cut 0x690, -17⟩,
  ⟨281690, .cut 0x7d6, -20⟩,
  ⟨563380, .cut 0x646, -20⟩
]
theorem checked122 : verifies 85 9 4 12 0x191b230522997d084000 rows122 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows123 : List (Term 13) := [
  ⟨833333, .cut 0x76f, -17⟩,
  ⟨416667, .cut 0x698, -20⟩,
  ⟨416667, .cut 0x6de, -22⟩,
  ⟨416667, .cut 0x646, -20⟩
]
theorem checked123 : verifies 85 9 4 12 0x191b2324321988c86008 rows123 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows124 : List (Term 13) := [
  ⟨535714, .cut 0x1c0, -14⟩,
  ⟨1071429, .cut 0x7db, -17⟩,
  ⟨357143, .cut 0x65f, -24⟩,
  ⟨714286, .cut 0x64a, -20⟩
]
theorem checked124 : verifies 85 9 4 12 0x192b25341a0152b20a00 rows124 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows125 : List (Term 13) := [
  ⟨898204, .cut 0x6ff, -14⟩,
  ⟨199601, .cut 0x700, -14⟩,
  ⟨139721, .cut 0x1e0, -16⟩,
  ⟨299401, .cut 0x7e7, -18⟩,
  ⟨239521, .cut 0x618, -18⟩,
  ⟨818363, .cut 0x662, -21⟩
]
theorem checked125 : verifies 85 9 4 12 0x198b3110a851e30c6000 rows125 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows126 : List (Term 13) := [
  ⟨500000, .cut 0x700, -14⟩,
  ⟨750000, .cut 0x777, -18⟩,
  ⟨750000, .cut 0x670, -22⟩
]
theorem checked126 : verifies 85 9 4 12 0x19c2b800e870ee042200 rows126 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows127 : List (Term 13) := [
  ⟨791100, .cut 0xf0, -16⟩,
  ⟨828183, .cut 0x7f3, -17⟩,
  ⟨37083, .cut 0x7f5, -17⟩,
  ⟨482077, .cut 0x60a, -17⟩,
  ⟨86527, .cut 0x67e, -20⟩,
  ⟨370828, .cut 0x670, -22⟩
]
theorem checked127 : verifies 85 9 4 12 0x19c33830381061453300 rows127 = true := by rw [← verifiesThirteen_eq]; decide +kernel

end Alpha12ExtraMaskChecks
