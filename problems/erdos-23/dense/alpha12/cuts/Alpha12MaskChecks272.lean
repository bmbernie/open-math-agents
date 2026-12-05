import IndependentCoreMask

open N5Reduction.IndependentCoreMask
set_option maxRecDepth 15000
set_option maxHeartbeats 0

namespace Alpha12MaskChecks

def rows272 : List (Term 13) := [
  ⟨310421, .cut 0x3bf, -17⟩,
  ⟨798226, .cut 0x87f, -20⟩,
  ⟨354767, .cut 0xbfe, -13⟩,
  ⟨243902, .cut 0x306, -15⟩,
  ⟨931264, .cut 0x818, -14⟩,
  ⟨310421, .cut 0x59, -18⟩,
  ⟨221729, .cut 0x3e, -20⟩
]
theorem checked272 : verifies 85 9 4 12 0xf84387459593030400 rows272 = true := by decide +kernel

def rows273 : List (Term 13) := [
  ⟨276243, .cut 0x3bf, -17⟩,
  ⟨607735, .cut 0x47f, -20⟩,
  ⟨828729, .cut 0x7fe, -13⟩,
  ⟨165746, .cut 0x306, -15⟩,
  ⟨828729, .cut 0x418, -13⟩,
  ⟨276243, .cut 0x59, -17⟩,
  ⟨607735, .cut 0x3e, -20⟩
]
theorem checked273 : verifies 85 9 4 12 0xf81f10e59593030400 rows273 = true := by decide +kernel

def rows274 : List (Term 13) := [
  ⟨1180124, .cut 0x3bf, -17⟩,
  ⟨124224, .cut 0xc7f, -17⟩,
  ⟨621118, .cut 0x7fe, -13⟩,
  ⟨931677, .cut 0x306, -16⟩,
  ⟨621118, .cut 0x59, -16⟩,
  ⟨621118, .cut 0xa6, -15⟩,
  ⟨745342, .cut 0x3e, -19⟩
]
theorem checked274 : verifies 85 9 4 12 0xf85310e59593030400 rows274 = true := by decide +kernel

def rows275 : List (Term 13) := [
  ⟨608604, .cut 0x6bf, -17⟩,
  ⟨419727, .cut 0x17f, -20⟩,
  ⟨556139, .cut 0x606, -16⟩,
  ⟨524659, .cut 0x59, -17⟩,
  ⟨220357, .cut 0x158, -17⟩,
  ⟨115425, .cut 0x3e, -20⟩
]
theorem checked275 : verifies 85 9 4 12 0xf8172b059073230400 rows275 = true := by decide +kernel

def rows276 : List (Term 13) := [
  ⟨159889, .cut 0x3a0, -15⟩,
  ⟨651402, .cut 0x6bf, -17⟩,
  ⟨448085, .cut 0x97f, -17⟩,
  ⟨217134, .cut 0x7fe, -13⟩,
  ⟨588235, .cut 0x606, -16⟩,
  ⟨517173, .cut 0x59, -16⟩,
  ⟨459929, .cut 0x158, -16⟩,
  ⟨173707, .cut 0x3e, -19⟩
]
theorem checked276 : verifies 85 9 4 12 0xf8532b059073230400 rows276 = true := by decide +kernel

def rows277 : List (Term 13) := [
  ⟨400000, .cut 0x5a0, -14⟩,
  ⟨285714, .cut 0x5bf, -16⟩,
  ⟨114286, .cut 0x27f, -20⟩,
  ⟨1085714, .cut 0x59, -17⟩,
  ⟨514286, .cut 0x3e, -22⟩
]
theorem checked277 : verifies 85 9 4 12 0xf81f0b226193230400 rows277 = true := by decide +kernel

def rows278 : List (Term 13) := [
  ⟨653974, .cut 0x65f, -20⟩,
  ⟨256623, .cut 0x1bf, -19⟩,
  ⟨132450, .cut 0x601, -12⟩,
  ⟨198675, .cut 0x419, -17⟩,
  ⟨629139, .cut 0xa6, -17⟩,
  ⟨372517, .cut 0x1f, -23⟩
]
theorem checked278 : verifies 85 9 4 12 0x7c0f94c26193230400 rows278 = true := by decide +kernel

def rows279 : List (Term 13) := [
  ⟨891841, .cut 0x5bf, -17⟩,
  ⟨75901, .cut 0x27f, -20⟩,
  ⟨834915, .cut 0x426, -16⟩,
  ⟨379507, .cut 0x258, -17⟩,
  ⟨265655, .cut 0x3e, -22⟩
]
theorem checked279 : verifies 85 9 4 12 0xf81f4b026193230400 rows279 = true := by decide +kernel

def rows280 : List (Term 13) := [
  ⟨300353, .cut 0xb5f, -17⟩,
  ⟨170789, .cut 0x8bf, -19⟩,
  ⟨577150, .cut 0x37f, -17⟩,
  ⟨64782, .cut 0x806, -13⟩,
  ⟨524146, .cut 0x219, -16⟩,
  ⟨359246, .cut 0xa6, -17⟩,
  ⟨318021, .cut 0x1f, -21⟩
]
theorem checked280 : verifies 85 9 4 12 0x7c3c036a6263230400 rows280 = true := by decide +kernel

def rows281 : List (Term 13) := [
  ⟨77922, .cut 0x75f, -17⟩,
  ⟨1116883, .cut 0x37f, -17⟩,
  ⟨25974, .cut 0x701, -15⟩,
  ⟨129870, .cut 0xc06, -16⟩,
  ⟨519481, .cut 0x219, -16⟩,
  ⟨103896, .cut 0xa6, -16⟩,
  ⟨701299, .cut 0x59, -16⟩,
  ⟨233766, .cut 0x1f, -20⟩
]
theorem checked281 : verifies 85 9 4 12 0x7c2c8f0a6263230400 rows281 = true := by decide +kernel

def rows282 : List (Term 13) := [
  ⟨81301, .cut 0x5c0, -16⟩,
  ⟨813008, .cut 0x17f, -20⟩,
  ⟨243902, .cut 0x1a, -14⟩,
  ⟨1056911, .cut 0x7f8, -20⟩,
  ⟨81301, .cut 0x1b, -17⟩,
  ⟨162602, .cut 0x178, -22⟩
]
theorem checked282 : verifies 85 9 4 12 0x5e0bc0361c073430400 rows282 = true := by decide +kernel

def rows283 : List (Term 13) := [
  ⟨303738, .cut 0x9a0, -17⟩,
  ⟨105140, .cut 0x5bf, -17⟩,
  ⟨432243, .cut 0xd80, -17⟩,
  ⟨70093, .cut 0x9fe, -16⟩,
  ⟨186916, .cut 0x486, -16⟩,
  ⟨385514, .cut 0xfb6, -17⟩,
  ⟨274533, .cut 0xfe6, -16⟩,
  ⟨151869, .cut 0x1f, -19⟩,
  ⟨268692, .cut 0x1a6, -20⟩
]
theorem checked283 : verifies 85 9 4 12 0x6980f8f026199230400 rows283 = true := by decide +kernel

def rows284 : List (Term 13) := [
  ⟨172993, .cut 0xadf, -15⟩,
  ⟨171016, .cut 0x6bf, -17⟩,
  ⟨695927, .cut 0xe80, -17⟩,
  ⟨173982, .cut 0xa01, -13⟩,
  ⟨425069, .cut 0x486, -16⟩,
  ⟨674180, .cut 0xfa7, -17⟩,
  ⟨209569, .cut 0x3e, -19⟩,
  ⟨213523, .cut 0x287, -20⟩
]
theorem checked284 : verifies 85 9 4 12 0xa1c1f0b23807b030400 rows284 = true := by decide +kernel

def rows285 : List (Term 13) := [
  ⟨527523, .cut 0x6bf, -17⟩,
  ⟨275229, .cut 0x17f, -20⟩,
  ⟨321101, .cut 0x486, -15⟩,
  ⟨848624, .cut 0x78, -17⟩,
  ⟨435780, .cut 0x1f, -22⟩
]
theorem checked285 : verifies 85 9 4 12 0x7c0f8f03807b030400 rows285 = true := by decide +kernel

def rows286 : List (Term 13) := [
  ⟨241546, .cut 0x6df, -17⟩,
  ⟨652174, .cut 0x6bf, -17⟩,
  ⟨193237, .cut 0x17f, -20⟩,
  ⟨24155, .cut 0x58, -13⟩,
  ⟨700483, .cut 0x407, -16⟩,
  ⟨386473, .cut 0x138, -17⟩,
  ⟨241546, .cut 0x1f, -22⟩
]
theorem checked286 : verifies 85 9 4 12 0x7c0fa703807b030400 rows286 = true := by decide +kernel

def rows287 : List (Term 13) := [
  ⟨476190, .cut 0x780, -16⟩,
  ⟨952381, .cut 0x7ff, -10⟩,
  ⟨1190476, .cut 0x7f3, -18⟩,
  ⟨952381, .cut 0x193, -18⟩,
  ⟨952381, .cut 0x1f0, -18⟩
]
theorem checked287 : verifies 85 9 4 12 0x7c0c98d80f0c1818c00 rows287 = true := by decide +kernel

end Alpha12MaskChecks
