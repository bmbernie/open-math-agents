import IndependentCoreMask

open N5Reduction.IndependentCoreMask
set_option maxRecDepth 15000
set_option maxHeartbeats 0

namespace Alpha12MaskChecks

def rows48 : List (Term 13) := [
  ⟨833333, .cut 0xd7f, -14⟩,
  ⟨666667, .cut 0x2ff, -20⟩,
  ⟨166667, .cut 0xffe, -10⟩,
  ⟨666667, .cut 0xc06, -16⟩,
  ⟨500000, .cut 0x238, -16⟩,
  ⟨500000, .cut 0xb9, -20⟩,
  ⟨333333, .cut 0x7e, -20⟩
]
theorem checked48 : verifies 85 9 4 12 0x1f85c97307380c08000 rows48 = true := by decide +kernel

def rows49 : List (Term 13) := [
  ⟨714286, .cut 0xd7f, -14⟩,
  ⟨1428571, .cut 0x2ff, -20⟩,
  ⟨1428571, .cut 0x238, -16⟩
]
theorem checked49 : verifies 85 9 4 12 0xfc7c1f107380c08000 rows49 = true := by decide +kernel

def rows50 : List (Term 13) := [
  ⟨265487, .edgesLower, -59⟩,
  ⟨685841, .cut 0xebf, -14⟩,
  ⟨575221, .cut 0x97f, -17⟩,
  ⟨464602, .cut 0xff, -23⟩,
  ⟨66372, .cut 0xe01, -16⟩,
  ⟨464602, .cut 0x806, -13⟩,
  ⟨619469, .cut 0x4e, -17⟩
]
theorem checked50 : verifies 85 9 4 12 0xfc7c09c4e390c08000 rows50 = true := by decide +kernel

def rows51 : List (Term 13) := [
  ⟨425532, .cut 0x6ff, -15⟩,
  ⟨425532, .cut 0x7fe, -15⟩,
  ⟨425532, .cut 0x106, -14⟩,
  ⟨70922, .cut 0x27, -17⟩,
  ⟨709220, .cut 0x7e, -22⟩
]
theorem checked51 : verifies 85 9 4 12 0x1f82f04e27990c08000 rows51 = true := by decide +kernel

def rows52 : List (Term 13) := [
  ⟨49917, .edgesLower, -59⟩,
  ⟨266223, .cut 0x17f, -22⟩,
  ⟨33278, .cut 0x8ff, -18⟩,
  ⟨499168, .cut 0x6ff, -15⟩,
  ⟨465890, .cut 0x106, -14⟩,
  ⟨249584, .cut 0xf, -17⟩,
  ⟨282862, .cut 0x7e, -23⟩
]
theorem checked52 : verifies 85 9 4 12 0x1f83b01e0fb80c08000 rows52 = true := by decide +kernel

def rows53 : List (Term 13) := [
  ⟨370370, .cut 0x17f, -22⟩,
  ⟨740741, .cut 0x97f, -17⟩,
  ⟨1111111, .cut 0x6ff, -15⟩,
  ⟨1481481, .cut 0xf, -17⟩,
  ⟨740741, .cut 0x7a, -19⟩
]
theorem checked53 : verifies 85 9 4 12 0x1f83d01e0fb80c08000 rows53 = true := by decide +kernel

def rows54 : List (Term 13) := [
  ⟨714286, .cut 0x77f, -14⟩,
  ⟨1428571, .cut 0x8ff, -18⟩,
  ⟨1428571, .cut 0x39, -18⟩
]
theorem checked54 : verifies 85 9 4 12 0xfc2f07239b80c08000 rows54 = true := by decide +kernel

def rows55 : List (Term 13) := [
  ⟨1083333, .cut 0x77f, -14⟩,
  ⟨916667, .cut 0x8ff, -18⟩,
  ⟨416667, .cut 0xb8, -17⟩,
  ⟨1000000, .cut 0x39, -17⟩,
  ⟨750000, .cut 0x5e, -19⟩
]
theorem checked55 : verifies 85 9 4 12 0x1f82f07239b80c08000 rows55 = true := by decide +kernel

def rows56 : List (Term 13) := [
  ⟨434783, .cut 0xe7f, -14⟩,
  ⟨1086957, .cut 0x1ff, -19⟩,
  ⟨652174, .cut 0x78, -15⟩,
  ⟨1086957, .cut 0x1b8, -20⟩,
  ⟨652174, .cut 0x3f, -22⟩
]
theorem checked56 : verifies 85 9 4 12 0xfcdc0f078070e08000 rows56 = true := by decide +kernel

def rows57 : List (Term 13) := [
  ⟨714286, .cut 0x1c0, -14⟩,
  ⟨1785714, .cut 0x1ff, -19⟩,
  ⟨1607143, .cut 0x78, -16⟩,
  ⟨178571, .cut 0x1f8, -26⟩
]
theorem checked57 : verifies 85 9 4 12 0x7e0dc0f078070e08000 rows57 = true := by decide +kernel

def rows58 : List (Term 13) := [
  ⟨1525424, .cut 0xc7f, -17⟩,
  ⟨254237, .cut 0xff, -22⟩,
  ⟨593220, .cut 0x3fe, -18⟩,
  ⟨1694915, .cut 0xf, -17⟩
]
theorem checked58 : verifies 85 9 4 12 0x1f83c0f00f0f0e08000 rows58 = true := by decide +kernel

def rows59 : List (Term 13) := [
  ⟨552147, .cut 0xe3f, -16⟩,
  ⟨134969, .cut 0x57f, -18⟩,
  ⟨245399, .cut 0x8ff, -18⟩,
  ⟨625767, .cut 0xc01, -14⟩,
  ⟨136503, .cut 0x407, -17⟩,
  ⟨274540, .cut 0x819, -17⟩,
  ⟨99693, .cut 0xf8, -17⟩,
  ⟨16871, .cut 0x166, -17⟩,
  ⟨386503, .cut 0x1f, -20⟩
]
theorem checked59 : verifies 85 9 4 12 0x7cb31f01e190e08000 rows59 = true := by decide +kernel

def rows60 : List (Term 13) := [
  ⟨44248, .edgesLower, -59⟩,
  ⟨88496, .cut 0x17f, -22⟩,
  ⟨309735, .cut 0x6ff, -15⟩,
  ⟨265487, .cut 0x9ff, -14⟩,
  ⟨265487, .cut 0x7fe, -15⟩,
  ⟨707965, .cut 0x27, -17⟩,
  ⟨442478, .cut 0x7e, -22⟩
]
theorem checked60 : verifies 85 9 4 12 0x1f82f24c27190e08000 rows60 = true := by decide +kernel

def rows61 : List (Term 13) := [
  ⟨483871, .cut 0xff, -22⟩,
  ⟨483871, .cut 0x8ff, -18⟩,
  ⟨645161, .cut 0x7fe, -14⟩,
  ⟨806452, .cut 0x39, -17⟩,
  ⟨161290, .cut 0xb8, -17⟩
]
theorem checked61 : verifies 85 9 4 12 0x1f82717039390e08000 rows61 = true := by decide +kernel

def rows62 : List (Term 13) := [
  ⟨174672, .cut 0x3c0, -17⟩,
  ⟨480349, .cut 0x77f, -14⟩,
  ⟨262009, .cut 0xf00, -19⟩,
  ⟨567686, .cut 0x7fe, -14⟩,
  ⟨349345, .cut 0xfc6, -20⟩,
  ⟨349345, .cut 0x5e, -17⟩,
  ⟨393013, .cut 0x346, -19⟩
]
theorem checked62 : verifies 85 9 4 12 0xd182f17039390e08000 rows62 = true := by decide +kernel

def rows63 : List (Term 13) := [
  ⟨555556, .cut 0xe7f, -14⟩,
  ⟨555556, .cut 0x1ff, -19⟩,
  ⟨555556, .cut 0x39, -16⟩,
  ⟨555556, .cut 0x1b8, -20⟩,
  ⟨555556, .cut 0x7e, -21⟩
]
theorem checked63 : verifies 85 9 4 12 0x1f8dc07239460e08000 rows63 = true := by decide +kernel

end Alpha12MaskChecks
