import IndependentCoreFastMasks

namespace Alpha12ExtraMaskChecks
open N5Reduction.IndependentCoreMask
set_option maxRecDepth 15000
set_option maxHeartbeats 0

def rows16 : List (Term 13) := [
  ⟨444444, .edgesLower, -59⟩,
  ⟨1111111, .cut 0x3df, -19⟩,
  ⟨444444, .cut 0x77b, -17⟩,
  ⟨444444, .cut 0x31a, -19⟩,
  ⟨888889, .cut 0x5b, -18⟩
]
theorem checked16 : verifies 85 9 4 12 0x16c2de34a4a48226000 rows16 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows17 : List (Term 13) := [
  ⟨341880, .edgesLower, -59⟩,
  ⟨854701, .cut 0x3df, -19⟩,
  ⟨427350, .cut 0x3fd, -18⟩,
  ⟨85470, .cut 0x622, -16⟩,
  ⟨427350, .cut 0x1d4, -19⟩,
  ⟨769231, .cut 0x5d, -18⟩
]
theorem checked17 : verifies 85 9 4 12 0x1742eba989224416000 rows17 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows18 : List (Term 13) := [
  ⟨285714, .edgesLower, -59⟩,
  ⟨1142857, .cut 0x3df, -19⟩,
  ⟨571429, .cut 0x319, -19⟩,
  ⟨428571, .cut 0x9b, -18⟩,
  ⟨428571, .cut 0x5d, -18⟩
]
theorem checked18 : verifies 85 9 4 12 0x1744de3264a28816000 rows18 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows19 : List (Term 13) := [
  ⟨303030, .edgesLower, -59⟩,
  ⟨151515, .cut 0x7e7, -18⟩,
  ⟨303030, .cut 0x1a4, -16⟩,
  ⟨833333, .cut 0x5f7, -18⟩,
  ⟨681818, .cut 0x3ef, -18⟩,
  ⟨1060606, .cut 0x67, -18⟩
]
theorem checked19 : verifies 85 9 4 12 0x19c33b83a2183082120 rows19 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows20 : List (Term 13) := [
  ⟨285714, .edgesLower, -59⟩,
  ⟨1142857, .cut 0x1ff, -20⟩,
  ⟨142857, .cut 0x1b2, -19⟩,
  ⟨142857, .cut 0x1d1, -19⟩,
  ⟨714286, .cut 0x73, -18⟩
]
theorem checked20 : verifies 85 9 4 12 0x1cc39ba3b20c1841000 rows20 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows21 : List (Term 13) := [
  ⟨370370, .edgesLower, -59⟩,
  ⟨925926, .cut 0x1ff, -20⟩,
  ⟨370370, .cut 0x60c, -16⟩,
  ⟨740741, .cut 0x1f0, -20⟩,
  ⟨370370, .cut 0x73, -18⟩
]
theorem checked21 : verifies 85 9 4 12 0x1cc39be1f00c1800012 rows21 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows22 : List (Term 13) := [
  ⟨625000, .cut 0x1ff, -20⟩,
  ⟨625000, .cut 0x1f0, -20⟩,
  ⟨416667, .cut 0x73, -18⟩,
  ⟨416667, .cut 0x75, -18⟩
]
theorem checked22 : verifies 85 9 4 12 0x1d439be1f00c140000c rows22 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows23 : List (Term 13) := [
  ⟨833333, .cut 0x1ff, -20⟩,
  ⟨416667, .cut 0x1f0, -20⟩,
  ⟨833333, .cut 0x75, -18⟩
]
theorem checked23 : verifies 85 9 4 12 0x1d43ab63f00a1410020 rows23 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows24 : List (Term 13) := [
  ⟨454545, .cut 0x1ff, -20⟩,
  ⟨454545, .cut 0x609, -16⟩,
  ⟨454545, .cut 0x606, -16⟩,
  ⟨681818, .cut 0x1f0, -20⟩
]
theorem checked24 : verifies 85 9 4 12 0x1d83cbe1f0061200021 rows24 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows25 : List (Term 13) := [
  ⟨833333, .cut 0x1ff, -20⟩,
  ⟨416667, .cut 0x1f0, -20⟩,
  ⟨416667, .cut 0x79, -18⟩,
  ⟨416667, .cut 0x76, -18⟩
]
theorem checked25 : verifies 85 9 4 12 0x1d83cbe1f00a0a00021 rows25 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows26 : List (Term 13) := [
  ⟨62370, .edgesLower, -59⟩,
  ⟨561331, .cut 0x1ff, -20⟩,
  ⟨83160, .cut 0x606, -16⟩,
  ⟨249480, .cut 0x1f0, -20⟩,
  ⟨353430, .cut 0x75, -18⟩,
  ⟨270270, .cut 0x79, -18⟩
]
theorem checked26 : verifies 85 9 4 12 0x1e43ab63f00a0c10020 rows26 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows27 : List (Term 13) := [
  ⟨714286, .cut 0x1ff, -20⟩,
  ⟨714286, .cut 0x7c, -18⟩
]
theorem checked27 : verifies 85 9 4 12 0x1f03e371b4030618000 rows27 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows28 : List (Term 13) := [
  ⟨219780, .edgesLower, -59⟩,
  ⟨274725, .cut 0x3fd, -18⟩,
  ⟨329670, .cut 0xcfd, -16⟩,
  ⟨274725, .cut 0x2ff, -19⟩,
  ⟨274725, .cut 0x1ff, -19⟩,
  ⟨494505, .cut 0xe5, -18⟩,
  ⟨549451, .cut 0x7c, -20⟩
]
theorem checked28 : verifies 85 9 4 12 0x1f0729cad8b80000094 rows28 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows29 : List (Term 13) := [
  ⟨68966, .cut 0x9fd, -17⟩,
  ⟨172414, .cut 0x2ff, -18⟩,
  ⟨637931, .cut 0x97f, -17⟩,
  ⟨396552, .cut 0x862, -17⟩,
  ⟨206897, .cut 0x864, -17⟩,
  ⟨172414, .cut 0x299, -18⟩,
  ⟨586207, .cut 0x7c, -20⟩
]
theorem checked29 : verifies 85 9 4 12 0x1f14c878645ac400005 rows29 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows30 : List (Term 13) := [
  ⟨1111111, .cut 0x3fd, -17⟩,
  ⟨2222222, .cut 0xc7f, -18⟩,
  ⟨2222222, .cut 0x870, -16⟩,
  ⟨555556, .cut 0x18c, -16⟩
]
theorem checked30 : verifies 85 9 4 12 0x1f4c641a7070e000015 rows30 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows31 : List (Term 13) := [
  ⟨238095, .cut 0x3c0, -16⟩,
  ⟨833333, .cut 0xcc0, -18⟩,
  ⟨1190476, .cut 0xc18, -18⟩,
  ⟨238095, .cut 0x127, -17⟩
]
theorem checked31 : verifies 85 9 4 12 0x31c93e4c191871c0000 rows31 = true := by rw [← verifiesThirteen_eq]; decide +kernel

end Alpha12ExtraMaskChecks
