import IndependentCoreMask

open N5Reduction.IndependentCoreMask
set_option maxRecDepth 15000
set_option maxHeartbeats 0

namespace Alpha12MaskChecks

def rows16 : List (Term 13) := [
  ⟨39216, .cut 0x17f, -22⟩,
  ⟨784314, .cut 0x6ff, -15⟩,
  ⟨313725, .cut 0x9ff, -14⟩,
  ⟨823529, .cut 0x47, -17⟩,
  ⟨862745, .cut 0x7b, -22⟩
]
theorem checked16 : verifies 85 9 4 12 0x1ec1f08e47390e00000 rows16 = true := by decide +kernel

def rows17 : List (Term 13) := [
  ⟨919540, .cut 0x6ff, -15⟩,
  ⟨86207, .cut 0x9ff, -14⟩,
  ⟨459770, .cut 0x7, -14⟩,
  ⟨229885, .cut 0x47, -17⟩,
  ⟨948276, .cut 0x7e, -22⟩
]
theorem checked17 : verifies 85 9 4 12 0x1f81f08e47390e00000 rows17 = true := by decide +kernel

def rows18 : List (Term 13) := [
  ⟨967742, .cut 0x97f, -18⟩,
  ⟨322581, .cut 0x6ff, -15⟩,
  ⟨967742, .cut 0x1ff, -19⟩,
  ⟨1612903, .cut 0x47, -17⟩
]
theorem checked18 : verifies 85 9 4 12 0x1fc3c08e47390e00000 rows18 = true := by decide +kernel

def rows19 : List (Term 13) := [
  ⟨666667, .degreeUpper 11, 4⟩,
  ⟨2000000, .cut 0x1ff, -19⟩,
  ⟨1333333, .cut 0x47, -17⟩
]
theorem checked19 : verifies 85 9 4 12 0x1f83c88e47390e00000 rows19 = true := by decide +kernel

def rows20 : List (Term 13) := [
  ⟨1578947, .degreeUpper 11, 4⟩,
  ⟨526316, .cut 0x17f, -22⟩,
  ⟨526316, .cut 0x97f, -17⟩,
  ⟨1052632, .cut 0x6ff, -15⟩,
  ⟨1052632, .cut 0xf, -17⟩
]
theorem checked20 : verifies 85 9 4 12 0x1dc3c81e0f780e00000 rows20 = true := by decide +kernel

def rows21 : List (Term 13) := [
  ⟨267857, .cut 0xff, -23⟩,
  ⟨1696429, .cut 0x6ff, -15⟩,
  ⟨714286, .cut 0xf, -17⟩,
  ⟨1607143, .cut 0x79, -19⟩
]
theorem checked21 : verifies 85 9 4 12 0x1ec3c81e0f780e00000 rows21 = true := by decide +kernel

def rows22 : List (Term 13) := [
  ⟨1666667, .degreeUpper 11, 4⟩,
  ⟨733333, .cut 0x97f, -17⟩,
  ⟨400000, .cut 0xff, -23⟩,
  ⟨933333, .cut 0x6ff, -15⟩,
  ⟨1000000, .cut 0xf, -17⟩
]
theorem checked22 : verifies 85 9 4 12 0x1f83c81e0f780e00000 rows22 = true := by decide +kernel

def rows23 : List (Term 13) := [
  ⟨1525424, .cut 0x37f, -18⟩,
  ⟨254237, .cut 0xff, -23⟩,
  ⟨593220, .cut 0xcff, -15⟩,
  ⟨1694915, .cut 0xf, -17⟩
]
theorem checked23 : verifies 85 9 4 12 0x1fc0781e78780e00000 rows23 = true := by decide +kernel

def rows24 : List (Term 13) := [
  ⟨660377, .cut 0xb7f, -14⟩,
  ⟨566038, .cut 0x4ff, -19⟩,
  ⟨943396, .cut 0xf8, -20⟩,
  ⟨566038, .cut 0x77, -21⟩
]
theorem checked24 : verifies 85 9 4 12 0x1dc7c01e78780e00000 rows24 = true := by decide +kernel

def rows25 : List (Term 13) := [
  ⟨1739130, .cut 0xc80, -14⟩,
  ⟨869565, .cut 0x8ff, -18⟩,
  ⟨869565, .cut 0x1f, -17⟩,
  ⟨434783, .cut 0x67, -17⟩,
  ⟨1304348, .cut 0xf8, -20⟩
]
theorem checked25 : verifies 85 9 4 12 0x3e03383e78780e00000 rows25 = true := by decide +kernel

def rows26 : List (Term 13) := [
  ⟨625000, .cut 0x77f, -14⟩,
  ⟨312500, .cut 0xff, -23⟩,
  ⟨1250000, .cut 0x8ff, -19⟩,
  ⟨1562500, .cut 0x78, -17⟩
]
theorem checked26 : verifies 85 9 4 12 0x1fc078f078780e00000 rows26 = true := by decide +kernel

def rows27 : List (Term 13) := [
  ⟨714286, .cut 0x77f, -14⟩,
  ⟨357143, .cut 0xff, -23⟩,
  ⟨1428571, .cut 0x8ff, -18⟩,
  ⟨1785714, .cut 0x78, -17⟩
]
theorem checked27 : verifies 85 9 4 12 0xfc0f8f078780e00000 rows27 = true := by decide +kernel

def rows28 : List (Term 13) := [
  ⟨714286, .cut 0x77f, -14⟩,
  ⟨357143, .cut 0xff, -23⟩,
  ⟨1428571, .cut 0x8ff, -18⟩,
  ⟨1785714, .cut 0x78, -17⟩
]
theorem checked28 : verifies 85 9 4 12 0x1bc0f8f078780e00000 rows28 = true := by decide +kernel

def rows29 : List (Term 13) := [
  ⟨606061, .cut 0x77f, -14⟩,
  ⟨303030, .cut 0xff, -23⟩,
  ⟨1212121, .cut 0x8ff, -18⟩,
  ⟨1515152, .cut 0x78, -18⟩
]
theorem checked29 : verifies 85 9 4 12 0x1ec0f8f078780e00000 rows29 = true := by decide +kernel

def rows30 : List (Term 13) := [
  ⟨714286, .cut 0x77f, -14⟩,
  ⟨357143, .cut 0xff, -23⟩,
  ⟨1428571, .cut 0x8ff, -18⟩,
  ⟨1785714, .cut 0x78, -17⟩
]
theorem checked30 : verifies 85 9 4 12 0x1fc0f8f078780e00000 rows30 = true := by decide +kernel

def rows31 : List (Term 13) := [
  ⟨877193, .cut 0x17f, -23⟩,
  ⟨175439, .cut 0x6ff, -15⟩,
  ⟨350877, .cut 0x7ff, -11⟩,
  ⟨701754, .cut 0x107, -17⟩,
  ⟨175439, .cut 0xf, -17⟩
]
theorem checked31 : verifies 85 9 4 12 0x1dc3c81e0fb80e00000 rows31 = true := by decide +kernel

end Alpha12MaskChecks
