import IndependentCoreMask

open N5Reduction.IndependentCoreMask
set_option maxRecDepth 15000
set_option maxHeartbeats 0

namespace Alpha12MaskChecks

def rows192 : List (Term 13) := [
  ⟨714286, .cut 0x4c0, -15⟩,
  ⟨714286, .cut 0x4f0, -23⟩
]
theorem checked192 : verifies 85 9 4 12 0x13c05a21c78311638000 rows192 = true := by decide +kernel

def rows193 : List (Term 13) := [
  ⟨869565, .cut 0x6c0, -18⟩,
  ⟨434783, .cut 0x36, -15⟩,
  ⟨869565, .cut 0x2f0, -22⟩
]
theorem checked193 : verifies 85 9 4 12 0xbc03c06d0e311638000 rows193 = true := by decide +kernel

def rows194 : List (Term 13) := [
  ⟨1914894, .cut 0x540, -14⟩,
  ⟨638298, .cut 0x17f, -20⟩,
  ⟨1595745, .cut 0x7f8, -19⟩,
  ⟨106383, .cut 0x38, -13⟩
]
theorem checked194 : verifies 85 9 4 12 0x5e0bc01e38077038000 rows194 = true := by decide +kernel

def rows195 : List (Term 13) := [
  ⟨2105263, .cut 0xabf, -17⟩,
  ⟨789474, .cut 0xe80, -17⟩,
  ⟨1842105, .cut 0x807, -17⟩,
  ⟨263158, .cut 0x287, -20⟩
]
theorem checked195 : verifies 85 9 4 12 0xa1cbc01e38077038000 rows195 = true := by decide +kernel

def rows196 : List (Term 13) := [
  ⟨897436, .cut 0xd40, -18⟩,
  ⟨512821, .cut 0x680, -13⟩,
  ⟨1153846, .cut 0xff0, -20⟩,
  ⟨512821, .cut 0x287, -20⟩
]
theorem checked196 : verifies 85 9 4 12 0x15c14381e38077038000 rows196 = true := by decide +kernel

def rows197 : List (Term 13) := [
  ⟨1153846, .cut 0x540, -14⟩,
  ⟨769231, .cut 0x17f, -20⟩,
  ⟨1538462, .cut 0x1b, -16⟩,
  ⟨769231, .cut 0x178, -24⟩
]
theorem checked197 : verifies 85 9 4 12 0x5e0bc03638077038000 rows197 = true := by decide +kernel

def rows198 : List (Term 13) := [
  ⟨1222222, .cut 0xabf, -17⟩,
  ⟨2444444, .cut 0xe80, -17⟩,
  ⟨166667, .cut 0x807, -16⟩,
  ⟨2166667, .cut 0xfc7, -16⟩,
  ⟨333333, .cut 0x287, -19⟩
]
theorem checked198 : verifies 85 9 4 12 0xa1cbc03638077038000 rows198 = true := by decide +kernel

def rows199 : List (Term 13) := [
  ⟨1363636, .cut 0x6bf, -17⟩,
  ⟨1363636, .cut 0x407, -16⟩,
  ⟨454545, .cut 0x78, -17⟩,
  ⟨909091, .cut 0x3f, -25⟩
]
theorem checked199 : verifies 85 9 4 12 0xfc078f038077038000 rows199 = true := by decide +kernel

def rows200 : List (Term 13) := [
  ⟨769231, .cut 0x6bf, -17⟩,
  ⟨494505, .cut 0x17f, -20⟩,
  ⟨164835, .cut 0x407, -16⟩,
  ⟨769231, .cut 0x78, -17⟩,
  ⟨494505, .cut 0x1f, -22⟩
]
theorem checked200 : verifies 85 9 4 12 0x7c0f8f038077038000 rows200 = true := by decide +kernel

def rows201 : List (Term 13) := [
  ⟨5000000, .degreeUpper 9, 5⟩,
  ⟨1250000, .cut 0x6bf, -17⟩,
  ⟨1875000, .cut 0x680, -14⟩,
  ⟨1250000, .cut 0x687, -26⟩
]
theorem checked201 : verifies 85 9 4 12 0x1a1c438f038077038000 rows201 = true := by decide +kernel

def rows202 : List (Term 13) := [
  ⟨869565, .cut 0xebf, -14⟩,
  ⟨2173913, .cut 0xe80, -17⟩,
  ⟨1739130, .cut 0xfc7, -17⟩,
  ⟨434783, .cut 0xf87, -22⟩
]
theorem checked202 : verifies 85 9 4 12 0x1a1cbc0f038077038000 rows202 = true := by decide +kernel

def rows203 : List (Term 13) := [
  ⟨1388889, .cut 0x6bf, -17⟩,
  ⟨277778, .cut 0x97f, -17⟩,
  ⟨1875000, .cut 0x287, -20⟩,
  ⟨1458333, .cut 0x1f, -20⟩
]
theorem checked203 : verifies 85 9 4 12 0x7d438f038077038000 rows203 = true := by decide +kernel

def rows204 : List (Term 13) := [
  ⟨916230, .cut 0x6bf, -17⟩,
  ⟨1989529, .cut 0x97f, -17⟩,
  ⟨1753927, .cut 0x838, -17⟩,
  ⟨418848, .cut 0x287, -19⟩,
  ⟨130890, .cut 0x3b, -20⟩
]
theorem checked204 : verifies 85 9 4 12 0xed438f038077038000 rows204 = true := by decide +kernel

def rows205 : List (Term 13) := [
  ⟨1000000, .cut 0x940, -14⟩,
  ⟨2666667, .cut 0x97f, -17⟩,
  ⟨2333333, .cut 0x838, -17⟩,
  ⟨333333, .cut 0x178, -21⟩
]
theorem checked205 : verifies 85 9 4 12 0x5e1438f038077038000 rows205 = true := by decide +kernel

def rows206 : List (Term 13) := [
  ⟨1333333, .cut 0x6bf, -17⟩,
  ⟨2333333, .cut 0x680, -14⟩,
  ⟨333333, .cut 0x407, -16⟩,
  ⟨2000000, .cut 0x7c7, -19⟩,
  ⟨333333, .cut 0x287, -22⟩
]
theorem checked206 : verifies 85 9 4 12 0xa1d438f038077038000 rows206 = true := by decide +kernel

def rows207 : List (Term 13) := [
  ⟨2173913, .cut 0x6bf, -17⟩,
  ⟨869565, .cut 0x680, -14⟩,
  ⟨1739130, .cut 0x407, -17⟩,
  ⟨434783, .cut 0x487, -22⟩
]
theorem checked207 : verifies 85 9 4 12 0x121d438f038077038000 rows207 = true := by decide +kernel

end Alpha12MaskChecks
