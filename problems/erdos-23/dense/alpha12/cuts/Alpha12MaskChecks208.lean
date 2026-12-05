import IndependentCoreMask

open N5Reduction.IndependentCoreMask
set_option maxRecDepth 15000
set_option maxHeartbeats 0

namespace Alpha12MaskChecks

def rows208 : List (Term 13) := [
  ⟨714286, .cut 0x6bf, -17⟩,
  ⟨1696429, .cut 0x680, -15⟩,
  ⟨1607143, .cut 0x7c7, -19⟩,
  ⟨267857, .cut 0x683, -23⟩
]
theorem checked208 : verifies 85 9 4 12 0x1a0d438f038077038000 rows208 = true := by decide +kernel

def rows209 : List (Term 13) := [
  ⟨888889, .cut 0x6bf, -17⟩,
  ⟨2222222, .cut 0x680, -14⟩,
  ⟨2000000, .cut 0x7c7, -19⟩,
  ⟨222222, .cut 0x687, -26⟩
]
theorem checked209 : verifies 85 9 4 12 0x1a1d438f038077038000 rows209 = true := by decide +kernel

def rows210 : List (Term 13) := [
  ⟨888889, .cut 0x940, -14⟩,
  ⟨2222222, .cut 0x97f, -17⟩,
  ⟨2000000, .cut 0x838, -17⟩,
  ⟨222222, .cut 0x978, -26⟩
]
theorem checked210 : verifies 85 9 4 12 0x25e1438f038077038000 rows210 = true := by decide +kernel

def rows211 : List (Term 13) := [
  ⟨869565, .cut 0x6bf, -17⟩,
  ⟨2173913, .cut 0x680, -14⟩,
  ⟨1739130, .cut 0x7c7, -19⟩,
  ⟨434783, .cut 0x787, -23⟩
]
theorem checked211 : verifies 85 9 4 12 0x1a1e438f038077038000 rows211 = true := by decide +kernel

def rows212 : List (Term 13) := [
  ⟨2040816, .degreeUpper 6, 4⟩,
  ⟨2040816, .degreeUpper 8, 4⟩,
  ⟨1836735, .cut 0x940, -14⟩,
  ⟨816327, .cut 0x97f, -17⟩,
  ⟨204082, .cut 0x838, -16⟩,
  ⟨612245, .cut 0x178, -21⟩
]
theorem checked212 : verifies 85 9 4 12 0x5e143af038077038000 rows212 = true := by decide +kernel

def rows213 : List (Term 13) := [
  ⟨1585366, .degreeUpper 7, 4⟩,
  ⟨1585366, .degreeUpper 9, 4⟩,
  ⟨487805, .cut 0x6bf, -17⟩,
  ⟨1463415, .cut 0x680, -14⟩,
  ⟨121951, .cut 0x407, -16⟩,
  ⟨365854, .cut 0x687, -26⟩
]
theorem checked213 : verifies 85 9 4 12 0x1a1d43af038077038000 rows213 = true := by decide +kernel

def rows214 : List (Term 13) := [
  ⟨540541, .cut 0x540, -14⟩,
  ⟨810811, .cut 0x57f, -17⟩,
  ⟨810811, .cut 0x178, -22⟩
]
theorem checked214 : verifies 85 9 4 12 0x5e09c10e78077038000 rows214 = true := by decide +kernel

def rows215 : List (Term 13) := [
  ⟨217391, .cut 0x540, -15⟩,
  ⟨434783, .cut 0x57f, -17⟩,
  ⟨652174, .cut 0x558, -23⟩
]
theorem checked215 : verifies 85 9 4 12 0x15609c10e78077038000 rows215 = true := by decide +kernel

def rows216 : List (Term 13) := [
  ⟨179104, .cut 0x8bf, -19⟩,
  ⟨179104, .cut 0x4bf, -19⟩,
  ⟨686567, .cut 0x37f, -17⟩,
  ⟨776119, .cut 0x87, -17⟩,
  ⟨626866, .cut 0x3b, -22⟩
]
theorem checked216 : verifies 85 9 4 12 0xec1d07287077038000 rows216 = true := by decide +kernel

def rows217 : List (Term 13) := [
  ⟨503356, .cut 0x8bf, -19⟩,
  ⟨939597, .cut 0x37f, -17⟩,
  ⟨302013, .cut 0x238, -16⟩,
  ⟨738255, .cut 0x87, -17⟩,
  ⟨503356, .cut 0x3d, -21⟩
]
theorem checked217 : verifies 85 9 4 12 0xf41d07287077038000 rows217 = true := by decide +kernel

def rows218 : List (Term 13) := [
  ⟨136986, .cut 0x340, -13⟩,
  ⟨958904, .cut 0xc80, -14⟩,
  ⟨776256, .cut 0xf78, -20⟩,
  ⟨273973, .cut 0xfc6, -18⟩,
  ⟨273973, .cut 0xfc5, -18⟩,
  ⟨456621, .cut 0xf40, -23⟩
]
theorem checked218 : verifies 85 9 4 12 0x3d001d07287077038000 rows218 = true := by decide +kernel

def rows219 : List (Term 13) := [
  ⟨559006, .cut 0x4bf, -19⟩,
  ⟨869565, .cut 0x37f, -17⟩,
  ⟨186335, .cut 0x238, -15⟩,
  ⟨869565, .cut 0x87, -17⟩,
  ⟨559006, .cut 0x3e, -21⟩
]
theorem checked219 : verifies 85 9 4 12 0xf81f07287077038000 rows219 = true := by decide +kernel

def rows220 : List (Term 13) := [
  ⟨588235, .cut 0x6bf, -17⟩,
  ⟨588235, .cut 0x580, -14⟩,
  ⟨588235, .cut 0x487, -22⟩
]
theorem checked220 : verifies 85 9 4 12 0x121c438f1340b7038000 rows220 = true := by decide +kernel

def rows221 : List (Term 13) := [
  ⟨833333, .cut 0xa40, -13⟩,
  ⟨833333, .cut 0x683, -23⟩
]
theorem checked221 : verifies 85 9 4 12 0x1a0c438f1340b7038000 rows221 = true := by decide +kernel

def rows222 : List (Term 13) := [
  ⟨81633, .cut 0x5bf, -16⟩,
  ⟨1000000, .cut 0x67f, -18⟩,
  ⟨224490, .cut 0x2ff, -19⟩,
  ⟨224490, .cut 0x605, -17⟩,
  ⟨408163, .cut 0x21c, -16⟩,
  ⟨81633, .cut 0xf8, -17⟩,
  ⟨632653, .cut 0x1f, -20⟩
]
theorem checked222 : verifies 85 9 4 12 0x7c0f9f1a21c0a10400 rows222 = true := by decide +kernel

def rows223 : List (Term 13) := [
  ⟨336842, .cut 0xd5f, -16⟩,
  ⟨336842, .cut 0xb3f, -16⟩,
  ⟨294737, .cut 0x1ff, -18⟩,
  ⟨526316, .cut 0x901, -13⟩,
  ⟨210526, .cut 0x807, -17⟩,
  ⟨526316, .cut 0x1d, -16⟩,
  ⟨294737, .cut 0xf8, -18⟩,
  ⟨357895, .cut 0x11b, -20⟩
]
theorem checked223 : verifies 85 9 4 12 0x46c7c03c1d640e10400 rows223 = true := by decide +kernel

end Alpha12MaskChecks
