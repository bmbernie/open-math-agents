import IndependentCoreMask

open N5Reduction.IndependentCoreMask
set_option maxRecDepth 15000
set_option maxHeartbeats 0

namespace Alpha12MaskChecks

def rows288 : List (Term 13) := [
  ⟨189125, .cut 0xa60, -17⟩,
  ⟨94563, .cut 0x87f, -19⟩,
  ⟨1040189, .cut 0x3ff, -14⟩,
  ⟨354610, .cut 0xbfc, -17⟩,
  ⟨425532, .cut 0x80c, -14⟩,
  ⟨709220, .cut 0x7c, -20⟩
]
theorem checked288 : verifies 85 9 4 12 0x1f0c98e80f0c1818c00 rows288 = true := by decide +kernel

def rows289 : List (Term 13) := [
  ⟨345912, .cut 0x59f, -20⟩,
  ⟨94340, .cut 0x780, -16⟩,
  ⟨817610, .cut 0x3ff, -14⟩,
  ⟨660377, .cut 0x403, -14⟩,
  ⟨251572, .cut 0x7f3, -17⟩,
  ⟨503145, .cut 0x193, -21⟩
]
theorem checked289 : verifies 85 9 4 12 0x64cc98e80f0c1818c00 rows289 = true := by decide +kernel

def rows290 : List (Term 13) := [
  ⟨332937, .cut 0xa60, -17⟩,
  ⟨142687, .cut 0x780, -16⟩,
  ⟨451843, .cut 0x3ff, -14⟩,
  ⟨451843, .cut 0xbfc, -17⟩,
  ⟨463734, .cut 0x7f3, -17⟩,
  ⟨404281, .cut 0x193, -19⟩,
  ⟨594530, .cut 0x1f0, -19⟩
]
theorem checked290 : verifies 85 9 4 12 0x7c0c98e80f0c1818c00 rows290 = true := by decide +kernel

def rows291 : List (Term 13) := [
  ⟨319684, .cut 0xa60, -16⟩,
  ⟨140086, .cut 0x780, -16⟩,
  ⟨1091954, .cut 0x3ff, -14⟩,
  ⟨341236, .cut 0xbfc, -17⟩,
  ⟨233477, .cut 0x7f3, -17⟩,
  ⟨158046, .cut 0x7c, -18⟩,
  ⟨301724, .cut 0x193, -18⟩,
  ⟨402299, .cut 0x1f0, -18⟩
]
theorem checked291 : verifies 85 9 4 12 0x7c0c98f80f0c1818c00 rows291 = true := by decide +kernel

def rows292 : List (Term 13) := [
  ⟨6111111, .cut 0x7ff, -10⟩,
  ⟨1111111, .cut 0xf, -16⟩,
  ⟨1111111, .cut 0x1e0, -16⟩,
  ⟨1666667, .cut 0x7c, -18⟩,
  ⟨1666667, .cut 0x193, -18⟩
]
theorem checked292 : verifies 85 9 4 12 0x64c3e3c00f0c1818c00 rows292 = true := by decide +kernel

def rows293 : List (Term 13) := [
  ⟨827068, .cut 0x99f, -19⟩,
  ⟨187970, .cut 0xc7f, -17⟩,
  ⟨150376, .cut 0x5ff, -14⟩,
  ⟨939850, .cut 0x803, -15⟩,
  ⟨526316, .cut 0x183, -18⟩,
  ⟨300752, .cut 0x1f, -20⟩
]
theorem checked293 : verifies 85 9 4 12 0x7cf8306170c1818c00 rows293 = true := by decide +kernel

def rows294 : List (Term 13) := [
  ⟨642899, .cut 0xd9f, -17⟩,
  ⟨292227, .cut 0xb80, -17⟩,
  ⟨783168, .cut 0x5ff, -14⟩,
  ⟨245470, .cut 0xc03, -17⟩,
  ⟨286382, .cut 0xbf3, -16⟩,
  ⟨473407, .cut 0x17, -15⟩,
  ⟨280538, .cut 0x1e0, -16⟩,
  ⟨40912, .cut 0x7c, -18⟩,
  ⟨350672, .cut 0x193, -19⟩
]
theorem checked294 : verifies 85 9 4 12 0x64c3e3c0170c1818c00 rows294 = true := by decide +kernel

def rows295 : List (Term 13) := [
  ⟨1250000, .cut 0x260, -14⟩,
  ⟨625000, .cut 0x47f, -20⟩,
  ⟨1250000, .cut 0x3fc, -20⟩
]
theorem checked295 : verifies 85 9 4 12 0x1f03e3c00f141818c00 rows295 = true := by decide +kernel

def rows296 : List (Term 13) := [
  ⟨735294, .cut 0x59f, -20⟩,
  ⟨686275, .cut 0x67f, -17⟩,
  ⟨1029412, .cut 0x403, -14⟩,
  ⟨392157, .cut 0x214, -12⟩,
  ⟨343137, .cut 0x183, -17⟩,
  ⟨49020, .cut 0x1f, -21⟩
]
theorem checked296 : verifies 85 9 4 12 0x7c0f9e183141818c00 rows296 = true := by decide +kernel

def rows297 : List (Term 13) := [
  ⟨395299, .cut 0xa60, -17⟩,
  ⟨395299, .cut 0x67f, -17⟩,
  ⟨106838, .cut 0x77f, -14⟩,
  ⟨801282, .cut 0xbfc, -17⟩,
  ⟨42735, .cut 0x214, -12⟩,
  ⟨106838, .cut 0xf0, -16⟩,
  ⟨363248, .cut 0x1f, -19⟩,
  ⟨715812, .cut 0x7c, -19⟩
]
theorem checked297 : verifies 85 9 4 12 0x1f00f9e183141818c00 rows297 = true := by decide +kernel

def rows298 : List (Term 13) := [
  ⟨454545, .cut 0x67f, -18⟩,
  ⟨909091, .cut 0x183, -18⟩,
  ⟨909091, .cut 0x1f, -20⟩
]
theorem checked298 : verifies 85 9 4 12 0x7c0fbc183141818c00 rows298 = true := by decide +kernel

def rows299 : List (Term 13) := [
  ⟨769231, .cut 0xa60, -17⟩,
  ⟨1153846, .cut 0x67f, -18⟩,
  ⟨769231, .cut 0xbfc, -17⟩,
  ⟨769231, .cut 0x1f, -18⟩,
  ⟨769231, .cut 0x7c, -18⟩
]
theorem checked299 : verifies 85 9 4 12 0x1f00fbc183141818c00 rows299 = true := by decide +kernel

def rows300 : List (Term 13) := [
  ⟨107527, .cut 0x460, -14⟩,
  ⟨215054, .cut 0x7fa, -17⟩,
  ⟨107527, .cut 0x7f9, -17⟩,
  ⟨860215, .cut 0x1e0, -17⟩,
  ⟨967742, .cut 0x4f8, -24⟩
]
theorem checked300 : verifies 85 9 4 12 0x13e0f020e3c180c28c00 rows300 = true := by decide +kernel

def rows301 : List (Term 13) := [
  ⟨833333, .cut 0xac0, -17⟩,
  ⟨833333, .cut 0x6ff, -14⟩,
  ⟨833333, .cut 0xbf9, -17⟩,
  ⟨833333, .cut 0x1f, -18⟩,
  ⟨833333, .cut 0xf8, -18⟩
]
theorem checked301 : verifies 85 9 4 12 0x3e00fbc107180c28c00 rows301 = true := by decide +kernel

def rows302 : List (Term 13) := [
  ⟨483092, .cut 0x79f, -17⟩,
  ⟨177134, .cut 0x27f, -20⟩,
  ⟨273752, .cut 0x503, -15⟩,
  ⟨144928, .cut 0x405, -12⟩,
  ⟨966184, .cut 0x78, -17⟩,
  ⟨418680, .cut 0x1f, -22⟩
]
theorem checked302 : verifies 85 9 4 12 0x7c0f8f086383028c00 rows302 = true := by decide +kernel

def rows303 : List (Term 13) := [
  ⟨407240, .cut 0x79f, -17⟩,
  ⟨203620, .cut 0x5df, -17⟩,
  ⟨147059, .cut 0x27f, -20⟩,
  ⟨67873, .cut 0xa7f, -16⟩,
  ⟨418552, .cut 0x503, -16⟩,
  ⟨407240, .cut 0x238, -17⟩,
  ⟨203620, .cut 0x78, -17⟩,
  ⟨67873, .cut 0xf, -16⟩,
  ⟨147059, .cut 0x1f, -20⟩
]
theorem checked303 : verifies 85 9 4 12 0x7c078f1c2383028c00 rows303 = true := by decide +kernel

end Alpha12MaskChecks
