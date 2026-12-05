import IndependentCoreMask

open N5Reduction.IndependentCoreMask
set_option maxRecDepth 15000
set_option maxHeartbeats 0

namespace Alpha12MaskChecks

def rows176 : List (Term 13) := [
  ⟨86957, .cut 0xc3f, -20⟩,
  ⟨402174, .cut 0xd3f, -17⟩,
  ⟨663043, .cut 0xf00, -17⟩,
  ⟨27174, .cut 0x19, -12⟩,
  ⟨173913, .cut 0x2b, -16⟩,
  ⟨70652, .cut 0xf87, -19⟩,
  ⟨70652, .cut 0xf47, -19⟩,
  ⟨385870, .cut 0xc07, -22⟩
]
theorem checked176 : verifies 85 9 4 12 0x301c5c0f02b190e38000 rows176 = true := by decide +kernel

def rows177 : List (Term 13) := [
  ⟨1333333, .cut 0x4c0, -14⟩,
  ⟨666667, .cut 0xff, -20⟩,
  ⟨833333, .cut 0x7f8, -19⟩,
  ⟨166667, .cut 0x19, -13⟩,
  ⟨500000, .cut 0x1e, -16⟩
]
theorem checked177 : verifies 85 9 4 12 0x3e07c03c38190e38000 rows177 = true := by decide +kernel

def rows178 : List (Term 13) := [
  ⟨1071429, .cut 0x4c0, -14⟩,
  ⟨1071429, .cut 0xff, -20⟩,
  ⟨1071429, .cut 0x7f8, -19⟩,
  ⟨357143, .cut 0x38, -13⟩
]
theorem checked178 : verifies 85 9 4 12 0x3e07c05c38190e38000 rows178 = true := by decide +kernel

def rows179 : List (Term 13) := [
  ⟨379747, .cut 0xb3f, -17⟩,
  ⟨632911, .cut 0x4ff, -17⟩,
  ⟨126582, .cut 0x807, -16⟩,
  ⟨126582, .cut 0x419, -15⟩,
  ⟨506329, .cut 0xf8, -20⟩,
  ⟨759494, .cut 0x3e, -20⟩
]
theorem checked179 : verifies 85 9 4 12 0xf87c24c38190e38000 rows179 = true := by decide +kernel

def rows180 : List (Term 13) := [
  ⟨1018519, .cut 0x1c0, -14⟩,
  ⟨648148, .cut 0x4c0, -14⟩,
  ⟨370370, .cut 0x4ff, -17⟩,
  ⟨925926, .cut 0x7f8, -19⟩,
  ⟨277778, .cut 0xf8, -22⟩
]
theorem checked180 : verifies 85 9 4 12 0x3e07c24c38190e38000 rows180 = true := by decide +kernel

def rows181 : List (Term 13) := [
  ⟨945946, .cut 0x1c0, -14⟩,
  ⟨270270, .cut 0x4c0, -15⟩,
  ⟨270270, .cut 0x4ff, -17⟩,
  ⟨675676, .cut 0x7f8, -19⟩,
  ⟨405405, .cut 0x4d8, -23⟩
]
theorem checked181 : verifies 85 9 4 12 0x13607c24c38190e38000 rows181 = true := by decide +kernel

def rows182 : List (Term 13) := [
  ⟨227273, .cut 0x3c0, -17⟩,
  ⟨75758, .cut 0x8c0, -13⟩,
  ⟨757576, .cut 0x8ff, -17⟩,
  ⟨303030, .cut 0x1ff, -17⟩,
  ⟨757576, .cut 0x39, -16⟩,
  ⟨454545, .cut 0xf8, -21⟩
]
theorem checked182 : verifies 85 9 4 12 0x3e0930f039190e38000 rows182 = true := by decide +kernel

def rows183 : List (Term 13) := [
  ⟨820345, .cut 0x5c0, -17⟩,
  ⟨16407, .cut 0xff, -20⟩,
  ⟨442986, .cut 0x4ff, -16⟩,
  ⟨32814, .cut 0xdf8, -19⟩,
  ⟨32814, .cut 0x7f8, -19⟩,
  ⟨98441, .cut 0x19, -13⟩,
  ⟨172272, .cut 0xf, -15⟩,
  ⟨459393, .cut 0xf8, -22⟩
]
theorem checked183 : verifies 85 9 4 12 0x3e05c01e78190e38000 rows183 = true := by decide +kernel

def rows184 : List (Term 13) := [
  ⟨872483, .cut 0x3c0, -17⟩,
  ⟨402685, .cut 0x1ff, -17⟩,
  ⟨67114, .cut 0xbf8, -19⟩,
  ⟨67114, .cut 0x7f8, -19⟩,
  ⟨671141, .cut 0x178, -22⟩
]
theorem checked184 : verifies 85 9 4 12 0x5e09c0f035071638000 rows184 = true := by decide +kernel

def rows185 : List (Term 13) := [
  ⟨769231, .cut 0xc3f, -20⟩,
  ⟨769231, .cut 0xe00, -14⟩,
  ⟨329670, .cut 0xf87, -18⟩,
  ⟨329670, .cut 0xec7, -18⟩,
  ⟨329670, .cut 0xc07, -23⟩
]
theorem checked185 : verifies 85 9 4 12 0x301c9c0f035071638000 rows185 = true := by decide +kernel

def rows186 : List (Term 13) := [
  ⟨1651376, .cut 0xe3f, -17⟩,
  ⟨917431, .cut 0xe80, -17⟩,
  ⟨1376147, .cut 0x807, -17⟩,
  ⟨275229, .cut 0xfc7, -16⟩,
  ⟨183486, .cut 0xe07, -25⟩
]
theorem checked186 : verifies 85 9 4 12 0x381cbc07038071638000 rows186 = true := by decide +kernel

def rows187 : List (Term 13) := [
  ⟨1696429, .cut 0xe3f, -18⟩,
  ⟨714286, .cut 0xe00, -14⟩,
  ⟨1607143, .cut 0x807, -17⟩,
  ⟨267857, .cut 0xe0f, -24⟩
]
theorem checked187 : verifies 85 9 4 12 0x381cf807038071638000 rows187 = true := by decide +kernel

def rows188 : List (Term 13) := [
  ⟨695187, .cut 0x1c0, -13⟩,
  ⟨320856, .cut 0x540, -14⟩,
  ⟨802139, .cut 0x17f, -20⟩,
  ⟨909091, .cut 0x7f8, -19⟩,
  ⟨427807, .cut 0x3c, -16⟩,
  ⟨53476, .cut 0x178, -23⟩
]
theorem checked188 : verifies 85 9 4 12 0x5e0bc07838071638000 rows188 = true := by decide +kernel

def rows189 : List (Term 13) := [
  ⟨295567, .edgesLower, -59⟩,
  ⟨591133, .cut 0xb3f, -17⟩,
  ⟨246305, .cut 0x4ff, -17⟩,
  ⟨98522, .cut 0x207, -16⟩,
  ⟨98522, .cut 0x80b, -16⟩,
  ⟨98522, .cut 0x10e, -16⟩,
  ⟨689655, .cut 0x1f, -20⟩
]
theorem checked189 : verifies 85 9 4 12 0x7c5a21c78311638000 rows189 = true := by decide +kernel

def rows190 : List (Term 13) := [
  ⟨833333, .edgesLower, -59⟩,
  ⟨462963, .cut 0xb3f, -17⟩,
  ⟨740741, .cut 0x4ff, -17⟩,
  ⟨277778, .cut 0x207, -16⟩,
  ⟨740741, .cut 0x37, -20⟩
]
theorem checked190 : verifies 85 9 4 12 0xdc5a21c78311638000 rows190 = true := by decide +kernel

def rows191 : List (Term 13) := [
  ⟨833333, .edgesLower, -59⟩,
  ⟨833333, .cut 0x4ff, -17⟩,
  ⟨833333, .cut 0x3d, -20⟩
]
theorem checked191 : verifies 85 9 4 12 0xf45a21c78311638000 rows191 = true := by decide +kernel

end Alpha12MaskChecks
