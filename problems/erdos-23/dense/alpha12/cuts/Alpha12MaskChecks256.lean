import IndependentCoreMask

open N5Reduction.IndependentCoreMask
set_option maxRecDepth 15000
set_option maxHeartbeats 0

namespace Alpha12MaskChecks

def rows256 : List (Term 13) := [
  ⟨93551, .cut 0x720, -15⟩,
  ⟨404061, .cut 0xcbf, -17⟩,
  ⟨310510, .cut 0x37f, -17⟩,
  ⟨485669, .cut 0x7fe, -14⟩,
  ⟨394108, .cut 0xc06, -17⟩,
  ⟨119427, .cut 0x807, -17⟩,
  ⟨664809, .cut 0x178, -19⟩,
  ⟨342357, .cut 0x3e, -19⟩
]
theorem checked256 : verifies 85 9 4 12 0xf8bc0b287073030400 rows256 = true := by decide +kernel

def rows257 : List (Term 13) := [
  ⟨38647, .cut 0xadf, -15⟩,
  ⟨743961, .cut 0x6bf, -18⟩,
  ⟨154589, .cut 0xe80, -17⟩,
  ⟨599034, .cut 0x606, -17⟩,
  ⟨434783, .cut 0xea7, -21⟩,
  ⟨164251, .cut 0x3e, -18⟩,
  ⟨521739, .cut 0x287, -20⟩
]
theorem checked257 : verifies 85 9 4 12 0xa1c1f0b358073030400 rows257 = true := by decide +kernel

def rows258 : List (Term 13) := [
  ⟨771350, .cut 0x2bf, -21⟩,
  ⟨578512, .cut 0x57f, -17⟩,
  ⟨55096, .cut 0x7fe, -13⟩,
  ⟨1074380, .cut 0x206, -14⟩,
  ⟨55096, .cut 0x207, -17⟩,
  ⟨550964, .cut 0x158, -15⟩
]
theorem checked258 : verifies 85 9 4 12 0xf81f10f58073030400 rows258 = true := by decide +kernel

def rows259 : List (Term 13) := [
  ⟨403490, .cut 0x6bf, -18⟩,
  ⟨54526, .cut 0xe80, -17⟩,
  ⟨316249, .cut 0xa01, -14⟩,
  ⟨479826, .cut 0x606, -17⟩,
  ⟨65431, .cut 0x207, -17⟩,
  ⟨523446, .cut 0xe97, -20⟩,
  ⟨207197, .cut 0x3e, -18⟩,
  ⟨109051, .cut 0x287, -20⟩
]
theorem checked259 : verifies 85 9 4 12 0xa1c1f0b368073030400 rows259 = true := by decide +kernel

def rows260 : List (Term 13) := [
  ⟨294118, .cut 0x2bf, -21⟩,
  ⟨372549, .cut 0x57f, -17⟩,
  ⟨176471, .cut 0x5fe, -17⟩,
  ⟨862745, .cut 0x207, -17⟩,
  ⟨313725, .cut 0x168, -15⟩,
  ⟨450980, .cut 0x3e, -21⟩
]
theorem checked260 : verifies 85 9 4 12 0xf81f10f68073030400 rows260 = true := by decide +kernel

def rows261 : List (Term 13) := [
  ⟨475382, .cut 0xedf, -13⟩,
  ⟨464063, .cut 0x6bf, -18⟩,
  ⟨871534, .cut 0xc80, -14⟩,
  ⟨152801, .cut 0xe01, -17⟩,
  ⟨814941, .cut 0x606, -17⟩,
  ⟨158461, .cut 0x1e0, -16⟩,
  ⟨543294, .cut 0xf87, -19⟩
]
theorem checked261 : verifies 85 9 4 12 0x121c1f0f1e0073030400 rows261 = true := by decide +kernel

def rows262 : List (Term 13) := [
  ⟨466238, .cut 0x3bf, -18⟩,
  ⟨643087, .cut 0xb80, -17⟩,
  ⟨16077, .cut 0x9fe, -16⟩,
  ⟨257235, .cut 0x306, -16⟩,
  ⟨755627, .cut 0xbe7, -16⟩,
  ⟨192926, .cut 0x1f, -18⟩,
  ⟨659164, .cut 0x1a6, -20⟩
]
theorem checked262 : verifies 85 9 4 12 0x6980f94c78493030400 rows262 = true := by decide +kernel

def rows263 : List (Term 13) := [
  ⟨235849, .cut 0x3bf, -18⟩,
  ⟨518868, .cut 0x47f, -20⟩,
  ⟨707547, .cut 0x7fe, -13⟩,
  ⟨141509, .cut 0x306, -15⟩,
  ⟨707547, .cut 0x418, -14⟩,
  ⟨235849, .cut 0x59, -17⟩,
  ⟨518868, .cut 0x3e, -21⟩
]
theorem checked263 : verifies 85 9 4 12 0xf81f10e59583030400 rows263 = true := by decide +kernel

def rows264 : List (Term 13) := [
  ⟨46838, .cut 0x9df, -15⟩,
  ⟨562061, .cut 0x3bf, -18⟩,
  ⟨608899, .cut 0xb80, -17⟩,
  ⟨140515, .cut 0x306, -16⟩,
  ⟨1007026, .cut 0xbe7, -17⟩,
  ⟨46838, .cut 0x3e, -18⟩,
  ⟨819672, .cut 0x187, -20⟩
]
theorem checked264 : verifies 85 9 4 12 0x61c1f10e59583030400 rows264 = true := by decide +kernel

def rows265 : List (Term 13) := [
  ⟨454545, .cut 0x1bf, -21⟩,
  ⟨454545, .cut 0x67f, -17⟩,
  ⟨454545, .cut 0x7fe, -13⟩,
  ⟨454545, .cut 0x106, -13⟩,
  ⟨454545, .cut 0x618, -16⟩,
  ⟨454545, .cut 0x87, -17⟩,
  ⟨454545, .cut 0x3e, -21⟩
]
theorem checked265 : verifies 85 9 4 12 0xf81f10e87583030400 rows265 = true := by decide +kernel

def rows266 : List (Term 13) := [
  ⟨638298, .cut 0x3bf, -17⟩,
  ⟨425532, .cut 0x87f, -20⟩,
  ⟨851064, .cut 0x306, -16⟩,
  ⟨851064, .cut 0x59, -18⟩,
  ⟨425532, .cut 0x1e, -18⟩
]
theorem checked266 : verifies 85 9 4 12 0xf84383c59593030400 rows266 = true := by decide +kernel

def rows267 : List (Term 13) := [
  ⟨434783, .cut 0x3bf, -17⟩,
  ⟨869565, .cut 0x59, -17⟩,
  ⟨869565, .cut 0x3e, -22⟩
]
theorem checked267 : verifies 85 9 4 12 0xf81b05c59593030400 rows267 = true := by decide +kernel

def rows268 : List (Term 13) := [
  ⟨1153846, .cut 0xc40, -14⟩,
  ⟨769231, .cut 0x306, -16⟩,
  ⟨769231, .cut 0xfe7, -13⟩,
  ⟨769231, .cut 0xf80, -23⟩
]
theorem checked268 : verifies 85 9 4 12 0x3e001b05c59593030400 rows268 = true := by decide +kernel

def rows269 : List (Term 13) := [
  ⟨605187, .cut 0x3bf, -17⟩,
  ⟨115274, .cut 0x87f, -20⟩,
  ⟨172911, .cut 0x401, -9⟩,
  ⟨893372, .cut 0x306, -16⟩,
  ⟨461095, .cut 0x59, -18⟩,
  ⟨576369, .cut 0x1f, -22⟩
]
theorem checked269 : verifies 85 9 4 12 0x7c4385c59593030400 rows269 = true := by decide +kernel

def rows270 : List (Term 13) := [
  ⟨862069, .cut 0x3bf, -17⟩,
  ⟨344828, .cut 0x87f, -20⟩,
  ⟨1034483, .cut 0x306, -16⟩,
  ⟨862069, .cut 0x59, -17⟩,
  ⟨344828, .cut 0x3e, -20⟩
]
theorem checked270 : verifies 85 9 4 12 0xf84385c59593030400 rows270 = true := by decide +kernel

def rows271 : List (Term 13) := [
  ⟨1111111, .cut 0x3bf, -17⟩,
  ⟨555556, .cut 0x306, -16⟩,
  ⟨555556, .cut 0x59, -16⟩,
  ⟨555556, .cut 0xa6, -15⟩,
  ⟨555556, .cut 0x3e, -21⟩
]
theorem checked271 : verifies 85 9 4 12 0xf85305c59593030400 rows271 = true := by decide +kernel

end Alpha12MaskChecks
