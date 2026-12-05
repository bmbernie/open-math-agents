import IndependentCoreMask

open N5Reduction.IndependentCoreMask
set_option maxRecDepth 15000
set_option maxHeartbeats 0

namespace Alpha12MaskChecks

def rows32 : List (Term 13) := [
  ⟨425532, .cut 0x97f, -18⟩,
  ⟨638298, .cut 0xff, -23⟩,
  ⟨425532, .cut 0x7ff, -11⟩,
  ⟨851064, .cut 0x107, -16⟩
]
theorem checked32 : verifies 85 9 4 12 0x1f83c81e0fb80e00000 rows32 = true := by decide +kernel

def rows33 : List (Term 13) := [
  ⟨344828, .cut 0x87f, -21⟩,
  ⟨1379310, .cut 0xb80, -17⟩,
  ⟨1034483, .cut 0x7ff, -10⟩,
  ⟨1724138, .cut 0xf, -18⟩
]
theorem checked33 : verifies 85 9 4 12 0x1cc3e0660f0f1e00000 rows33 = true := by decide +kernel

def rows34 : List (Term 13) := [
  ⟨1333333, .cut 0x780, -16⟩,
  ⟨333333, .cut 0x47f, -22⟩,
  ⟨1666667, .cut 0x3ff, -14⟩,
  ⟨2000000, .cut 0xf, -18⟩,
  ⟨1000000, .cut 0x7c, -18⟩
]
theorem checked34 : verifies 85 9 4 12 0x1f03e0660f0f1e00000 rows34 = true := by decide +kernel

def rows35 : List (Term 13) := [
  ⟨1384615, .cut 0x97f, -18⟩,
  ⟨615385, .cut 0x6ff, -14⟩,
  ⟨1461538, .cut 0xf, -18⟩,
  ⟨230769, .cut 0x3f, -24⟩
]
theorem checked35 : verifies 85 9 4 12 0xfc3901e0f711e00000 rows35 = true := by decide +kernel

def rows36 : List (Term 13) := [
  ⟨1481481, .cut 0x97f, -18⟩,
  ⟨864198, .cut 0x6ff, -14⟩,
  ⟨1728395, .cut 0xf, -17⟩,
  ⟨370370, .cut 0x77, -23⟩
]
theorem checked36 : verifies 85 9 4 12 0x1dc3901e0f711e00000 rows36 = true := by decide +kernel

def rows37 : List (Term 13) := [
  ⟨370370, .cut 0x87f, -22⟩,
  ⟨1481481, .cut 0x97f, -18⟩,
  ⟨740741, .cut 0x6ff, -14⟩,
  ⟨1851852, .cut 0xf, -17⟩
]
theorem checked37 : verifies 85 9 4 12 0x1f43901e0f711e00000 rows37 = true := by decide +kernel

def rows38 : List (Term 13) := [
  ⟨1666667, .cut 0x97f, -18⟩,
  ⟨740741, .cut 0x6ff, -14⟩,
  ⟨1851852, .cut 0xf, -17⟩,
  ⟨185185, .cut 0x7f, -26⟩
]
theorem checked38 : verifies 85 9 4 12 0x1fc3901e0f711e00000 rows38 = true := by decide +kernel

def rows39 : List (Term 13) := [
  ⟨434783, .cut 0xdff, -11⟩,
  ⟨869565, .cut 0xdc, -20⟩,
  ⟨869565, .cut 0x3f, -22⟩
]
theorem checked39 : verifies 85 9 4 12 0xfc6e1b82f1c0408000 rows39 = true := by decide +kernel

def rows40 : List (Term 13) := [
  ⟨185185, .cut 0xff, -24⟩,
  ⟨185185, .cut 0x7fe, -14⟩,
  ⟨185185, .cut 0x7fd, -14⟩,
  ⟨740741, .cut 0x1f, -20⟩,
  ⟨555556, .cut 0xfc, -22⟩
]
theorem checked40 : verifies 85 9 4 12 0x3f07603e1e1d0408000 rows40 = true := by decide +kernel

def rows41 : List (Term 13) := [
  ⟨400000, .cut 0xbff, -11⟩,
  ⟨800000, .cut 0x1f, -20⟩,
  ⟨800000, .cut 0xfc, -23⟩
]
theorem checked41 : verifies 85 9 4 12 0x3f00f9d81e1c0608000 rows41 = true := by decide +kernel

def rows42 : List (Term 13) := [
  ⟨250000, .cut 0xcc0, -16⟩,
  ⟨187500, .cut 0x2ff, -20⟩,
  ⟨531250, .cut 0xdff, -10⟩,
  ⟨343750, .cut 0xffc, -14⟩,
  ⟨93750, .cut 0x21c, -16⟩,
  ⟨468750, .cut 0x1f, -20⟩,
  ⟨375000, .cut 0xfc, -20⟩
]
theorem checked42 : verifies 85 9 4 12 0x3f00f83f621c0608000 rows42 = true := by decide +kernel

def rows43 : List (Term 13) := [
  ⟨800000, .cut 0xff, -23⟩,
  ⟨800000, .cut 0x7fc, -17⟩,
  ⟨400000, .cut 0x1e, -17⟩
]
theorem checked43 : verifies 85 9 4 12 0x3f07603c1e1d0608000 rows43 = true := by decide +kernel

def rows44 : List (Term 13) := [
  ⟨375000, .cut 0x1ff, -20⟩,
  ⟨500000, .cut 0xefe, -14⟩,
  ⟨500000, .cut 0x3b, -20⟩,
  ⟨250000, .cut 0x139, -20⟩,
  ⟨375000, .cut 0xfc, -20⟩
]
theorem checked44 : verifies 85 9 4 12 0x3f09c8763a460608000 rows44 = true := by decide +kernel

def rows45 : List (Term 13) := [
  ⟨192308, .cut 0xd7f, -14⟩,
  ⟨384615, .cut 0xff, -23⟩,
  ⟨1153846, .cut 0xf8, -20⟩,
  ⟨769231, .cut 0x3f, -22⟩
]
theorem checked45 : verifies 85 9 4 12 0xfc7c1f00f380c08000 rows45 = true := by decide +kernel

def rows46 : List (Term 13) := [
  ⟨217391, .cut 0xb7f, -14⟩,
  ⟨289855, .cut 0xff, -23⟩,
  ⟨362319, .cut 0xffe, -10⟩,
  ⟨833333, .cut 0x39, -18⟩,
  ⟨72464, .cut 0x1f, -20⟩,
  ⟨543478, .cut 0x7e, -22⟩
]
theorem checked46 : verifies 85 9 4 12 0x1f85c83e39380c08000 rows46 = true := by decide +kernel

def rows47 : List (Term 13) := [
  ⟨357143, .cut 0xb7f, -14⟩,
  ⟨714286, .cut 0xb9, -20⟩,
  ⟨714286, .cut 0x7e, -23⟩
]
theorem checked47 : verifies 85 9 4 12 0x1f85c8bc39380c08000 rows47 = true := by decide +kernel

end Alpha12MaskChecks
