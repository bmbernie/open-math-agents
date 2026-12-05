import IndependentCoreFastMasks

namespace Alpha12ExtraMaskChecks
open N5Reduction.IndependentCoreMask
set_option maxRecDepth 15000
set_option maxHeartbeats 0

def rows80 : List (Term 13) := [
  ⟨357143, .edgesLower, -59⟩,
  ⟨595238, .cut 0x470, -17⟩,
  ⟨595238, .cut 0x777, -18⟩,
  ⟨535714, .cut 0x388, -16⟩,
  ⟨595238, .cut 0x4f7, -22⟩,
  ⟨357143, .cut 0x417, -18⟩
]
theorem checked80 : verifies 85 9 4 12 0x105e0be106462e242200 rows80 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows81 : List (Term 13) := [
  ⟨267380, .edgesLower, -59⟩,
  ⟨133690, .cut 0x5ff, -15⟩,
  ⟨775401, .cut 0x5df, -19⟩,
  ⟨80214, .cut 0x261, -16⟩,
  ⟨320856, .cut 0x598, -20⟩,
  ⟨187166, .cut 0x5be, -22⟩,
  ⟨695187, .cut 0x41e, -18⟩
]
theorem checked81 : verifies 85 9 4 12 0x107a0f4839861c215000 rows81 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows82 : List (Term 13) := [
  ⟨222222, .cut 0x5ff, -14⟩,
  ⟨888889, .cut 0x330, -16⟩,
  ⟨666667, .cut 0xcc, -15⟩,
  ⟨666667, .cut 0x53f, -22⟩
]
theorem checked82 : verifies 85 9 4 12 0x109e0bd800bcc6182200 rows82 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows83 : List (Term 13) := [
  ⟨416667, .cut 0x5ff, -14⟩,
  ⟨833333, .cut 0x3c0, -16⟩,
  ⟨833333, .cut 0x438, -17⟩,
  ⟨416667, .cut 0x63f, -22⟩,
  ⟨416667, .cut 0x427, -18⟩
]
theorem checked83 : verifies 85 9 4 12 0x109e13b801b1c71c0000 rows83 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows84 : List (Term 13) := [
  ⟨322581, .edgesLower, -59⟩,
  ⟨322581, .cut 0x5ff, -15⟩,
  ⟨645161, .cut 0x5ef, -19⟩,
  ⟨483871, .cut 0x314, -16⟩,
  ⟨967742, .cut 0x4e8, -20⟩,
  ⟨483871, .cut 0x42b, -18⟩
]
theorem checked84 : verifies 85 9 4 12 0x10ae15c28e8c328a4000 rows84 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows85 : List (Term 13) := [
  ⟨642202, .cut 0x5ff, -15⟩,
  ⟨733945, .cut 0x470, -17⟩,
  ⟨550459, .cut 0xc77, -21⟩,
  ⟨275229, .cut 0x437, -22⟩
]
theorem checked85 : verifies 85 9 4 12 0x10dc2bf100770e042000 rows85 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows86 : List (Term 13) := [
  ⟨106101, .cut 0x5ff, -15⟩,
  ⟨265252, .cut 0xdbf, -14⟩,
  ⟨344828, .cut 0xc20, -14⟩,
  ⟨503979, .cut 0x67f, -19⟩,
  ⟨353669, .cut 0x470, -17⟩,
  ⟨159151, .cut 0xc77, -21⟩,
  ⟨88417, .cut 0x437, -22⟩
]
theorem checked86 : verifies 85 9 4 12 0x10dc2df100770e022000 rows86 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows87 : List (Term 13) := [
  ⟨512821, .cut 0x5ff, -15⟩,
  ⟨769231, .cut 0x530, -17⟩,
  ⟨769231, .cut 0x737, -22⟩
]
theorem checked87 : verifies 85 9 4 12 0x10de0b99107c86182000 rows87 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows88 : List (Term 13) := [
  ⟨248756, .cut 0x5ff, -15⟩,
  ⟨248756, .cut 0x6ff, -15⟩,
  ⟨248756, .cut 0x620, -13⟩,
  ⟨99502, .cut 0x73f, -19⟩,
  ⟨398010, .cut 0x530, -17⟩,
  ⟨348259, .cut 0x737, -22⟩,
  ⟨149254, .cut 0x437, -22⟩
]
theorem checked88 : verifies 85 9 4 12 0x10de0b9910bc46182000 rows88 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows89 : List (Term 13) := [
  ⟨316742, .cut 0x5ff, -15⟩,
  ⟨226244, .cut 0x6ff, -15⟩,
  ⟨180995, .cut 0x73f, -19⟩,
  ⟨45249, .cut 0x630, -17⟩,
  ⟨452489, .cut 0x530, -17⟩,
  ⟨90498, .cut 0x737, -22⟩,
  ⟨316742, .cut 0x437, -22⟩
]
theorem checked89 : verifies 85 9 4 12 0x10de0b991438c6182000 rows89 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows90 : List (Term 13) := [
  ⟨512821, .cut 0x5ff, -15⟩,
  ⟨769231, .cut 0x470, -17⟩,
  ⟨769231, .cut 0x677, -22⟩
]
theorem checked90 : verifies 85 9 4 12 0x10de23b101770e042000 rows90 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows91 : List (Term 13) := [
  ⟨571429, .cut 0xdbf, -14⟩,
  ⟨428571, .cut 0x67f, -19⟩,
  ⟨142857, .cut 0x47f, -23⟩,
  ⟨857143, .cut 0x478, -20⟩,
  ⟨428571, .cut 0x437, -22⟩
]
theorem checked91 : verifies 85 9 4 12 0x10de3c70007387038000 rows91 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows92 : List (Term 13) := [
  ⟨434783, .cut 0xdbf, -14⟩,
  ⟨434783, .cut 0x67f, -19⟩,
  ⟨869565, .cut 0x478, -20⟩,
  ⟨434783, .cut 0x437, -22⟩
]
theorem checked92 : verifies 85 9 4 12 0x10de3c7000738e018020 rows92 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows93 : List (Term 13) := [
  ⟨434783, .cut 0xdbf, -14⟩,
  ⟨434783, .cut 0x67f, -19⟩,
  ⟨869565, .cut 0x478, -20⟩,
  ⟨434783, .cut 0x437, -22⟩
]
theorem checked93 : verifies 85 9 4 12 0x10de3c7000770e008030 rows93 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows94 : List (Term 13) := [
  ⟨441176, .cut 0xc00, -10⟩,
  ⟨294118, .cut 0x57f, -18⟩,
  ⟨73529, .cut 0x4ff, -18⟩,
  ⟨147059, .cut 0x458, -17⟩,
  ⟨514706, .cut 0xe7c, -18⟩,
  ⟨588235, .cut 0x75, -18⟩,
  ⟨147059, .cut 0x43c, -21⟩
]
theorem checked94 : verifies 85 9 4 12 0x10f03ab067468b000014 rows94 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows95 : List (Term 13) := [
  ⟨434783, .cut 0x57f, -18⟩,
  ⟨869565, .cut 0x5c0, -17⟩,
  ⟨869565, .cut 0x7cf, -18⟩,
  ⟨434783, .cut 0x44b, -19⟩
]
theorem checked95 : verifies 85 9 4 12 0x112ca5c680b347980000 rows95 = true := by rw [← verifiesThirteen_eq]; decide +kernel

end Alpha12ExtraMaskChecks
