import IndependentCoreMask

open N5Reduction.IndependentCoreMask
set_option maxRecDepth 15000
set_option maxHeartbeats 0

namespace Alpha12MaskChecks

def rows112 : List (Term 13) := [
  ⟨662651, .cut 0x3bf, -18⟩,
  ⟨572289, .cut 0xf00, -17⟩,
  ⟨210843, .cut 0x303, -15⟩,
  ⟨391566, .cut 0xc0c, -17⟩,
  ⟨120482, .cut 0x5c, -16⟩,
  ⟨768072, .cut 0xb3, -18⟩
]
theorem checked112 : verifies 85 9 4 12 0xbc599625c5c1818000 rows112 = true := by decide +kernel

def rows113 : List (Term 13) := [
  ⟨401423, .cut 0x5bf, -18⟩,
  ⟨223577, .cut 0x97f, -17⟩,
  ⟨736789, .cut 0xd00, -14⟩,
  ⟨386179, .cut 0x503, -17⟩,
  ⟨111789, .cut 0x80c, -13⟩,
  ⟨406504, .cut 0xf8f, -15⟩,
  ⟨248984, .cut 0x7c, -18⟩,
  ⟨564024, .cut 0x10f, -20⟩
]
theorem checked113 : verifies 85 9 4 12 0x43c598f80f701818000 rows113 = true := by decide +kernel

def rows114 : List (Term 13) := [
  ⟨800000, .cut 0x9bf, -17⟩,
  ⟨800000, .cut 0x97f, -17⟩,
  ⟨200000, .cut 0x6ff, -14⟩,
  ⟨200000, .cut 0x103, -13⟩,
  ⟨200000, .cut 0x80c, -13⟩,
  ⟨1800000, .cut 0xf, -18⟩
]
theorem checked114 : verifies 85 9 4 12 0xfc5881e0f741818000 rows114 = true := by decide +kernel

def rows115 : List (Term 13) := [
  ⟨866667, .cut 0x9bf, -17⟩,
  ⟨466667, .cut 0xe80, -17⟩,
  ⟨466667, .cut 0x6ff, -14⟩,
  ⟨600000, .cut 0x903, -17⟩,
  ⟨200000, .cut 0xef3, -17⟩,
  ⟨1400000, .cut 0xf, -16⟩,
  ⟨400000, .cut 0xb3, -18⟩
]
theorem checked115 : verifies 85 9 4 12 0x2cc3e01e0ff01818000 rows115 = true := by decide +kernel

def rows116 : List (Term 13) := [
  ⟨435323, .cut 0x340, -14⟩,
  ⟨398010, .cut 0x580, -13⟩,
  ⟨534826, .cut 0x1ff, -18⟩,
  ⟨286070, .cut 0x3fc, -20⟩,
  ⟨87065, .cut 0x7f8, -19⟩,
  ⟨161692, .cut 0x5c, -16⟩,
  ⟨335821, .cut 0x178, -21⟩
]
theorem checked116 : verifies 85 9 4 12 0x5e0bc0b8b2071a18000 rows116 = true := by decide +kernel

def rows117 : List (Term 13) := [
  ⟨1000000, .cut 0x1c0, -14⟩,
  ⟨1000000, .cut 0x3fc, -20⟩
]
theorem checked117 : verifies 85 9 4 12 0x5e0bc0e8b2071a18000 rows117 = true := by decide +kernel

def rows118 : List (Term 13) := [
  ⟨41551, .cut 0x1c0, -14⟩,
  ⟨1066482, .cut 0x7bf, -14⟩,
  ⟨152355, .cut 0x380, -14⟩,
  ⟨263158, .cut 0x580, -14⟩,
  ⟨249307, .cut 0x1ff, -18⟩,
  ⟨96953, .cut 0x7f2, -19⟩,
  ⟨110803, .cut 0x78, -15⟩,
  ⟨789474, .cut 0x1b2, -21⟩
]
theorem checked118 : verifies 85 9 4 12 0x6c8d90f0740d1a18000 rows118 = true := by decide +kernel

def rows119 : List (Term 13) := [
  ⟨161290, .cut 0x3c0, -16⟩,
  ⟨806452, .cut 0x87f, -20⟩,
  ⟨645161, .cut 0x3fc, -20⟩,
  ⟨806452, .cut 0xf, -17⟩,
  ⟨161290, .cut 0x7c, -21⟩
]
theorem checked119 : verifies 85 9 4 12 0x1f03c0e80f0f1a18000 rows119 = true := by decide +kernel

def rows120 : List (Term 13) := [
  ⟨242131, .cut 0x8ff, -17⟩,
  ⟨24213, .cut 0x803, -13⟩,
  ⟨96852, .cut 0x20d, -15⟩,
  ⟨48426, .cut 0x31, -14⟩,
  ⟨920097, .cut 0xb2, -17⟩,
  ⟨1113801, .cut 0x3f, -24⟩
]
theorem checked120 : verifies 85 9 4 12 0xfc2e066b2311a18000 rows120 = true := by decide +kernel

def rows121 : List (Term 13) := [
  ⟨90090, .cut 0x9bf, -16⟩,
  ⟨810811, .cut 0xff, -21⟩,
  ⟨1441441, .cut 0x33, -18⟩,
  ⟨90090, .cut 0x7c, -18⟩,
  ⟨90090, .cut 0x1f, -20⟩
]
theorem checked121 : verifies 85 9 4 12 0x7c3e066b2311a18000 rows121 = true := by decide +kernel

def rows122 : List (Term 13) := [
  ⟨112360, .cut 0x77f, -14⟩,
  ⟨561798, .cut 0xff, -21⟩,
  ⟨337079, .cut 0x803, -13⟩,
  ⟨786517, .cut 0x33, -18⟩,
  ⟨561798, .cut 0x3d, -21⟩
]
theorem checked122 : verifies 85 9 4 12 0xf43e066b2311a18000 rows122 = true := by decide +kernel

def rows123 : List (Term 13) := [
  ⟨190476, .cut 0x640, -13⟩,
  ⟨190476, .cut 0x77f, -14⟩,
  ⟨571429, .cut 0xf00, -19⟩,
  ⟨1047619, .cut 0xfcc, -20⟩,
  ⟨95238, .cut 0x7c, -17⟩,
  ⟨285714, .cut 0x70c, -20⟩
]
theorem checked123 : verifies 85 9 4 12 0x1c303e066b2311a18000 rows123 = true := by decide +kernel

def rows124 : List (Term 13) := [
  ⟨547731, .cut 0x37f, -18⟩,
  ⟨359937, .cut 0xb00, -14⟩,
  ⟨516432, .cut 0xf0f, -18⟩,
  ⟨125196, .cut 0x10e, -16⟩,
  ⟨406886, .cut 0x3e, -18⟩,
  ⟨579030, .cut 0x20f, -21⟩
]
theorem checked124 : verifies 85 9 4 12 0x83c1f21cf0311a18000 rows124 = true := by decide +kernel

def rows125 : List (Term 13) := [
  ⟨81707, .cut 0xe3f, -17⟩,
  ⟨272356, .cut 0xbbf, -13⟩,
  ⟨299591, .cut 0x37f, -18⟩,
  ⟨526555, .cut 0xb00, -14⟩,
  ⟨785293, .cut 0xf0f, -19⟩,
  ⟨177031, .cut 0x7c, -18⟩,
  ⟨676350, .cut 0x20f, -20⟩
]
theorem checked125 : verifies 85 9 4 12 0x83c3e21cf0311a18000 rows125 = true := by decide +kernel

def rows126 : List (Term 13) := [
  ⟨469484, .cut 0x340, -14⟩,
  ⟨281690, .cut 0x580, -13⟩,
  ⟨46948, .cut 0x37f, -18⟩,
  ⟨422535, .cut 0x5ff, -14⟩,
  ⟨516432, .cut 0x3fc, -20⟩,
  ⟨328638, .cut 0x178, -21⟩
]
theorem checked126 : verifies 85 9 4 12 0x5e0bc0b8a3073818000 rows126 = true := by decide +kernel

def rows127 : List (Term 13) := [
  ⟨420168, .cut 0xcbf, -17⟩,
  ⟨210084, .cut 0x580, -14⟩,
  ⟨168067, .cut 0xc80, -15⟩,
  ⟨336134, .cut 0x5ff, -14⟩,
  ⟨588235, .cut 0xc03, -18⟩,
  ⟨252101, .cut 0x4a3, -21⟩
]
theorem checked127 : verifies 85 9 4 12 0x128cbc0b8a3073818000 rows127 = true := by decide +kernel

end Alpha12MaskChecks
