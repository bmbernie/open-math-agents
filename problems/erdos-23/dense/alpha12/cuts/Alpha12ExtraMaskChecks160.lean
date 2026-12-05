import IndependentCoreFastMasks

namespace Alpha12ExtraMaskChecks
open N5Reduction.IndependentCoreMask
set_option maxRecDepth 15000
set_option maxHeartbeats 0

def rows160 : List (Term 13) := [
  ⟨500000, .cut 0xdf7, -14⟩,
  ⟨750000, .cut 0xc30, -18⟩,
  ⟨750000, .cut 0xc3f, -22⟩
]
theorem checked160 : verifies 85 9 4 12 0x3099e039017306180038 rows160 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows161 : List (Term 13) := [
  ⟨178571, .cut 0xeef, -13⟩,
  ⟨312500, .cut 0xd6f, -17⟩,
  ⟨491071, .cut 0xc90, -17⟩,
  ⟨848214, .cut 0xd28, -22⟩,
  ⟨267857, .cut 0xdb9, -20⟩
]
theorem checked161 : verifies 85 9 4 12 0x30a52348d2887d084040 rows161 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows162 : List (Term 13) := [
  ⟨263158, .cut 0xc20, -14⟩,
  ⟨789474, .cut 0x310, -12⟩,
  ⟨789474, .cut 0xf3b, -17⟩,
  ⟨657895, .cut 0xc30, -18⟩,
  ⟨394737, .cut 0xc33, -24⟩
]
theorem checked162 : verifies 85 9 4 12 0x30cd623880b0b6181200 rows162 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows163 : List (Term 13) := [
  ⟨357143, .edgesLower, -59⟩,
  ⟨714286, .cut 0xc04, -14⟩,
  ⟨357143, .cut 0xe3f, -17⟩,
  ⟨357143, .cut 0xc24, -18⟩,
  ⟨1071429, .cut 0xcfc, -18⟩,
  ⟨714286, .cut 0xc38, -22⟩
]
theorem checked163 : verifies 85 9 4 12 0x30e181e06182479e0004 rows163 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows164 : List (Term 13) := [
  ⟨218978, .cut 0x208, -9⟩,
  ⟨413625, .cut 0xdef, -14⟩,
  ⟨218978, .cut 0xc88, -18⟩,
  ⟨279805, .cut 0xc90, -18⟩,
  ⟨377129, .cut 0xc9f, -22⟩,
  ⟨364964, .cut 0xc86, -20⟩
]
theorem checked164 : verifies 85 9 4 12 0x3219b06c00790c042388 rows164 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows165 : List (Term 13) := [
  ⟨131579, .cut 0x980, -13⟩,
  ⟨657895, .cut 0x470, -17⟩,
  ⟨460526, .cut 0x909, -16⟩,
  ⟨394737, .cut 0xd76, -20⟩,
  ⟨592105, .cut 0xd9b, -20⟩
]
theorem checked165 : verifies 85 9 4 12 0x3449325130244684aa40 rows165 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows166 : List (Term 13) := [
  ⟨61728, .cut 0x600, -10⟩,
  ⟨493827, .cut 0xf8f, -17⟩,
  ⟨370370, .cut 0x988, -17⟩,
  ⟨617284, .cut 0x614, -17⟩,
  ⟨493827, .cut 0xe0a, -22⟩
]
theorem checked166 : verifies 85 9 4 12 0x38283a383a1142852a00 rows166 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows167 : List (Term 13) := [
  ⟨526316, .cut 0xfbf, -10⟩,
  ⟨1052632, .cut 0xe08, -18⟩,
  ⟨526316, .cut 0xf39, -20⟩,
  ⟨526316, .cut 0xe31, -25⟩
]
theorem checked167 : verifies 85 9 4 12 0x38c4c330cc630118a200 rows167 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows168 : List (Term 13) := [
  ⟨433735, .cut 0x3ff, -14⟩,
  ⟨1060241, .cut 0xcff, -14⟩,
  ⟨192771, .cut 0xf1f, -16⟩,
  ⟨361446, .cut 0x318, -17⟩,
  ⟨722892, .cut 0xcc4, -20⟩,
  ⟨96386, .cut 0x323, -19⟩
]
theorem checked168 : verifies 85 9 4 12 0x7d91e46c4c430c6000 rows168 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows169 : List (Term 13) := [
  ⟨833333, .cut 0x3fd, -18⟩,
  ⟨833333, .cut 0xe5, -18⟩
]
theorem checked169 : verifies 85 9 4 12 0x1f0729cad8b80000095 rows169 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows170 : List (Term 13) := [
  ⟨388350, .edgesLower, -58⟩,
  ⟨97087, .cut 0xcfd, -16⟩,
  ⟨485437, .cut 0x1ff, -18⟩,
  ⟨970874, .cut 0x2ff, -18⟩,
  ⟨873786, .cut 0xf1, -18⟩,
  ⟨485437, .cut 0x7c, -19⟩
]
theorem checked170 : verifies 85 9 4 12 0x1f0789e23ccc0400015 rows170 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows171 : List (Term 13) := [
  ⟨588235, .cut 0x3ff, -14⟩,
  ⟨882353, .cut 0x318, -17⟩,
  ⟨882353, .cut 0xb1f, -21⟩
]
theorem checked171 : verifies 85 9 4 12 0xc1d0ba1ee0e030c6000 rows171 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows172 : List (Term 13) := [
  ⟨781250, .cut 0x3ff, -14⟩,
  ⟨664063, .cut 0x740, -18⟩,
  ⟨312500, .cut 0x7c7, -21⟩,
  ⟨429688, .cut 0xb9, -18⟩,
  ⟨312500, .cut 0x307, -18⟩
]
theorem checked172 : verifies 85 9 4 12 0xc1d8397238388dc0000 rows172 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows173 : List (Term 13) := [
  ⟨588235, .cut 0xf6d, -16⟩,
  ⟨588235, .cut 0xf9d, -16⟩,
  ⟨588235, .cut 0x3fd, -18⟩,
  ⟨882353, .cut 0x30d, -18⟩
]
theorem checked173 : verifies 85 9 4 12 0xc35b0f220202c8c6114 rows173 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows174 : List (Term 13) := [
  ⟨555556, .edgesLower, -58⟩,
  ⟨555556, .cut 0xc0c, -17⟩,
  ⟨1388889, .cut 0x3fd, -18⟩,
  ⟨1111111, .cut 0x3c1, -18⟩,
  ⟨555556, .cut 0x331, -18⟩
]
theorem checked174 : verifies 85 9 4 12 0xcc5e0f8202021863b80 rows174 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows175 : List (Term 13) := [
  ⟨91743, .edgesLower, -58⟩,
  ⟨91743, .cut 0xf0, -15⟩,
  ⟨550459, .cut 0x3fd, -18⟩,
  ⟨550459, .cut 0x3fb, -18⟩,
  ⟨917431, .cut 0x3c1, -18⟩
]
theorem checked175 : verifies 85 9 4 12 0xcc5e0f8204021853b80 rows175 = true := by rw [← verifiesThirteen_eq]; decide +kernel

end Alpha12ExtraMaskChecks
