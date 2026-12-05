import Erdos23Certificate87To88Pruned

namespace Erdos23Certificate87To88
open Erdos23Enumeration
set_option maxRecDepth 22000
set_option maxHeartbeats 0

def block0 (word : ℕ) : ℤ :=
  score0 (packedMatrix 8 word) + score1 (packedMatrix 8 word) + score2 (packedMatrix 8 word)

def block1 (word : ℕ) : ℤ :=
  score3 (packedMatrix 8 word) + score4 (packedMatrix 8 word) + score5 (packedMatrix 8 word) + score6 (packedMatrix 8 word)

def block2 (word : ℕ) : ℤ :=
  score7 (packedMatrix 8 word) + score8 (packedMatrix 8 word) + score9 (packedMatrix 8 word) + score10 (packedMatrix 8 word)

def block3 (word : ℕ) : ℤ :=
  score11 (packedMatrix 8 word) + score12 (packedMatrix 8 word) + score13 (packedMatrix 8 word) + score14 (packedMatrix 8 word)

def block4 (word : ℕ) : ℤ :=
  score15 (packedMatrix 8 word) + score16 (packedMatrix 8 word) + score17 (packedMatrix 8 word) + score18 (packedMatrix 8 word)

def block5 (word : ℕ) : ℤ :=
  score19 (packedMatrix 8 word) + score20 (packedMatrix 8 word) + score21 (packedMatrix 8 word) + score22 (packedMatrix 8 word)

def block6 (word : ℕ) : ℤ :=
  score23 (packedMatrix 8 word) + score24 (packedMatrix 8 word) + score25 (packedMatrix 8 word) + score26 (packedMatrix 8 word)

def block7 (word : ℕ) : ℤ :=
  score27 (packedMatrix 8 word) + score28 (packedMatrix 8 word) + score29 (packedMatrix 8 word) + score30 (packedMatrix 8 word)

def block8 (word : ℕ) : ℤ :=
  score31 (packedMatrix 8 word) + score32 (packedMatrix 8 word) + score33 (packedMatrix 8 word) + score34 (packedMatrix 8 word)

def block9 (word : ℕ) : ℤ :=
  score35 (packedMatrix 8 word) + score36 (packedMatrix 8 word) + score37 (packedMatrix 8 word) + score38 (packedMatrix 8 word)

def block10 (word : ℕ) : ℤ :=
  score39 (packedMatrix 8 word) + score40 (packedMatrix 8 word) + score41 (packedMatrix 8 word) + score42 (packedMatrix 8 word)

def block11 (word : ℕ) : ℤ :=
  score43 (packedMatrix 8 word) + score44 (packedMatrix 8 word)

private theorem computedScore_unfold (word : ℕ) :
    computedScore word = score0 (matrix 8 word) + (score1 (matrix 8 word) + (score2 (matrix 8 word) + (score3 (matrix 8 word) + (score4 (matrix 8 word) + (score5 (matrix 8 word) + (score6 (matrix 8 word) + (score7 (matrix 8 word) + (score8 (matrix 8 word) + (score9 (matrix 8 word) + (score10 (matrix 8 word) + (score11 (matrix 8 word) + (score12 (matrix 8 word) + (score13 (matrix 8 word) + (score14 (matrix 8 word) + (score15 (matrix 8 word) + (score16 (matrix 8 word) + (score17 (matrix 8 word) + (score18 (matrix 8 word) + (score19 (matrix 8 word) + (score20 (matrix 8 word) + (score21 (matrix 8 word) + (score22 (matrix 8 word) + (score23 (matrix 8 word) + (score24 (matrix 8 word) + (score25 (matrix 8 word) + (score26 (matrix 8 word) + (score27 (matrix 8 word) + (score28 (matrix 8 word) + (score29 (matrix 8 word) + (score30 (matrix 8 word) + (score31 (matrix 8 word) + (score32 (matrix 8 word) + (score33 (matrix 8 word) + (score34 (matrix 8 word) + (score35 (matrix 8 word) + (score36 (matrix 8 word) + (score37 (matrix 8 word) + (score38 (matrix 8 word) + (score39 (matrix 8 word) + (score40 (matrix 8 word) + (score41 (matrix 8 word) + (score42 (matrix 8 word) + (score43 (matrix 8 word) + (score44 (matrix 8 word) + (0))))))))))))))))))))))))))))))))))))))))))))) := rfl

theorem computedScore_eq_blocks (word : ℕ) :
    computedScore word = block0 word + block1 word + block2 word + block3 word + block4 word + block5 word + block6 word + block7 word + block8 word + block9 word + block10 word + block11 word := by
  rw [computedScore_unfold]
  simp only [packedMatrix_eq, add_assoc, add_zero,
    block0, block1, block2, block3, block4, block5, block6, block7, block8, block9, block10, block11]

end Erdos23Certificate87To88
