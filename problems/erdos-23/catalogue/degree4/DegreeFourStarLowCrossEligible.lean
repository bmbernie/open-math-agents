import DegreeFourStarLowCrossData
import DegreePrunedRootReplay

namespace DegreeFourStarLowCross
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage Finset

def eligibleIndices : Array ℕ := #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 38, 47, 49, 63, 64, 65, 66, 91, 92, 93, 94, 117, 147, 161, 162, 179, 180, 185, 186, 191, 192, 193, 202, 203, 204, 206, 207, 212, 213, 214, 216, 218, 219, 244, 245, 246, 247, 251, 255, 256, 265, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 443, 444, 445, 446, 447, 448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461, 462, 463, 464, 465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486, 487, 488, 496, 497, 505, 518, 524, 525, 530, 531, 534, 539, 544, 545, 555, 556, 559, 560, 561, 564, 565, 566, 567, 570, 572, 573, 574, 575, 576, 577, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 594, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 612, 615, 618, 621, 623, 624, 626, 627, 634, 635, 636, 637, 638, 640, 642, 643, 644, 645, 646, 647, 648, 650, 651, 652, 653, 654, 659, 660, 661, 662, 664, 665, 666, 667, 668, 669, 670, 671, 672, 674, 675]

def fastScore (word : ℕ) : ℤ := evalPreparedGroups groups (packedMatrix 9 word)

theorem fastScore_eq (word : ℕ) : fastScore word = score word := by
  simp [fastScore, packedMatrix_eq, score]

def checkSelected : Bool :=
  (List.range degreeFourStars9.count).all fun j =>
    if starExcess (matrix 9 (degreeFourStars9.word j)) 0 ≤ 2 then eligibleIndices.contains j else true

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem checkedSelected : checkSelected = true := by decide +kernel

theorem eligible_mem {j : ℕ} (hj : j < degreeFourStars9.count)
    (shape : starExcess (matrix 9 (degreeFourStars9.word j)) 0 ≤ 2) : j ∈ eligibleIndices.toList := by
  have entry := List.all_eq_true.mp checkedSelected j (List.mem_range.mpr hj)
  rw [if_pos shape] at entry
  simpa using entry

end DegreeFourStarLowCross
