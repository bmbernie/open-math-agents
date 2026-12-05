import VectorMomentReplay

namespace Erdos23Certificate101To102H8Group32
open Erdos23Enumeration Erdos23RegularEight
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def rows : MomentBlockRows := [
    (80490206286350, [(0x0, 5467), (0x1, -3354), (0x3, 23781), (0x8, -23510), (0x9, -58725), (0xa, -7797), (0xb, 14094), (0xe, -27773), (0x18, 47156), (0x19, 18314), (0x1b, 7721), (0x38, -41743)]),
    (8762067048875, [(0x0, 11334), (0x1, -41477), (0x3, 7734), (0x8, -29431), (0x9, -12567), (0xa, -4918), (0xb, 66313), (0xe, -6391), (0x18, -26981), (0x19, 32767), (0x1b, -24938), (0x38, -13465)]),
    (75253924426450, [(0x0, 2201), (0x1, -1246), (0x3, -25912), (0x8, 13607), (0x9, 62563), (0xa, -50975), (0xb, 3596), (0xe, 36439), (0x18, 6534), (0x19, 21924), (0x1b, -6003), (0x38, -26913)]),
    (544887975975, [(0x0, 19944), (0x1, -16459), (0x3, -19645), (0x8, -11500), (0x9, 9118), (0xa, -52823), (0xb, 68836), (0xe, -4376), (0x18, 23900), (0x19, 10734), (0x1b, 290), (0x38, -22264)]),
    (9735385700425, [(0x0, 18591), (0x1, -16422), (0x3, -7795), (0x8, -18139), (0x9, 12874), (0xa, -28512), (0xb, 11487), (0xe, 21485), (0x18, 52367), (0x19, 21620), (0x1b, -34902), (0x38, -54724)]),
    (45803774545900, [(0x0, -25858), (0x1, 12847), (0x3, 499), (0x8, 54263), (0x9, 3569), (0xa, 19516), (0xb, -63949), (0xe, 13178), (0x18, -5288), (0x19, -23241), (0x1b, 31529), (0x38, -1651)])
  ]

def codes : List ℕ := [0, 1, 3, 8, 9, 10, 11, 14, 24, 25, 27, 56]

def vectors : DenseMomentVectors := [
    (80490206286350, #[5467, -3354, 23781, -23510, -58725, -7797, 14094, -27773, 47156, 18314, 7721, -41743]),
    (8762067048875, #[11334, -41477, 7734, -29431, -12567, -4918, 66313, -6391, -26981, 32767, -24938, -13465]),
    (75253924426450, #[2201, -1246, -25912, 13607, 62563, -50975, 3596, 36439, 6534, 21924, -6003, -26913]),
    (544887975975, #[19944, -16459, -19645, -11500, 9118, -52823, 68836, -4376, 23900, 10734, 290, -22264]),
    (9735385700425, #[18591, -16422, -7795, -18139, 12874, -28512, 11487, 21485, 52367, 21620, -34902, -54724]),
    (45803774545900, #[-25858, 12847, 499, 54263, 3569, 19516, -63949, 13178, -5288, -23241, 31529, -1651])
  ]

def ranks : Array ℕ := #[0, 1, 12, 2, 12, 12, 12, 12, 3, 4, 5, 6, 12, 12, 7, 12, 12, 12, 12, 12, 12, 12, 12, 12, 8, 9, 12, 10, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 11, 12, 12, 12, 12, 12, 12, 12]

theorem vectorsCorrect : vectors = prepareVectors codes rows := by
  unfold vectors rows prepareVectors
  simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, eq_self, and_true, true_and]
  repeat' apply And.intro
  all_goals decide +kernel

theorem covers : ∀ row ∈ rows, ∀ entry ∈ row.2, entry.1 ∈ codes := by decide +kernel

theorem ranksCorrect (i : Fin 64) : ranks[i.val]?.getD codes.length = codes.idxOf i.val := by
  have checked : (List.range 64).all (fun j => decide (ranks[j]?.getD codes.length = codes.idxOf j)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked i.val (List.mem_range.mpr i.isLt))

def group : EvaluatedRootGroup 25 8 101 102 :=
  EvaluatedRootGroup.vectorBlock (k := 1) (r := 3) (d := 64) 0x0
    (by decide) codeBound_three_one rows codes vectors vectorsCorrect covers ranks ranksCorrect

end Erdos23Certificate101To102H8Group32
