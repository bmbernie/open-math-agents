import Erdos23Certificate90H8BlockAssembly
import Erdos23Certificate90H8HostPadding
import Erdos23Certificate90H8CoreHost115Pairs
import Erdos23Certificate90H8CoreHost115Grams
import Erdos23Certificate90H8WideWindow105
import Erdos23Certificate90H8CoreHost116Pairs
import Erdos23Certificate90H8CoreHost116Grams
import Erdos23Certificate90H8CoreHost117Pairs
import Erdos23Certificate90H8CoreHost117Grams
import Erdos23Certificate90H8CoreHost118Pairs
import Erdos23Certificate90H8CoreHost118Grams
import Erdos23Certificate90H8CoreHost119Pairs
import Erdos23Certificate90H8CoreHost119Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked115 : score (matrix 8 0x713) < 0 := by
  have padded : Erdos23Certificate90H8Core.host115 = matrix 8 0x713 :=
    Erdos23Certificate90H8.padded_eq 0x713 Erdos23Certificate90H8Core.padding115 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host115 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host115 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags115_2, Erdos23Certificate90H8Core.tagOK115_2, Erdos23Certificate90H8Core.tagLabel115_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host115 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags115_3, Erdos23Certificate90H8Core.tagOK115_3, Erdos23Certificate90H8Core.tagLabel115_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host115 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags115_4, Erdos23Certificate90H8Core.tagOK115_4, Erdos23Certificate90H8Core.tagLabel115_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host115 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags115_5, Erdos23Certificate90H8Core.tagOK115_5, Erdos23Certificate90H8Core.tagLabel115_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host115 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags115_6, Erdos23Certificate90H8Core.tagOK115_6, Erdos23Certificate90H8Core.tagLabel115_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host115 = -252594008178442469941248000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host115 tags4 tags5).trans Erdos23Certificate90H8Core.number115_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host115 = -25899540977535160320000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host115 Erdos23Certificate90H8Core.tags115_5 Erdos23Certificate90H8Core.tagOK115_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host115 tags5).trans (hs.trans Erdos23Certificate90H8Core.number115_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host115 = -3137138414457426029629440000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host115 tags6).trans Erdos23Certificate90H8Core.number115_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host115 = -1225584383754583806750720000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host115 tags6).trans Erdos23Certificate90H8Core.number115_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host115 = 1017754994444039824896000000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host115 tags6).trans Erdos23Certificate90H8Core.number115_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host115 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host115 tags6).trans Erdos23Certificate90H8Core.number115_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host115 = -260375504635416914472960000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host115 tags6).trans Erdos23Certificate90H8Core.number115_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host115 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host115 tags6).trans Erdos23Certificate90H8Core.number115_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host115 = -750948185251709659146240000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host115 tags6).trans Erdos23Certificate90H8Core.number115_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host115 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host115 Erdos23Certificate90H8Core.tags115_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host115 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number115_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host115 = 335102272775979798595445123563653120 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host115 Erdos23Certificate90H8Core.tags115_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host115 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number115_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host115 = -49930709756861499506157237814886400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host115 Erdos23Certificate90H8Core.tags115_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host115 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number115_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host115 = -1009114806903125517401316438978846720 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host115 Erdos23Certificate90H8Core.tags115_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host115 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number115_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host115 = 136126524945874235363490822766018560 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host115 Erdos23Certificate90H8Core.tags115_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host115 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number115_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host115 = -142698325644549345683469339909734400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host115 Erdos23Certificate90H8Core.tags115_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host115 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number115_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host115 = 2451030160170980274822993420256481280 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host115 Erdos23Certificate90H8Core.tags115_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host115 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number115_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host115 = -325551180500841778611072753664880640 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host115 Erdos23Certificate90H8Core.tags115_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host115 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number115_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host115 = -114218115588592827176758798539509760 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host115 Erdos23Certificate90H8Core.tags115_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host115 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number115_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host115 = 59917260976723518747425806069094400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host115 Erdos23Certificate90H8Core.tags115_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host115 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number115_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host115 = 214645176575413454712287657543270400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host115 Erdos23Certificate90H8Core.tags115_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host115 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number115_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host115 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host115 = 3079213464137004050708805610075372800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost115
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host115 = -263321623069850792934128633967360 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host115).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked116 : score (matrix 8 0x8713) < 0 := by
  have padded : Erdos23Certificate90H8Core.host116 = matrix 8 0x8713 :=
    Erdos23Certificate90H8.padded_eq 0x8713 Erdos23Certificate90H8Core.padding116 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host116 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host116 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags116_2, Erdos23Certificate90H8Core.tagOK116_2, Erdos23Certificate90H8Core.tagLabel116_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host116 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags116_3, Erdos23Certificate90H8Core.tagOK116_3, Erdos23Certificate90H8Core.tagLabel116_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host116 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags116_4, Erdos23Certificate90H8Core.tagOK116_4, Erdos23Certificate90H8Core.tagLabel116_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host116 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags116_5, Erdos23Certificate90H8Core.tagOK116_5, Erdos23Certificate90H8Core.tagLabel116_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host116 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags116_6, Erdos23Certificate90H8Core.tagOK116_6, Erdos23Certificate90H8Core.tagLabel116_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host116 = 772046610043230398435328000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host116 tags4 tags5).trans Erdos23Certificate90H8Core.number116_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host116 = -51799081955070320640000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host116 Erdos23Certificate90H8Core.tags116_5 Erdos23Certificate90H8Core.tagOK116_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host116 tags5).trans (hs.trans Erdos23Certificate90H8Core.number116_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host116 = -2953271143720840607723520000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host116 tags6).trans Erdos23Certificate90H8Core.number116_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host116 = 1373053500545261914874880000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host116 tags6).trans Erdos23Certificate90H8Core.number116_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host116 = 335874529834235679006720000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host116 tags6).trans Erdos23Certificate90H8Core.number116_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host116 = -297879829967446793256960000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host116 tags6).trans Erdos23Certificate90H8Core.number116_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host116 = -441726436526227392798720000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host116 tags6).trans Erdos23Certificate90H8Core.number116_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host116 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host116 tags6).trans Erdos23Certificate90H8Core.number116_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host116 = -709050904083343374981120000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host116 tags6).trans Erdos23Certificate90H8Core.number116_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host116 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host116 Erdos23Certificate90H8Core.tags116_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host116 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number116_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host116 = -769362038445331970776184985907200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host116 Erdos23Certificate90H8Core.tags116_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host116 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number116_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host116 = -66070499444808578042449212127641600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host116 Erdos23Certificate90H8Core.tags116_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host116 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number116_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host116 = 1800193896274016857400943171420303360 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host116 Erdos23Certificate90H8Core.tags116_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host116 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number116_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host116 = 62799762947300242579761633216921600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host116 Erdos23Certificate90H8Core.tags116_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host116 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number116_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host116 = -44117378114137404525894912587366400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host116 Erdos23Certificate90H8Core.tags116_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host116 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number116_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host116 = -692923850571987457255342593440501760 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host116 Erdos23Certificate90H8Core.tags116_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host116 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number116_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host116 = -560861590961905554533752256304107520 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host116 Erdos23Certificate90H8Core.tags116_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host116 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number116_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host116 = -166480324037806550801465109018132480 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host116 Erdos23Certificate90H8Core.tags116_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host116 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number116_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host116 = -92601858192208062840658266560409600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host116 Erdos23Certificate90H8Core.tags116_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host116 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number116_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host116 = 112151246286455785790538711824793600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host116 Erdos23Certificate90H8Core.tags116_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host116 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number116_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host116 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host116 = 1621169270701119093876077663093664000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost116
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host116 = -263442982607457406409355468384000 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host116).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked117 : score (matrix 8 0x208713) < 0 := by
  have padded : Erdos23Certificate90H8Core.host117 = matrix 8 0x208713 :=
    Erdos23Certificate90H8.padded_eq 0x208713 Erdos23Certificate90H8Core.padding117 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host117 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host117 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags117_2, Erdos23Certificate90H8Core.tagOK117_2, Erdos23Certificate90H8Core.tagLabel117_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host117 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags117_3, Erdos23Certificate90H8Core.tagOK117_3, Erdos23Certificate90H8Core.tagLabel117_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host117 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags117_4, Erdos23Certificate90H8Core.tagOK117_4, Erdos23Certificate90H8Core.tagLabel117_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host117 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags117_5, Erdos23Certificate90H8Core.tagOK117_5, Erdos23Certificate90H8Core.tagLabel117_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host117 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags117_6, Erdos23Certificate90H8Core.tagOK117_6, Erdos23Certificate90H8Core.tagLabel117_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host117 = 2065323564703411434842112000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host117 tags4 tags5).trans Erdos23Certificate90H8Core.number117_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host117 = -77698622932605480960000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host117 Erdos23Certificate90H8Core.tags117_5 Erdos23Certificate90H8Core.tagOK117_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host117 tags5).trans (hs.trans Erdos23Certificate90H8Core.number117_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host117 = -2769403872984255185817600000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host117 tags6).trans Erdos23Certificate90H8Core.number117_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host117 = -947829067203058232191831221755904000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host117 tags6).trans Erdos23Certificate90H8Core.number117_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host117 = -777993891266186835609600000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host117 tags6).trans Erdos23Certificate90H8Core.number117_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host117 = -765009563325488355409920000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host117 tags6).trans Erdos23Certificate90H8Core.number117_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host117 = -632085450969017176750080000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host117 tags6).trans Erdos23Certificate90H8Core.number117_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host117 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host117 tags6).trans Erdos23Certificate90H8Core.number117_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host117 = -394003924759145108136960000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host117 tags6).trans Erdos23Certificate90H8Core.number117_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host117 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host117 Erdos23Certificate90H8Core.tags117_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host117 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number117_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host117 = -337547178545734908944821076572569600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host117 Erdos23Certificate90H8Core.tags117_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host117 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number117_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host117 = -181683361834459429619381689737216000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host117 Erdos23Certificate90H8Core.tags117_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host117 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number117_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host117 = 3047068704503843848302262568277442560 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host117 Erdos23Certificate90H8Core.tags117_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host117 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number117_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host117 = 530037638206765285352378822399692800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host117 Erdos23Certificate90H8Core.tags117_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host117 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number117_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host117 = 48287566960189858317551408552448000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host117 Erdos23Certificate90H8Core.tags117_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host117 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number117_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host117 = -1631902325251563908035354006576865280 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host117 Erdos23Certificate90H8Core.tags117_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host117 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number117_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host117 = -644455981801842018654497759516344320 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host117 Erdos23Certificate90H8Core.tags117_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host117 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number117_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host117 = -25084682172795300655987666860134400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host117 Erdos23Certificate90H8Core.tags117_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host117 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number117_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host117 = 125628508480142846641761603486720000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host117 Erdos23Certificate90H8Core.tags117_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host117 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number117_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host117 = 864397917892278730526774201376768000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host117 Erdos23Certificate90H8Core.tags117_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host117 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number117_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host117 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host117 = 2503690873021732086576349565330246400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost117
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host117 = -263149277787850226843251595715840 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host117).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked118 : score (matrix 8 0x408713) < 0 := by
  have padded : Erdos23Certificate90H8Core.host118 = matrix 8 0x408713 :=
    Erdos23Certificate90H8.padded_eq 0x408713 Erdos23Certificate90H8Core.padding118 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host118 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host118 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags118_2, Erdos23Certificate90H8Core.tagOK118_2, Erdos23Certificate90H8Core.tagLabel118_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host118 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags118_3, Erdos23Certificate90H8Core.tagOK118_3, Erdos23Certificate90H8Core.tagLabel118_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host118 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags118_4, Erdos23Certificate90H8Core.tagOK118_4, Erdos23Certificate90H8Core.tagLabel118_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host118 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags118_5, Erdos23Certificate90H8Core.tagOK118_5, Erdos23Certificate90H8Core.tagLabel118_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host118 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags118_6, Erdos23Certificate90H8Core.tagOK118_6, Erdos23Certificate90H8Core.tagLabel118_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host118 = 382094164560006505829376000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host118 tags4 tags5).trans Erdos23Certificate90H8Core.number118_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host118 = -25899540977535160320000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host118 Erdos23Certificate90H8Core.tags118_5 Erdos23Certificate90H8Core.tagOK118_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host118 tags5).trans (hs.trans Erdos23Certificate90H8Core.number118_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host118 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host118 tags6).trans Erdos23Certificate90H8Core.number118_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host118 = -581411177823580351188480000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host118 tags6).trans Erdos23Certificate90H8Core.number118_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host118 = -623403798143664387548160000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host118 tags6).trans Erdos23Certificate90H8Core.number118_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host118 = -313318422800583974484480000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host118 tags6).trans Erdos23Certificate90H8Core.number118_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host118 = -514572044454433916375040000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host118 tags6).trans Erdos23Certificate90H8Core.number118_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host118 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host118 tags6).trans Erdos23Certificate90H8Core.number118_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host118 = 1291388310508060255518720000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host118 tags6).trans Erdos23Certificate90H8Core.number118_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host118 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host118 Erdos23Certificate90H8Core.tags118_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host118 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number118_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host118 = -36627095370781934482762485972449280 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host118 Erdos23Certificate90H8Core.tags118_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host118 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number118_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host118 = -10878650217521315150196759360307200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host118 Erdos23Certificate90H8Core.tags118_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host118 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number118_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host118 = 285012333567522483731239616289054720 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host118 Erdos23Certificate90H8Core.tags118_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host118 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number118_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host118 = 23771431616286654665002907171696640 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host118 Erdos23Certificate90H8Core.tags118_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host118 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number118_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host118 = -14603444215726317150708115113830400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host118 Erdos23Certificate90H8Core.tags118_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host118 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number118_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host118 = 87639758757986902756407857306050560 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host118 Erdos23Certificate90H8Core.tags118_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host118 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number118_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host118 = -419792217962953215457248948692213760 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host118 Erdos23Certificate90H8Core.tags118_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host118 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number118_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host118 = -17437843099194838864115831866844160 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host118 Erdos23Certificate90H8Core.tags118_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host118 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number118_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host118 = -32705852948594166102756725683814400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host118 Erdos23Certificate90H8Core.tags118_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host118 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number118_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host118 = -25200538506341339053330209035059200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host118 Erdos23Certificate90H8Core.tags118_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host118 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number118_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host118 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host118 = 545681775944335640797292476756492800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost118
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host118 = -262851566712472879240218201223680 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host118).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked119 : score (matrix 8 0x1008713) < 0 := by
  have padded : Erdos23Certificate90H8Core.host119 = matrix 8 0x1008713 :=
    Erdos23Certificate90H8.padded_eq 0x1008713 Erdos23Certificate90H8Core.padding119 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host119 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host119 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags119_2, Erdos23Certificate90H8Core.tagOK119_2, Erdos23Certificate90H8Core.tagLabel119_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host119 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags119_3, Erdos23Certificate90H8Core.tagOK119_3, Erdos23Certificate90H8Core.tagLabel119_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host119 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags119_4, Erdos23Certificate90H8Core.tagOK119_4, Erdos23Certificate90H8Core.tagLabel119_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host119 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags119_5, Erdos23Certificate90H8Core.tagOK119_5, Erdos23Certificate90H8Core.tagLabel119_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host119 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags119_6, Erdos23Certificate90H8Core.tagOK119_6, Erdos23Certificate90H8Core.tagLabel119_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host119 = 1376138233389489800896512000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host119 tags4 tags5).trans Erdos23Certificate90H8Core.number119_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host119 = -51799081955070320640000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host119 Erdos23Certificate90H8Core.tags119_5 Erdos23Certificate90H8Core.tagOK119_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host119 tags5).trans (hs.trans Erdos23Certificate90H8Core.number119_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host119 = -1384701936492127592908800000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host119 tags6).trans Erdos23Certificate90H8Core.number119_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host119 = -72401502362183018225258997316608000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host119 tags6).trans Erdos23Certificate90H8Core.number119_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host119 = 147442268204542565542431786424320000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host119 tags6).trans Erdos23Certificate90H8Core.number119_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host119 = -528059698578655678955520000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host119 tags6).trans Erdos23Certificate90H8Core.number119_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host119 = -418643575343858742958080000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host119 tags6).trans Erdos23Certificate90H8Core.number119_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host119 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host119 tags6).trans Erdos23Certificate90H8Core.number119_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host119 = 245005572633037514242560000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host119 tags6).trans Erdos23Certificate90H8Core.number119_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host119 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host119 Erdos23Certificate90H8Core.tags119_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host119 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number119_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host119 = 242404818872952196763909339018711040 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host119 Erdos23Certificate90H8Core.tags119_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host119 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number119_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host119 = 231936981250556318459605947187200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host119 Erdos23Certificate90H8Core.tags119_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host119 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number119_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host119 = 97016755603382292428915973780787200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host119 Erdos23Certificate90H8Core.tags119_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host119 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number119_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host119 = 52518249599346276996607236056432640 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host119 Erdos23Certificate90H8Core.tags119_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host119 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number119_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host119 = 20309593908589108991689728259584000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host119 Erdos23Certificate90H8Core.tags119_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host119 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number119_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host119 = 116895656634737001490601762966138880 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host119 Erdos23Certificate90H8Core.tags119_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host119 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number119_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host119 = 569097187955859907643001715950981120 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host119 Erdos23Certificate90H8Core.tags119_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host119 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number119_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host119 = -39376434749192465091924001316628480 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host119 Erdos23Certificate90H8Core.tags119_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host119 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number119_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host119 = 1457243188595985451351336847308800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host119 Erdos23Certificate90H8Core.tags119_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host119 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number119_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host119 = -386657352125420240815403891997081600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host119 Erdos23Certificate90H8Core.tags119_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host119 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number119_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host119 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host119 = 12859073827074163971638506460217600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost119
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host119 = -262990807650688857307898918649600 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host119).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
