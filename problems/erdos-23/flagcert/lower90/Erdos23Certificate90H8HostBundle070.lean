import Erdos23Certificate90H8BlockAssembly
import Erdos23Certificate90H8HostPadding
import Erdos23Certificate90H8CoreHost070Pairs
import Erdos23Certificate90H8CoreHost070Grams
import Erdos23Certificate90H8WideWindow060
import Erdos23Certificate90H8CoreHost071Pairs
import Erdos23Certificate90H8CoreHost071Grams
import Erdos23Certificate90H8CoreHost072Pairs
import Erdos23Certificate90H8CoreHost072Grams
import Erdos23Certificate90H8CoreHost073Pairs
import Erdos23Certificate90H8CoreHost073Grams
import Erdos23Certificate90H8CoreHost074Pairs
import Erdos23Certificate90H8CoreHost074Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked70 : score (matrix 8 0x810408b) < 0 := by
  have padded : Erdos23Certificate90H8Core.host70 = matrix 8 0x810408b :=
    Erdos23Certificate90H8.padded_eq 0x810408b Erdos23Certificate90H8Core.padding70 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host70 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host70 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags70_2, Erdos23Certificate90H8Core.tagOK70_2, Erdos23Certificate90H8Core.tagLabel70_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host70 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags70_3, Erdos23Certificate90H8Core.tagOK70_3, Erdos23Certificate90H8Core.tagLabel70_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host70 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags70_4, Erdos23Certificate90H8Core.tagOK70_4, Erdos23Certificate90H8Core.tagLabel70_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host70 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags70_5, Erdos23Certificate90H8Core.tagOK70_5, Erdos23Certificate90H8Core.tagLabel70_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host70 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags70_6, Erdos23Certificate90H8Core.tagOK70_6, Erdos23Certificate90H8Core.tagLabel70_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host70 = -32882086432262786374656000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host70 tags4 tags5).trans Erdos23Certificate90H8Core.number70_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host70 = 56115672117992847360000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host70 Erdos23Certificate90H8Core.tags70_5 Erdos23Certificate90H8Core.tagOK70_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host70 tags5).trans (hs.trans Erdos23Certificate90H8Core.number70_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host70 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host70 tags6).trans Erdos23Certificate90H8Core.number70_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host70 = -519123842465946616040519962658304000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host70 tags6).trans Erdos23Certificate90H8Core.number70_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host70 = 1576365109270393906494621778682880000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host70 tags6).trans Erdos23Certificate90H8Core.number70_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host70 = 215511543650690672394240000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host70 tags6).trans Erdos23Certificate90H8Core.number70_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host70 = 370378285624917735137280000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host70 tags6).trans Erdos23Certificate90H8Core.number70_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host70 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host70 tags6).trans Erdos23Certificate90H8Core.number70_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host70 = -505294783287311785407879262205952000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host70 tags6).trans Erdos23Certificate90H8Core.number70_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host70 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host70 Erdos23Certificate90H8Core.tags70_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host70 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number70_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host70 = -131251313496592309457086613429114880 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host70 Erdos23Certificate90H8Core.tags70_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host70 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number70_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host70 = -17406824563200091530971874484224000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host70 Erdos23Certificate90H8Core.tags70_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host70 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number70_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host70 = -399239600988956332579712265203343360 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host70 Erdos23Certificate90H8Core.tags70_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host70 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number70_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host70 = -4828865965053525015225875298631680 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host70 Erdos23Certificate90H8Core.tags70_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host70 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number70_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host70 = -45862207808244889872025918005811200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host70 Erdos23Certificate90H8Core.tags70_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host70 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number70_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host70 = -491467510773036336735597733857423360 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host70 Erdos23Certificate90H8Core.tags70_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host70 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number70_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host70 = 124708993775222759534754633595392000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host70 Erdos23Certificate90H8Core.tags70_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host70 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number70_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host70 = -72071145788871142486195348434508800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host70 Erdos23Certificate90H8Core.tags70_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host70 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number70_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host70 = -114294509666461084014808674436454400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host70 Erdos23Certificate90H8Core.tags70_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host70 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number70_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host70 = -123976678071164599997663488907673600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host70 Erdos23Certificate90H8Core.tags70_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host70 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number70_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host70 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host70 = 114356946800183214303723858886713600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost70
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host70 = -262818067700364287722745756455680 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host70).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked71 : score (matrix 8 0x13) < 0 := by
  have padded : Erdos23Certificate90H8Core.host71 = matrix 8 0x13 :=
    Erdos23Certificate90H8.padded_eq 0x13 Erdos23Certificate90H8Core.padding71 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host71 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host71 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags71_2, Erdos23Certificate90H8Core.tagOK71_2, Erdos23Certificate90H8Core.tagLabel71_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host71 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags71_3, Erdos23Certificate90H8Core.tagOK71_3, Erdos23Certificate90H8Core.tagLabel71_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host71 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags71_4, Erdos23Certificate90H8Core.tagOK71_4, Erdos23Certificate90H8Core.tagLabel71_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host71 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags71_5, Erdos23Certificate90H8Core.tagOK71_5, Erdos23Certificate90H8Core.tagLabel71_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host71 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags71_6, Erdos23Certificate90H8Core.tagOK71_6, Erdos23Certificate90H8Core.tagLabel71_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host71 = -1425896950921317450842112000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host71 tags4 tags5).trans Erdos23Certificate90H8Core.number71_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host71 = 716553967045139435520000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host71 Erdos23Certificate90H8Core.tags71_5 Erdos23Certificate90H8Core.tagOK71_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host71 tags5).trans (hs.trans Erdos23Certificate90H8Core.number71_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host71 = 575530917274251365898240000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host71 tags6).trans Erdos23Certificate90H8Core.number71_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host71 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host71 tags6).trans Erdos23Certificate90H8Core.number71_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host71 = 1186260263022655486955520000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host71 tags6).trans Erdos23Certificate90H8Core.number71_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host71 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host71 tags6).trans Erdos23Certificate90H8Core.number71_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host71 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host71 tags6).trans Erdos23Certificate90H8Core.number71_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host71 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host71 tags6).trans Erdos23Certificate90H8Core.number71_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host71 = -1729868256758974512660480000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host71 tags6).trans Erdos23Certificate90H8Core.number71_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host71 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host71 Erdos23Certificate90H8Core.tags71_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host71 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number71_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host71 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host71 Erdos23Certificate90H8Core.tags71_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host71 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number71_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host71 = -14361278193727104052444148799897600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host71 Erdos23Certificate90H8Core.tags71_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host71 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number71_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host71 = -2126027897372630218982739774219878400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host71 Erdos23Certificate90H8Core.tags71_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host71 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number71_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host71 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host71 Erdos23Certificate90H8Core.tags71_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host71 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number71_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host71 = 15061573199844497312324054444851200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host71 Erdos23Certificate90H8Core.tags71_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host71 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number71_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host71 = -12321446196861999170329711042429378560 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host71 Erdos23Certificate90H8Core.tags71_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host71 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number71_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host71 = 474835363668921251692403416487116800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host71 Erdos23Certificate90H8Core.tags71_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host71 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number71_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host71 = -650919331892091397019428294859243520 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host71 Erdos23Certificate90H8Core.tags71_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host71 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number71_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host71 = -147807027415145540397890720495001600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host71 Erdos23Certificate90H8Core.tags71_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host71 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number71_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host71 = 198732860107472170566909016827494400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host71 Erdos23Certificate90H8Core.tags71_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host71 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number71_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host71 = 15429530540736632545505280000000000000 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host71 = -180442063789450651761230061258624000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost71
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host71 = -263518150419292595359554302561280 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host71).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked72 : score (matrix 8 0x113) < 0 := by
  have padded : Erdos23Certificate90H8Core.host72 = matrix 8 0x113 :=
    Erdos23Certificate90H8.padded_eq 0x113 Erdos23Certificate90H8Core.padding72 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host72 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host72 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags72_2, Erdos23Certificate90H8Core.tagOK72_2, Erdos23Certificate90H8Core.tagLabel72_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host72 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags72_3, Erdos23Certificate90H8Core.tagOK72_3, Erdos23Certificate90H8Core.tagLabel72_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host72 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags72_4, Erdos23Certificate90H8Core.tagOK72_4, Erdos23Certificate90H8Core.tagLabel72_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host72 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags72_5, Erdos23Certificate90H8Core.tagOK72_5, Erdos23Certificate90H8Core.tagLabel72_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host72 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags72_6, Erdos23Certificate90H8Core.tagOK72_6, Erdos23Certificate90H8Core.tagLabel72_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host72 = -1341886821158481282736128000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host72 tags4 tags5).trans Erdos23Certificate90H8Core.number72_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host72 = 297844721241654343680000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host72 Erdos23Certificate90H8Core.tags72_5 Erdos23Certificate90H8Core.tagOK72_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host72 tags5).trans (hs.trans Erdos23Certificate90H8Core.number72_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host72 = 12122769152294143551774720000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host72 tags6).trans Erdos23Certificate90H8Core.number72_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host72 = -2401703292610541504471040000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host72 tags6).trans Erdos23Certificate90H8Core.number72_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host72 = 1986411314900276583137280000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host72 tags6).trans Erdos23Certificate90H8Core.number72_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host72 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host72 tags6).trans Erdos23Certificate90H8Core.number72_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host72 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host72 tags6).trans Erdos23Certificate90H8Core.number72_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host72 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host72 tags6).trans Erdos23Certificate90H8Core.number72_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host72 = 2138693714594398663511040000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host72 tags6).trans Erdos23Certificate90H8Core.number72_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host72 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host72 Erdos23Certificate90H8Core.tags72_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host72 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number72_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host72 = -548991265918107125733633875686809600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host72 Erdos23Certificate90H8Core.tags72_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host72 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number72_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host72 = -37220309235421423145484623747481600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host72 Erdos23Certificate90H8Core.tags72_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host72 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number72_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host72 = -3977107961614039957084580138208399360 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host72 Erdos23Certificate90H8Core.tags72_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host72 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number72_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host72 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host72 Erdos23Certificate90H8Core.tags72_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host72 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number72_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host72 = -57123014238778058457471866573107200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host72 Erdos23Certificate90H8Core.tags72_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host72 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number72_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host72 = -5815035233763253938614052493342801920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host72 Erdos23Certificate90H8Core.tags72_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host72 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number72_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host72 = -215327911176904277357412233011200000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host72 Erdos23Certificate90H8Core.tags72_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host72 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number72_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host72 = 40315511114620269167105577739837440 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host72 Erdos23Certificate90H8Core.tags72_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host72 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number72_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host72 = 141795428449370598794297906544844800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host72 Erdos23Certificate90H8Core.tags72_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host72 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number72_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host72 = 29167659566385650699484087336960000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host72 Erdos23Certificate90H8Core.tags72_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host72 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number72_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host72 = -2875643617272757692641280000000000000 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host72 = 512778365361855652943348556191654400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost72
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host72 = -263559465579946533807102756503040 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host72).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked73 : score (matrix 8 0x2113) < 0 := by
  have padded : Erdos23Certificate90H8Core.host73 = matrix 8 0x2113 :=
    Erdos23Certificate90H8.padded_eq 0x2113 Erdos23Certificate90H8Core.padding73 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host73 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host73 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags73_2, Erdos23Certificate90H8Core.tagOK73_2, Erdos23Certificate90H8Core.tagLabel73_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host73 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags73_3, Erdos23Certificate90H8Core.tagOK73_3, Erdos23Certificate90H8Core.tagLabel73_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host73 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags73_4, Erdos23Certificate90H8Core.tagOK73_4, Erdos23Certificate90H8Core.tagLabel73_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host73 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags73_5, Erdos23Certificate90H8Core.tagOK73_5, Erdos23Certificate90H8Core.tagLabel73_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host73 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags73_6, Erdos23Certificate90H8Core.tagOK73_6, Erdos23Certificate90H8Core.tagLabel73_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host73 = -590321387430181835366400000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host73 tags4 tags5).trans Erdos23Certificate90H8Core.number73_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host73 = 146764065539365908480000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host73 Erdos23Certificate90H8Core.tags73_5 Erdos23Certificate90H8Core.tagOK73_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host73 tags5).trans (hs.trans Erdos23Certificate90H8Core.number73_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host73 = -4981508527791017177303040000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host73 tags6).trans Erdos23Certificate90H8Core.number73_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host73 = 3367126628531504213760000000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host73 tags6).trans Erdos23Certificate90H8Core.number73_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host73 = 1648268138168035161845760000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host73 tags6).trans Erdos23Certificate90H8Core.number73_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host73 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host73 tags6).trans Erdos23Certificate90H8Core.number73_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host73 = 164918234744941261731840000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host73 tags6).trans Erdos23Certificate90H8Core.number73_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host73 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host73 tags6).trans Erdos23Certificate90H8Core.number73_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host73 = 3059672307006486444134400000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host73 tags6).trans Erdos23Certificate90H8Core.number73_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host73 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host73 Erdos23Certificate90H8Core.tags73_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host73 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number73_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host73 = -189843744313595322878395267425669120 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host73 Erdos23Certificate90H8Core.tags73_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host73 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number73_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host73 = -60142739959913655011086753372569600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host73 Erdos23Certificate90H8Core.tags73_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host73 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number73_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host73 = -2425844160354554051342385025661091840 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host73 Erdos23Certificate90H8Core.tags73_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host73 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number73_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host73 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host73 Erdos23Certificate90H8Core.tags73_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host73 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number73_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host73 = -73166785219214853812377220824473600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host73 Erdos23Certificate90H8Core.tags73_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host73 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number73_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host73 = -1001504433398889363521721526945013760 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host73 Erdos23Certificate90H8Core.tags73_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host73 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number73_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host73 = -175418595300964187852998300980264960 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host73 Erdos23Certificate90H8Core.tags73_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host73 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number73_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host73 = 145497890113778647943035801746954240 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host73 Erdos23Certificate90H8Core.tags73_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host73 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number73_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host73 = 149655101691177571342434165127065600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host73 Erdos23Certificate90H8Core.tags73_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host73 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number73_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host73 = -4963733784141274448895898268467200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host73 Erdos23Certificate90H8Core.tags73_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host73 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number73_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host73 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host73 = 820548296296359351180462325607961600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost73
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host73 = -263445460823161119367700995568640 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host73).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked74 : score (matrix 8 0x82113) < 0 := by
  have padded : Erdos23Certificate90H8Core.host74 = matrix 8 0x82113 :=
    Erdos23Certificate90H8.padded_eq 0x82113 Erdos23Certificate90H8Core.padding74 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host74 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host74 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags74_2, Erdos23Certificate90H8Core.tagOK74_2, Erdos23Certificate90H8Core.tagLabel74_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host74 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags74_3, Erdos23Certificate90H8Core.tagOK74_3, Erdos23Certificate90H8Core.tagLabel74_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host74 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags74_4, Erdos23Certificate90H8Core.tagOK74_4, Erdos23Certificate90H8Core.tagLabel74_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host74 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags74_5, Erdos23Certificate90H8Core.tagOK74_5, Erdos23Certificate90H8Core.tagLabel74_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host74 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags74_6, Erdos23Certificate90H8Core.tagOK74_6, Erdos23Certificate90H8Core.tagLabel74_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host74 = -204280611754148877201408000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host74 tags4 tags5).trans Erdos23Certificate90H8Core.number74_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host74 = 64748852443837900800000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host74 Erdos23Certificate90H8Core.tags74_5 Erdos23Certificate90H8Core.tagOK74_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host74 tags5).trans (hs.trans Erdos23Certificate90H8Core.number74_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host74 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host74 tags6).trans Erdos23Certificate90H8Core.number74_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host74 = 1049654292093496864051200000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host74 tags6).trans Erdos23Certificate90H8Core.number74_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host74 = 838737317349722663481812738895360000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host74 tags6).trans Erdos23Certificate90H8Core.number74_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host74 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host74 tags6).trans Erdos23Certificate90H8Core.number74_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host74 = 295281474812915608765440000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host74 tags6).trans Erdos23Certificate90H8Core.number74_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host74 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host74 tags6).trans Erdos23Certificate90H8Core.number74_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host74 = -908104006643466051273483362764800000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host74 tags6).trans Erdos23Certificate90H8Core.number74_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host74 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host74 Erdos23Certificate90H8Core.tags74_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host74 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number74_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host74 = 262774651612392155347523805155051520 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host74 Erdos23Certificate90H8Core.tags74_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host74 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number74_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host74 = -83065170684405886876688882997657600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host74 Erdos23Certificate90H8Core.tags74_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host74 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number74_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host74 = -1446079610497222817652811335334686720 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host74 Erdos23Certificate90H8Core.tags74_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host74 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number74_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host74 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host74 Erdos23Certificate90H8Core.tags74_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host74 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number74_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host74 = -104931227731131700922225949626880000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host74 Erdos23Certificate90H8Core.tags74_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host74 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number74_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host74 = -505695547901914517134445580212428800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host74 Erdos23Certificate90H8Core.tags74_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host74 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number74_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host74 = 76897419047677808011843452064235520 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host74 Erdos23Certificate90H8Core.tags74_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host74 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number74_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host74 = -70388853691540499648889896938675200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host74 Erdos23Certificate90H8Core.tags74_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host74 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number74_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host74 = -6650087110570168329375860942131200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host74 Erdos23Certificate90H8Core.tags74_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host74 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number74_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host74 = 37896109665964966204379775339724800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host74 Erdos23Certificate90H8Core.tags74_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host74 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number74_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host74 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host74 = 702941866375729138545170435221785600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost74
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host74 = -263132612663413831958662141102080 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host74).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
