import Erdos23Certificate90H8BlockAssembly
import Erdos23Certificate90H8HostPadding
import Erdos23Certificate90H8CoreHost330Pairs
import Erdos23Certificate90H8CoreHost330Grams
import Erdos23Certificate90H8WideWindow330
import Erdos23Certificate90H8CoreHost331Pairs
import Erdos23Certificate90H8CoreHost331Grams
import Erdos23Certificate90H8CoreHost332Pairs
import Erdos23Certificate90H8CoreHost332Grams
import Erdos23Certificate90H8CoreHost333Pairs
import Erdos23Certificate90H8CoreHost333Grams
import Erdos23Certificate90H8CoreHost334Pairs
import Erdos23Certificate90H8CoreHost334Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked330 : score (matrix 8 0x10099b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host330 = matrix 8 0x10099b3 :=
    Erdos23Certificate90H8.padded_eq 0x10099b3 Erdos23Certificate90H8Core.padding330 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host330 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host330 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags330_2, Erdos23Certificate90H8Core.tagOK330_2, Erdos23Certificate90H8Core.tagLabel330_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host330 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags330_3, Erdos23Certificate90H8Core.tagOK330_3, Erdos23Certificate90H8Core.tagLabel330_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host330 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags330_4, Erdos23Certificate90H8Core.tagOK330_4, Erdos23Certificate90H8Core.tagLabel330_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host330 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags330_5, Erdos23Certificate90H8Core.tagOK330_5, Erdos23Certificate90H8Core.tagLabel330_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host330 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags330_6, Erdos23Certificate90H8Core.tagOK330_6, Erdos23Certificate90H8Core.tagLabel330_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host330 = 957134658558249436446720000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host330 tags4 tags5).trans Erdos23Certificate90H8Core.number330_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host330 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host330 Erdos23Certificate90H8Core.tags330_5 Erdos23Certificate90H8Core.tagOK330_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host330 tags5).trans (hs.trans Erdos23Certificate90H8Core.number330_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host330 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host330 tags6).trans Erdos23Certificate90H8Core.number330_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host330 = -616540043659947126128640000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host330 tags6).trans Erdos23Certificate90H8Core.number330_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host330 = -645366207847708288942611562828800000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host330 tags6).trans Erdos23Certificate90H8Core.number330_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host330 = -568730042886306675897509835340800000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host330 tags6).trans Erdos23Certificate90H8Core.number330_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host330 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host330 tags6).trans Erdos23Certificate90H8Core.number330_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host330 = 730496098037938517534460342878208000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host330 tags6).trans Erdos23Certificate90H8Core.number330_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host330 = -123344134356141816606720000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host330 tags6).trans Erdos23Certificate90H8Core.number330_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host330 = 991709264051266633761588806000885760 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host330 Erdos23Certificate90H8Core.tags330_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host330 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number330_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host330 = 253576798585982701030656752639569920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host330 Erdos23Certificate90H8Core.tags330_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host330 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number330_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host330 = 56554287163880199493329220858675200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host330 Erdos23Certificate90H8Core.tags330_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host330 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number330_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host330 = -1430186603029484385701916193940766720 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host330 Erdos23Certificate90H8Core.tags330_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host330 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number330_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host330 = -203014715236739048205932897734778880 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host330 Erdos23Certificate90H8Core.tags330_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host330 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number330_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host330 = 81416496325429597089737200370688000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host330 Erdos23Certificate90H8Core.tags330_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host330 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number330_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host330 = 138041532493804043439610877578690560 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host330 Erdos23Certificate90H8Core.tags330_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host330 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number330_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host330 = 298624834791151585088460862396170240 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host330 Erdos23Certificate90H8Core.tags330_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host330 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number330_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host330 = 236907466788468804197998676578652160 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host330 Erdos23Certificate90H8Core.tags330_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host330 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number330_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host330 = 37994755661094029181303828780748800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host330 Erdos23Certificate90H8Core.tags330_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host330 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number330_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host330 = -564240746370716880158256348325478400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host330 Erdos23Certificate90H8Core.tags330_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host330 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number330_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host330 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host330 = 368703203612888806439119915597516800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost330
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host330 = -263097316889867938600354490818560 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host330).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked331 : score (matrix 8 0x80099b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host331 = matrix 8 0x80099b3 :=
    Erdos23Certificate90H8.padded_eq 0x80099b3 Erdos23Certificate90H8Core.padding331 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host331 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host331 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags331_2, Erdos23Certificate90H8Core.tagOK331_2, Erdos23Certificate90H8Core.tagLabel331_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host331 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags331_3, Erdos23Certificate90H8Core.tagOK331_3, Erdos23Certificate90H8Core.tagLabel331_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host331 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags331_4, Erdos23Certificate90H8Core.tagOK331_4, Erdos23Certificate90H8Core.tagLabel331_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host331 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags331_5, Erdos23Certificate90H8Core.tagOK331_5, Erdos23Certificate90H8Core.tagLabel331_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host331 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags331_6, Erdos23Certificate90H8Core.tagOK331_6, Erdos23Certificate90H8Core.tagLabel331_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host331 = -1475598932918804930632704000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host331 tags4 tags5).trans Erdos23Certificate90H8Core.number331_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host331 = 30216131140457687040000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host331 Erdos23Certificate90H8Core.tags331_5 Erdos23Certificate90H8Core.tagOK331_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host331 tags5).trans (hs.trans Erdos23Certificate90H8Core.number331_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host331 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host331 tags6).trans Erdos23Certificate90H8Core.number331_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host331 = -1938521845004218075376741918020608000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host331 tags6).trans Erdos23Certificate90H8Core.number331_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host331 = -123918217056320746752000000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host331 tags6).trans Erdos23Certificate90H8Core.number331_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host331 = 1958351080864902524244437646901248000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host331 tags6).trans Erdos23Certificate90H8Core.number331_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host331 = -507728154238714195315900082224128000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host331 tags6).trans Erdos23Certificate90H8Core.number331_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host331 = 1316514081962064482371067376218112000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host331 tags6).trans Erdos23Certificate90H8Core.number331_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host331 = -288612284784659562101760000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host331 tags6).trans Erdos23Certificate90H8Core.number331_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host331 = 1695617503913333692407145316974940160 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host331 Erdos23Certificate90H8Core.tags331_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host331 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number331_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host331 = 796792294689873064192846626186424320 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host331 Erdos23Certificate90H8Core.tags331_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host331 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number331_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host331 = -6224731926168984039416383723929600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host331 Erdos23Certificate90H8Core.tags331_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host331 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number331_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host331 = 388516522650679951946193168991825920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host331 Erdos23Certificate90H8Core.tags331_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host331 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number331_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host331 = 32919790959591573703125142818938880 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host331 Erdos23Certificate90H8Core.tags331_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host331 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number331_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host331 = -4878177350820866811913100204390400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host331 Erdos23Certificate90H8Core.tags331_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host331 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number331_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host331 = -302845106141759930551927166993448960 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host331 Erdos23Certificate90H8Core.tags331_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host331 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number331_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host331 = -1301327776689904932863375424892354560 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host331 Erdos23Certificate90H8Core.tags331_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host331 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number331_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host331 = -212803363002494189617419406609244160 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host331 Erdos23Certificate90H8Core.tags331_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host331 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number331_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host331 = -105995562587822072132906364589363200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host331 Erdos23Certificate90H8Core.tags331_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host331 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number331_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host331 = 218799871088865599720030886140313600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host331 Erdos23Certificate90H8Core.tags331_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host331 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number331_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host331 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host331 = -169536146919625069691000072242694400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost331
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host331 = -263021351544980262217755268358400 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host331).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked332 : score (matrix 8 0x119b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host332 = matrix 8 0x119b3 :=
    Erdos23Certificate90H8.padded_eq 0x119b3 Erdos23Certificate90H8Core.padding332 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host332 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host332 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags332_2, Erdos23Certificate90H8Core.tagOK332_2, Erdos23Certificate90H8Core.tagLabel332_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host332 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags332_3, Erdos23Certificate90H8Core.tagOK332_3, Erdos23Certificate90H8Core.tagLabel332_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host332 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags332_4, Erdos23Certificate90H8Core.tagOK332_4, Erdos23Certificate90H8Core.tagLabel332_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host332 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags332_5, Erdos23Certificate90H8Core.tagOK332_5, Erdos23Certificate90H8Core.tagLabel332_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host332 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags332_6, Erdos23Certificate90H8Core.tagOK332_6, Erdos23Certificate90H8Core.tagLabel332_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host332 = -49367111112901202632704000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host332 tags4 tags5).trans Erdos23Certificate90H8Core.number332_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host332 = -427342426129330145280000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host332 Erdos23Certificate90H8Core.tags332_5 Erdos23Certificate90H8Core.tagOK332_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host332 tags5).trans (hs.trans Erdos23Certificate90H8Core.number332_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host332 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host332 tags6).trans Erdos23Certificate90H8Core.number332_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host332 = -1062553532744983793310720000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host332 tags6).trans Erdos23Certificate90H8Core.number332_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host332 = -404796854108217448120320000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host332 tags6).trans Erdos23Certificate90H8Core.number332_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host332 = -1689878915443419857864112766040064000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host332 tags6).trans Erdos23Certificate90H8Core.number332_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host332 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host332 tags6).trans Erdos23Certificate90H8Core.number332_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host332 = -1705881099478362428158289374228992000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host332 tags6).trans Erdos23Certificate90H8Core.number332_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host332 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host332 tags6).trans Erdos23Certificate90H8Core.number332_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host332 = -444681304691898888599362900931358720 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host332 Erdos23Certificate90H8Core.tags332_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host332 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number332_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host332 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host332 Erdos23Certificate90H8Core.tags332_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host332 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number332_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host332 = -29764325365017000465522655759564800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host332 Erdos23Certificate90H8Core.tags332_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host332 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number332_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host332 = 1448377149951261739242769131309957120 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host332 Erdos23Certificate90H8Core.tags332_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host332 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number332_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host332 = -69262768438888703342540788620656640 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host332 Erdos23Certificate90H8Core.tags332_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host332 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number332_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host332 = 56438132030376919037075433039667200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host332 Erdos23Certificate90H8Core.tags332_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host332 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number332_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host332 = 2599756121455853780821453837992345600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host332 Erdos23Certificate90H8Core.tags332_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host332 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number332_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host332 = -753151902418916892300234794198630400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host332 Erdos23Certificate90H8Core.tags332_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host332 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number332_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host332 = 538164922151623929264858735501096960 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host332 Erdos23Certificate90H8Core.tags332_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host332 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number332_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host332 = 46225503147225379202928852536217600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host332 Erdos23Certificate90H8Core.tags332_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host332 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number332_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host332 = 343560488612294631901045453140787200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host332 Erdos23Certificate90H8Core.tags332_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host332 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number332_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host332 = -3032428746736996080122880000000000000 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host332 = 4636323368547058718468435627435289600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost332
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host332 = -263300773237342258120208823905280 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host332).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked333 : score (matrix 8 0x4119b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host333 = matrix 8 0x4119b3 :=
    Erdos23Certificate90H8.padded_eq 0x4119b3 Erdos23Certificate90H8Core.padding333 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host333 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host333 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags333_2, Erdos23Certificate90H8Core.tagOK333_2, Erdos23Certificate90H8Core.tagLabel333_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host333 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags333_3, Erdos23Certificate90H8Core.tagOK333_3, Erdos23Certificate90H8Core.tagLabel333_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host333 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags333_4, Erdos23Certificate90H8Core.tagOK333_4, Erdos23Certificate90H8Core.tagLabel333_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host333 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags333_5, Erdos23Certificate90H8Core.tagOK333_5, Erdos23Certificate90H8Core.tagLabel333_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host333 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags333_6, Erdos23Certificate90H8Core.tagOK333_6, Erdos23Certificate90H8Core.tagLabel333_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host333 = -708454747889396369326080000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host333 tags4 tags5).trans Erdos23Certificate90H8Core.number333_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host333 = -552523540854083420160000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host333 Erdos23Certificate90H8Core.tags333_5 Erdos23Certificate90H8Core.tagOK333_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host333 tags5).trans (hs.trans Erdos23Certificate90H8Core.number333_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host333 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host333 tags6).trans Erdos23Certificate90H8Core.number333_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host333 = -2206856008301632480235520000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host333 tags6).trans Erdos23Certificate90H8Core.number333_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host333 = 0 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host333 tags6).trans Erdos23Certificate90H8Core.number333_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host333 = -3134234561078527640616960000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host333 tags6).trans Erdos23Certificate90H8Core.number333_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host333 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host333 tags6).trans Erdos23Certificate90H8Core.number333_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host333 = -1596018673916840581030029282720768000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host333 tags6).trans Erdos23Certificate90H8Core.number333_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host333 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host333 tags6).trans Erdos23Certificate90H8Core.number333_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host333 = 3138393143966717423620929499249950720 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host333 Erdos23Certificate90H8Core.tags333_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host333 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number333_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host333 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host333 Erdos23Certificate90H8Core.tags333_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host333 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number333_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host333 = 478393301979545034016967162580172800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host333 Erdos23Certificate90H8Core.tags333_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host333 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number333_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host333 = -1911224642518380318849774713308446720 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host333 Erdos23Certificate90H8Core.tags333_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host333 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number333_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host333 = -934677073869191479465875935251660800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host333 Erdos23Certificate90H8Core.tags333_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host333 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number333_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host333 = 1420963345291354388232923827281715200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host333 Erdos23Certificate90H8Core.tags333_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host333 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number333_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host333 = -2602058754974751646781065617501388800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host333 Erdos23Certificate90H8Core.tags333_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host333 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number333_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host333 = 1652864675502772577416418380431360000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host333 Erdos23Certificate90H8Core.tags333_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host333 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number333_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host333 = 1475920576008574122034540080898928640 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host333 Erdos23Certificate90H8Core.tags333_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host333 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number333_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host333 = -421573659122607511648735996494336000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host333 Erdos23Certificate90H8Core.tags333_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host333 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number333_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host333 = 790896962747097981146141181090201600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host333 Erdos23Certificate90H8Core.tags333_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host333 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number333_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host333 = -3063785772629843757619200000000000000 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host333 = 8173712307371836885168166710299878400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost333
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host333 = -263122287356794097154703444392960 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host333).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked334 : score (matrix 8 0x8119b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host334 = matrix 8 0x8119b3 :=
    Erdos23Certificate90H8.padded_eq 0x8119b3 Erdos23Certificate90H8Core.padding334 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host334 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host334 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags334_2, Erdos23Certificate90H8Core.tagOK334_2, Erdos23Certificate90H8Core.tagLabel334_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host334 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags334_3, Erdos23Certificate90H8Core.tagOK334_3, Erdos23Certificate90H8Core.tagLabel334_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host334 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags334_4, Erdos23Certificate90H8Core.tagOK334_4, Erdos23Certificate90H8Core.tagLabel334_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host334 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags334_5, Erdos23Certificate90H8Core.tagOK334_5, Erdos23Certificate90H8Core.tagLabel334_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host334 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags334_6, Erdos23Certificate90H8Core.tagOK334_6, Erdos23Certificate90H8Core.tagLabel334_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host334 = -794809843016327728128000000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host334 tags4 tags5).trans Erdos23Certificate90H8Core.number334_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host334 = -552523540854083420160000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host334 Erdos23Certificate90H8Core.tags334_5 Erdos23Certificate90H8Core.tagOK334_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host334 tags5).trans (hs.trans Erdos23Certificate90H8Core.number334_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host334 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host334 tags6).trans Erdos23Certificate90H8Core.number334_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host334 = 493763004819095093913600000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host334 tags6).trans Erdos23Certificate90H8Core.number334_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host334 = 0 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host334 tags6).trans Erdos23Certificate90H8Core.number334_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host334 = -2410929967926984879513600000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host334 tags6).trans Erdos23Certificate90H8Core.number334_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host334 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host334 tags6).trans Erdos23Certificate90H8Core.number334_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host334 = -1596018673916840581030029282720768000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host334 tags6).trans Erdos23Certificate90H8Core.number334_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host334 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host334 tags6).trans Erdos23Certificate90H8Core.number334_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host334 = -657843359872340913695990372684021760 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host334 Erdos23Certificate90H8Core.tags334_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host334 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number334_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host334 = 1290395133685271283595497165739622400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host334 Erdos23Certificate90H8Core.tags334_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host334 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number334_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host334 = -22229132785285616291332703040307200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host334 Erdos23Certificate90H8Core.tags334_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host334 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number334_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host334 = -799851150288517070941612389511004160 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host334 Erdos23Certificate90H8Core.tags334_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host334 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number334_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host334 = -64618871287239903307297034691624960 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host334 Erdos23Certificate90H8Core.tags334_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host334 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number334_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host334 = -1117777366452860226635884836655104000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host334 Erdos23Certificate90H8Core.tags334_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host334 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number334_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host334 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host334 Erdos23Certificate90H8Core.tags334_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host334 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number334_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host334 = 2740140562897013778641477154668544000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host334 Erdos23Certificate90H8Core.tags334_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host334 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number334_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host334 = 23177795235543313257298768253337600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host334 Erdos23Certificate90H8Core.tags334_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host334 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number334_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host334 = -75409820077355066014977456930816000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host334 Erdos23Certificate90H8Core.tags334_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host334 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number334_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host334 = -201995445312728511089050963869696000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host334 Erdos23Certificate90H8Core.tags334_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host334 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number334_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host334 = -3063785772629843757619200000000000000 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host334 = 6810053316707384830705376615271321600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost334
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host334 = -263131076099374313725336170516480 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host334).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
