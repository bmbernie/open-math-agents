import Erdos23Certificate90H8BlockAssembly
import Erdos23Certificate90H8HostPadding
import Erdos23Certificate90H8CoreHost105Pairs
import Erdos23Certificate90H8CoreHost105Grams
import Erdos23Certificate90H8WideWindow105
import Erdos23Certificate90H8CoreHost106Pairs
import Erdos23Certificate90H8CoreHost106Grams
import Erdos23Certificate90H8CoreHost107Pairs
import Erdos23Certificate90H8CoreHost107Grams
import Erdos23Certificate90H8CoreHost108Pairs
import Erdos23Certificate90H8CoreHost108Grams
import Erdos23Certificate90H8CoreHost109Pairs
import Erdos23Certificate90H8CoreHost109Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked105 : score (matrix 8 0x66113) < 0 := by
  have padded : Erdos23Certificate90H8Core.host105 = matrix 8 0x66113 :=
    Erdos23Certificate90H8.padded_eq 0x66113 Erdos23Certificate90H8Core.padding105 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host105 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host105 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags105_2, Erdos23Certificate90H8Core.tagOK105_2, Erdos23Certificate90H8Core.tagLabel105_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host105 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags105_3, Erdos23Certificate90H8Core.tagOK105_3, Erdos23Certificate90H8Core.tagLabel105_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host105 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags105_4, Erdos23Certificate90H8Core.tagOK105_4, Erdos23Certificate90H8Core.tagLabel105_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host105 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags105_5, Erdos23Certificate90H8Core.tagOK105_5, Erdos23Certificate90H8Core.tagLabel105_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host105 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags105_6, Erdos23Certificate90H8Core.tagOK105_6, Erdos23Certificate90H8Core.tagLabel105_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host105 = 912937403298164884383744000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host105 tags4 tags5).trans Erdos23Certificate90H8Core.number105_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host105 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host105 Erdos23Certificate90H8Core.tags105_5 Erdos23Certificate90H8Core.tagOK105_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host105 tags5).trans (hs.trans Erdos23Certificate90H8Core.number105_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host105 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host105 tags6).trans Erdos23Certificate90H8Core.number105_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host105 = -677882617174469362360320000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host105 tags6).trans Erdos23Certificate90H8Core.number105_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host105 = 346986511982877513922560000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host105 tags6).trans Erdos23Certificate90H8Core.number105_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host105 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host105 tags6).trans Erdos23Certificate90H8Core.number105_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host105 = -613812208174576713308160000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host105 tags6).trans Erdos23Certificate90H8Core.number105_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host105 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host105 tags6).trans Erdos23Certificate90H8Core.number105_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host105 = 198155990582143682457600000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host105 tags6).trans Erdos23Certificate90H8Core.number105_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host105 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host105 Erdos23Certificate90H8Core.tags105_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host105 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number105_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host105 = -248982553063542003426409007645061120 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host105 Erdos23Certificate90H8Core.tags105_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host105 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number105_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host105 = -69829668658374116097958189557350400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host105 Erdos23Certificate90H8Core.tags105_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host105 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number105_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host105 = 70596775607227408437396057925263360 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host105 Erdos23Certificate90H8Core.tags105_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host105 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number105_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host105 = 92465437547401596867306192673382400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host105 Erdos23Certificate90H8Core.tags105_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host105 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number105_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host105 = -45280926217517817508247283308236800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host105 Erdos23Certificate90H8Core.tags105_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host105 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number105_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host105 = -362208537964873733043996201068789760 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host105 Erdos23Certificate90H8Core.tags105_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host105 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number105_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host105 = 315187425064912680146140153388974080 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host105 Erdos23Certificate90H8Core.tags105_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host105 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number105_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host105 = 149753301627435435324662943786485760 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host105 Erdos23Certificate90H8Core.tags105_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host105 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number105_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host105 = -292211605854229550690269276430745600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host105 Erdos23Certificate90H8Core.tags105_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host105 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number105_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host105 = 279087764437057594369858465893580800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host105 Erdos23Certificate90H8Core.tags105_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host105 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number105_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host105 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host105 = -55225765177259342347868474782771200 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost105
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host105 = -263272137621842873960619125268480 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host105).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked106 : score (matrix 8 0x266113) < 0 := by
  have padded : Erdos23Certificate90H8Core.host106 = matrix 8 0x266113 :=
    Erdos23Certificate90H8.padded_eq 0x266113 Erdos23Certificate90H8Core.padding106 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host106 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host106 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags106_2, Erdos23Certificate90H8Core.tagOK106_2, Erdos23Certificate90H8Core.tagLabel106_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host106 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags106_3, Erdos23Certificate90H8Core.tagOK106_3, Erdos23Certificate90H8Core.tagLabel106_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host106 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags106_4, Erdos23Certificate90H8Core.tagOK106_4, Erdos23Certificate90H8Core.tagLabel106_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host106 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags106_5, Erdos23Certificate90H8Core.tagOK106_5, Erdos23Certificate90H8Core.tagLabel106_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host106 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags106_6, Erdos23Certificate90H8Core.tagOK106_6, Erdos23Certificate90H8Core.tagLabel106_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host106 = -290521810195169820309504000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host106 tags4 tags5).trans Erdos23Certificate90H8Core.number106_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host106 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host106 Erdos23Certificate90H8Core.tags106_5 Erdos23Certificate90H8Core.tagOK106_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host106 tags5).trans (hs.trans Erdos23Certificate90H8Core.number106_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host106 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host106 tags6).trans Erdos23Certificate90H8Core.number106_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host106 = -130946072010253210529280000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host106 tags6).trans Erdos23Certificate90H8Core.number106_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host106 = 470119362648909562068480000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host106 tags6).trans Erdos23Certificate90H8Core.number106_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host106 = 1675777192915342424624640000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host106 tags6).trans Erdos23Certificate90H8Core.number106_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host106 = 84155420383848821145600000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host106 tags6).trans Erdos23Certificate90H8Core.number106_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host106 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host106 tags6).trans Erdos23Certificate90H8Core.number106_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host106 = -190764292270300749346221647557632000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host106 tags6).trans Erdos23Certificate90H8Core.number106_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host106 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host106 Erdos23Certificate90H8Core.tags106_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host106 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number106_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host106 = 53916858860358926236396275995351040 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host106 Erdos23Certificate90H8Core.tags106_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host106 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number106_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host106 = -7977397504917577846479148774195200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host106 Erdos23Certificate90H8Core.tags106_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host106 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number106_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host106 = -657526268613622907164412960886435840 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host106 Erdos23Certificate90H8Core.tags106_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host106 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number106_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host106 = -97880627785130532635129641387376640 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host106 Erdos23Certificate90H8Core.tags106_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host106 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number106_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host106 = -16348374109818515021772477757132800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host106 Erdos23Certificate90H8Core.tags106_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host106 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number106_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host106 = -310916101105150161945899896319201280 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host106 Erdos23Certificate90H8Core.tags106_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host106 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number106_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host106 = 175078400337568251296718358774394880 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host106 Erdos23Certificate90H8Core.tags106_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host106 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number106_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host106 = -29514795971486893757449351697064960 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host106 Erdos23Certificate90H8Core.tags106_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host106 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number106_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host106 = -47308465462651142194808418908160000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host106 Erdos23Certificate90H8Core.tags106_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host106 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number106_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host106 = 31985228287329824991944881225728000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host106 Erdos23Certificate90H8Core.tags106_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host106 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number106_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host106 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host106 = -711591205194760231881570512738995200 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost106
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host106 = -262946789903932268748540030720000 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host106).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked107 : score (matrix 8 0x866113) < 0 := by
  have padded : Erdos23Certificate90H8Core.host107 = matrix 8 0x866113 :=
    Erdos23Certificate90H8.padded_eq 0x866113 Erdos23Certificate90H8Core.padding107 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host107 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host107 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags107_2, Erdos23Certificate90H8Core.tagOK107_2, Erdos23Certificate90H8Core.tagLabel107_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host107 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags107_3, Erdos23Certificate90H8Core.tagOK107_3, Erdos23Certificate90H8Core.tagLabel107_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host107 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags107_4, Erdos23Certificate90H8Core.tagOK107_4, Erdos23Certificate90H8Core.tagLabel107_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host107 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags107_5, Erdos23Certificate90H8Core.tagOK107_5, Erdos23Certificate90H8Core.tagLabel107_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host107 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags107_6, Erdos23Certificate90H8Core.tagOK107_6, Erdos23Certificate90H8Core.tagLabel107_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host107 = 1246643226268925902534656000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host107 tags4 tags5).trans Erdos23Certificate90H8Core.number107_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host107 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host107 Erdos23Certificate90H8Core.tags107_5 Erdos23Certificate90H8Core.tagOK107_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host107 tags5).trans (hs.trans Erdos23Certificate90H8Core.number107_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host107 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host107 tags6).trans Erdos23Certificate90H8Core.number107_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host107 = -647211330417208244244480000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host107 tags6).trans Erdos23Certificate90H8Core.number107_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host107 = -82309885096391010938880000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host107 tags6).trans Erdos23Certificate90H8Core.number107_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host107 = -530316363957196942540800000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host107 tags6).trans Erdos23Certificate90H8Core.number107_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host107 = 124193181564463710504960000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host107 tags6).trans Erdos23Certificate90H8Core.number107_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host107 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host107 tags6).trans Erdos23Certificate90H8Core.number107_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host107 = -36119053944664974581760000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host107 tags6).trans Erdos23Certificate90H8Core.number107_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host107 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host107 Erdos23Certificate90H8Core.tags107_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host107 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number107_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host107 = -43372400104961904470746345142353920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host107 Erdos23Certificate90H8Core.tags107_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host107 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number107_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host107 = -61888861727676475413222886244352000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host107 Erdos23Certificate90H8Core.tags107_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host107 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number107_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host107 = 107277609609576434886440757417492480 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host107 Erdos23Certificate90H8Core.tags107_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host107 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number107_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host107 = -97561128861135121596808585702748160 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host107 Erdos23Certificate90H8Core.tags107_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host107 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number107_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host107 = 4559703263683442329766083011993600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host107 Erdos23Certificate90H8Core.tags107_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host107 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number107_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host107 = 157684422857273239102842916028989440 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host107 Erdos23Certificate90H8Core.tags107_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host107 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number107_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host107 = 434951301590592795186010504299048960 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host107 Erdos23Certificate90H8Core.tags107_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host107 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number107_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host107 = -18777302837949303469755461575111680 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host107 Erdos23Certificate90H8Core.tags107_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host107 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number107_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host107 = -37566541424871034731309682654156800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host107 Erdos23Certificate90H8Core.tags107_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host107 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number107_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host107 = -231772816518556092460920324204134400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host107 Erdos23Certificate90H8Core.tags107_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host107 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number107_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host107 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host107 = -288676672772542128991350424169625600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost107
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host107 = -262912508637708895357448934958080 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host107).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked108 : score (matrix 8 0x1866113) < 0 := by
  have padded : Erdos23Certificate90H8Core.host108 = matrix 8 0x1866113 :=
    Erdos23Certificate90H8.padded_eq 0x1866113 Erdos23Certificate90H8Core.padding108 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host108 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host108 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags108_2, Erdos23Certificate90H8Core.tagOK108_2, Erdos23Certificate90H8Core.tagLabel108_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host108 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags108_3, Erdos23Certificate90H8Core.tagOK108_3, Erdos23Certificate90H8Core.tagLabel108_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host108 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags108_4, Erdos23Certificate90H8Core.tagOK108_4, Erdos23Certificate90H8Core.tagLabel108_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host108 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags108_5, Erdos23Certificate90H8Core.tagOK108_5, Erdos23Certificate90H8Core.tagLabel108_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host108 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags108_6, Erdos23Certificate90H8Core.tagOK108_6, Erdos23Certificate90H8Core.tagLabel108_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host108 = 1159914728405807379726336000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host108 tags4 tags5).trans Erdos23Certificate90H8Core.number108_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host108 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host108 Erdos23Certificate90H8Core.tags108_5 Erdos23Certificate90H8Core.tagOK108_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host108 tags5).trans (hs.trans Erdos23Certificate90H8Core.number108_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host108 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host108 tags6).trans Erdos23Certificate90H8Core.number108_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host108 = -616540043659947126128640000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host108 tags6).trans Erdos23Certificate90H8Core.number108_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host108 = 819512475465801205186560000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host108 tags6).trans Erdos23Certificate90H8Core.number108_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host108 = -149239246360029502279680000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host108 tags6).trans Erdos23Certificate90H8Core.number108_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host108 = -1079267846781275847843840000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host108 tags6).trans Erdos23Certificate90H8Core.number108_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host108 = -1505608013829972254146560000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host108 tags6).trans Erdos23Certificate90H8Core.number108_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host108 = -442669813547966016122880000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host108 tags6).trans Erdos23Certificate90H8Core.number108_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host108 = 618376531589817241438667967813550080 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host108 Erdos23Certificate90H8Core.tags108_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host108 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number108_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host108 = -591584814092610747353562822337351680 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host108 Erdos23Certificate90H8Core.tags108_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host108 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number108_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host108 = -66869856308134626817689762516172800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host108 Erdos23Certificate90H8Core.tags108_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host108 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number108_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host108 = 1681075318427994922252327446308536320 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host108 Erdos23Certificate90H8Core.tags108_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host108 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number108_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host108 = -94728330587921215906065010513182720 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host108 Erdos23Certificate90H8Core.tags108_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host108 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number108_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host108 = -133635640288952335288113355878604800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host108 Erdos23Certificate90H8Core.tags108_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host108 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number108_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host108 = 37525802370028730444787019008122880 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host108 Erdos23Certificate90H8Core.tags108_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host108 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number108_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host108 = 1390158901475013556054764827433861120 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host108 Erdos23Certificate90H8Core.tags108_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host108 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number108_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host108 = 287418736474134666681739470202920960 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host108 Erdos23Certificate90H8Core.tags108_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host108 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number108_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host108 = 27850025761522448130209070898790400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host108 Erdos23Certificate90H8Core.tags108_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host108 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number108_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host108 = -438700449674426391178693229504102400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host108 Erdos23Certificate90H8Core.tags108_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host108 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number108_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host108 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host108 = -903251505896022081206680466439168000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost108
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host108 = -263041057137994357012845522800640 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host108).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked109 : score (matrix 8 0x8066113) < 0 := by
  have padded : Erdos23Certificate90H8Core.host109 = matrix 8 0x8066113 :=
    Erdos23Certificate90H8.padded_eq 0x8066113 Erdos23Certificate90H8Core.padding109 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host109 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host109 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags109_2, Erdos23Certificate90H8Core.tagOK109_2, Erdos23Certificate90H8Core.tagLabel109_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host109 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags109_3, Erdos23Certificate90H8Core.tagOK109_3, Erdos23Certificate90H8Core.tagLabel109_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host109 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags109_4, Erdos23Certificate90H8Core.tagOK109_4, Erdos23Certificate90H8Core.tagLabel109_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host109 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags109_5, Erdos23Certificate90H8Core.tagOK109_5, Erdos23Certificate90H8Core.tagLabel109_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host109 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags109_6, Erdos23Certificate90H8Core.tagOK109_6, Erdos23Certificate90H8Core.tagLabel109_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host109 = -842815124872385477750784000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host109 tags4 tags5).trans Erdos23Certificate90H8Core.number109_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host109 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host109 Erdos23Certificate90H8Core.tags109_5 Erdos23Certificate90H8Core.tagOK109_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host109 tags5).trans (hs.trans Erdos23Certificate90H8Core.number109_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host109 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host109 tags6).trans Erdos23Certificate90H8Core.number109_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host109 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host109 tags6).trans Erdos23Certificate90H8Core.number109_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host109 = -17923497564366315694080000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host109 tags6).trans Erdos23Certificate90H8Core.number109_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host109 = -844405571702583099191273758258176000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host109 tags6).trans Erdos23Certificate90H8Core.number109_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host109 = -733694273183993645905920000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host109 tags6).trans Erdos23Certificate90H8Core.number109_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host109 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host109 tags6).trans Erdos23Certificate90H8Core.number109_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host109 = 412145770442590597754880000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host109 tags6).trans Erdos23Certificate90H8Core.number109_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host109 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host109 Erdos23Certificate90H8Core.tags109_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host109 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number109_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host109 = -23653737738378133132300246721064960 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host109 Erdos23Certificate90H8Core.tags109_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host109 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number109_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host109 = -10902578395451857814113821543628800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host109 Erdos23Certificate90H8Core.tags109_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host109 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number109_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host109 = 652361931602826545628938346709893120 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host109 Erdos23Certificate90H8Core.tags109_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host109 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number109_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host109 = 21535824390823758605955473578229760 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host109 Erdos23Certificate90H8Core.tags109_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host109 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number109_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host109 = 25272631480163686476574285152460800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host109 Erdos23Certificate90H8Core.tags109_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host109 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number109_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host109 = 1067857612255522654283714751616942080 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host109 Erdos23Certificate90H8Core.tags109_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host109 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number109_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host109 = 53706014983794063796741715398041600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host109 Erdos23Certificate90H8Core.tags109_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host109 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number109_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host109 = -12504280320125680077767198405283840 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host109 Erdos23Certificate90H8Core.tags109_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host109 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number109_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host109 = 67819681457417589628712838688972800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host109 Erdos23Certificate90H8Core.tags109_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host109 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number109_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host109 = 139309868695451845481925502471372800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host109 Erdos23Certificate90H8Core.tags109_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host109 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number109_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host109 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host109 = 45626668764304855491579504255897600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost109
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host109 = -263059704388612417216607056343040 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host109).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
