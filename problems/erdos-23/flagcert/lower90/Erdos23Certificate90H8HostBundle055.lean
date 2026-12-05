import Erdos23Certificate90H8BlockAssembly
import Erdos23Certificate90H8HostPadding
import Erdos23Certificate90H8CoreHost055Pairs
import Erdos23Certificate90H8CoreHost055Grams
import Erdos23Certificate90H8WideWindow045
import Erdos23Certificate90H8CoreHost056Pairs
import Erdos23Certificate90H8CoreHost056Grams
import Erdos23Certificate90H8CoreHost057Pairs
import Erdos23Certificate90H8CoreHost057Grams
import Erdos23Certificate90H8CoreHost058Pairs
import Erdos23Certificate90H8CoreHost058Grams
import Erdos23Certificate90H8CoreHost059Pairs
import Erdos23Certificate90H8CoreHost059Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked55 : score (matrix 8 0x82088b) < 0 := by
  have padded : Erdos23Certificate90H8Core.host55 = matrix 8 0x82088b :=
    Erdos23Certificate90H8.padded_eq 0x82088b Erdos23Certificate90H8Core.padding55 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host55 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host55 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags55_2, Erdos23Certificate90H8Core.tagOK55_2, Erdos23Certificate90H8Core.tagLabel55_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host55 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags55_3, Erdos23Certificate90H8Core.tagOK55_3, Erdos23Certificate90H8Core.tagLabel55_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host55 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags55_4, Erdos23Certificate90H8Core.tagOK55_4, Erdos23Certificate90H8Core.tagLabel55_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host55 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags55_5, Erdos23Certificate90H8Core.tagOK55_5, Erdos23Certificate90H8Core.tagLabel55_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host55 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags55_6, Erdos23Certificate90H8Core.tagOK55_6, Erdos23Certificate90H8Core.tagLabel55_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host55 = 351070050291258291130368000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host55 tags4 tags5).trans Erdos23Certificate90H8Core.number55_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host55 = -34532721303380213760000000000000000 := by
    exact (blockEq1 Erdos23Certificate90H8Core.host55 tags5).trans Erdos23Certificate90H8Core.number55_Pairs1
  have bb2 : block2 Erdos23Certificate90H8Core.host55 = -1476635571860420303861760000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host55 tags6).trans Erdos23Certificate90H8Core.number55_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host55 = 688960718050363117793280000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host55 tags6).trans Erdos23Certificate90H8Core.number55_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host55 = -255683082266535395241468740321280000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host55 tags6).trans Erdos23Certificate90H8Core.number55_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host55 = -1801203241888112001730560000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host55 tags6).trans Erdos23Certificate90H8Core.number55_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host55 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host55 tags6).trans Erdos23Certificate90H8Core.number55_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host55 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host55 tags6).trans Erdos23Certificate90H8Core.number55_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host55 = 4371280296556725863055360000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host55 tags6).trans Erdos23Certificate90H8Core.number55_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host55 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host55 Erdos23Certificate90H8Core.tags55_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host55 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number55_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host55 = 286217263868854035722392420453048320 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host55 Erdos23Certificate90H8Core.tags55_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host55 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number55_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host55 = 157465731103798785356174219093606400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host55 Erdos23Certificate90H8Core.tags55_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host55 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number55_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host55 = -1702792020746735593992845509901230080 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host55 Erdos23Certificate90H8Core.tags55_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host55 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number55_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host55 = 203926061247509823547145030116515840 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host55 Erdos23Certificate90H8Core.tags55_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host55 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number55_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host55 = 88978775562996429926063144519884800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host55 Erdos23Certificate90H8Core.tags55_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host55 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number55_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host55 = 456253750605874570456204298575503360 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host55 Erdos23Certificate90H8Core.tags55_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host55 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number55_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host55 = -73901788444016407536813326201241600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host55 Erdos23Certificate90H8Core.tags55_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host55 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number55_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host55 = -324759909968641316264547818318346240 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host55 Erdos23Certificate90H8Core.tags55_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host55 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number55_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host55 = -123220493754140636736413043921408000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host55 Erdos23Certificate90H8Core.tags55_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host55 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number55_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host55 = -69042708132057151512283466838835200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host55 Erdos23Certificate90H8Core.tags55_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host55 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number55_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host55 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host55 = -742643585192198349109059040401062400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost55
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host55 = -262476268856452758763833144844800 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host55).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked56 : score (matrix 8 0x102088b) < 0 := by
  have padded : Erdos23Certificate90H8Core.host56 = matrix 8 0x102088b :=
    Erdos23Certificate90H8.padded_eq 0x102088b Erdos23Certificate90H8Core.padding56 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host56 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host56 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags56_2, Erdos23Certificate90H8Core.tagOK56_2, Erdos23Certificate90H8Core.tagLabel56_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host56 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags56_3, Erdos23Certificate90H8Core.tagOK56_3, Erdos23Certificate90H8Core.tagLabel56_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host56 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags56_4, Erdos23Certificate90H8Core.tagOK56_4, Erdos23Certificate90H8Core.tagLabel56_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host56 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags56_5, Erdos23Certificate90H8Core.tagOK56_5, Erdos23Certificate90H8Core.tagLabel56_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host56 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags56_6, Erdos23Certificate90H8Core.tagOK56_6, Erdos23Certificate90H8Core.tagLabel56_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host56 = -644446164456556347561984000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host56 tags4 tags5).trans Erdos23Certificate90H8Core.number56_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host56 = 56115672117992847360000000000000000 := by
    exact (blockEq1 Erdos23Certificate90H8Core.host56 tags5).trans Erdos23Certificate90H8Core.number56_Pairs1
  have bb2 : block2 Erdos23Certificate90H8Core.host56 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host56 tags6).trans Erdos23Certificate90H8Core.number56_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host56 = 2994891633288563681756160000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host56 tags6).trans Erdos23Certificate90H8Core.number56_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host56 = 32148695071387354521600000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host56 tags6).trans Erdos23Certificate90H8Core.number56_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host56 = -1421544538918703454128471188749312000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host56 tags6).trans Erdos23Certificate90H8Core.number56_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host56 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host56 tags6).trans Erdos23Certificate90H8Core.number56_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host56 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host56 tags6).trans Erdos23Certificate90H8Core.number56_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host56 = -670486355618939095864320000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host56 tags6).trans Erdos23Certificate90H8Core.number56_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host56 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host56 Erdos23Certificate90H8Core.tags56_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host56 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number56_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host56 = 16453487764435251038001738434703360 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host56 Erdos23Certificate90H8Core.tags56_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host56 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number56_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host56 = 66939826336901516468278629738086400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host56 Erdos23Certificate90H8Core.tags56_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host56 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number56_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host56 = -82032079121473061262694782651678720 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host56 Erdos23Certificate90H8Core.tags56_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host56 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number56_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host56 = 217847800786673776511751878017781760 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host56 Erdos23Certificate90H8Core.tags56_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host56 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number56_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host56 = 35244866562318615297352397569228800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host56 Erdos23Certificate90H8Core.tags56_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host56 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number56_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host56 = -825410605542574675790984088554680320 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host56 Erdos23Certificate90H8Core.tags56_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host56 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number56_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host56 = 546297152865961039187199711428321280 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host56 Erdos23Certificate90H8Core.tags56_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host56 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number56_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host56 = -151332229210372468439357327400775680 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host56 Erdos23Certificate90H8Core.tags56_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host56 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number56_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host56 = 86515488675953500459028870624256000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host56 Erdos23Certificate90H8Core.tags56_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host56 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number56_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host56 = -328443498948797132588873197299302400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host56 Erdos23Certificate90H8Core.tags56_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host56 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number56_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host56 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host56 = 70977789023244920162554769074483200 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost56
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host56 = -263059323983732874756589768888320 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host56).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked57 : score (matrix 8 0x202088b) < 0 := by
  have padded : Erdos23Certificate90H8Core.host57 = matrix 8 0x202088b :=
    Erdos23Certificate90H8.padded_eq 0x202088b Erdos23Certificate90H8Core.padding57 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host57 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host57 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags57_2, Erdos23Certificate90H8Core.tagOK57_2, Erdos23Certificate90H8Core.tagLabel57_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host57 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags57_3, Erdos23Certificate90H8Core.tagOK57_3, Erdos23Certificate90H8Core.tagLabel57_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host57 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags57_4, Erdos23Certificate90H8Core.tagOK57_4, Erdos23Certificate90H8Core.tagLabel57_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host57 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags57_5, Erdos23Certificate90H8Core.tagOK57_5, Erdos23Certificate90H8Core.tagLabel57_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host57 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags57_6, Erdos23Certificate90H8Core.tagOK57_6, Erdos23Certificate90H8Core.tagLabel57_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host57 = 445768427129938128082944000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host57 tags4 tags5).trans Erdos23Certificate90H8Core.number57_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host57 = 0 := by
    exact (blockEq1 Erdos23Certificate90H8Core.host57 tags5).trans Erdos23Certificate90H8Core.number57_Pairs1
  have bb2 : block2 Erdos23Certificate90H8Core.host57 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host57 tags6).trans Erdos23Certificate90H8Core.number57_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host57 = 2737047204448556183331840000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host57 tags6).trans Erdos23Certificate90H8Core.number57_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host57 = 246979364320056759874560000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host57 tags6).trans Erdos23Certificate90H8Core.number57_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host57 = -900601620944056000865280000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host57 tags6).trans Erdos23Certificate90H8Core.number57_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host57 = 104433475289673738700800000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host57 tags6).trans Erdos23Certificate90H8Core.number57_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host57 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host57 tags6).trans Erdos23Certificate90H8Core.number57_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host57 = -168716981563172457623497725714432000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host57 tags6).trans Erdos23Certificate90H8Core.number57_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host57 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host57 Erdos23Certificate90H8Core.tags57_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host57 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number57_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host57 = -124462960627955790621006965781504000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host57 Erdos23Certificate90H8Core.tags57_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host57 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number57_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host57 = 69141370016518920799647796858060800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host57 Erdos23Certificate90H8Core.tags57_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host57 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number57_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host57 = -625403132699386298346249918386872320 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host57 Erdos23Certificate90H8Core.tags57_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host57 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number57_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host57 = 30363341972882595210589955287449600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host57 Erdos23Certificate90H8Core.tags57_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host57 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number57_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host57 = 84061208566390201637376600446054400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host57 Erdos23Certificate90H8Core.tags57_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host57 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number57_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host57 = -448029656638653844738951319604510720 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host57 Erdos23Certificate90H8Core.tags57_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host57 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number57_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host57 = -734636653632138640547374780065914880 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host57 Erdos23Certificate90H8Core.tags57_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host57 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number57_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host57 = -21550213709955466333735083410288640 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host57 Erdos23Certificate90H8Core.tags57_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host57 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number57_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host57 = -30060810902246657415268821365145600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host57 Erdos23Certificate90H8Core.tags57_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host57 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number57_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host57 = -1973618486670888687695003379302400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host57 Erdos23Certificate90H8Core.tags57_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host57 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number57_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host57 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host57 = -662621903643342323867497425096998400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost57
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host57 = -263161103561841408798690213404160 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host57).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked58 : score (matrix 8 0x802088b) < 0 := by
  have padded : Erdos23Certificate90H8Core.host58 = matrix 8 0x802088b :=
    Erdos23Certificate90H8.padded_eq 0x802088b Erdos23Certificate90H8Core.padding58 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host58 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host58 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags58_2, Erdos23Certificate90H8Core.tagOK58_2, Erdos23Certificate90H8Core.tagLabel58_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host58 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags58_3, Erdos23Certificate90H8Core.tagOK58_3, Erdos23Certificate90H8Core.tagLabel58_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host58 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags58_4, Erdos23Certificate90H8Core.tagOK58_4, Erdos23Certificate90H8Core.tagLabel58_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host58 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags58_5, Erdos23Certificate90H8Core.tagOK58_5, Erdos23Certificate90H8Core.tagLabel58_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host58 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags58_6, Erdos23Certificate90H8Core.tagOK58_6, Erdos23Certificate90H8Core.tagLabel58_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host58 = 345263631811327745252352000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host58 tags4 tags5).trans Erdos23Certificate90H8Core.number58_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host58 = -17266360651690106880000000000000000 := by
    exact (blockEq1 Erdos23Certificate90H8Core.host58 tags5).trans Erdos23Certificate90H8Core.number58_Pairs1
  have bb2 : block2 Erdos23Certificate90H8Core.host58 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host58 tags6).trans Erdos23Certificate90H8Core.number58_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host58 = -1056639059851552787350101770906112000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host58 tags6).trans Erdos23Certificate90H8Core.number58_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host58 = -1199413340199898061606074466952192000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host58 tags6).trans Erdos23Certificate90H8Core.number58_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host58 = 815962622800157711746560000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host58 tags6).trans Erdos23Certificate90H8Core.number58_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host58 = 214085280778642779770880000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host58 tags6).trans Erdos23Certificate90H8Core.number58_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host58 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host58 tags6).trans Erdos23Certificate90H8Core.number58_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host58 = 1201546465620522014030902274285568000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host58 tags6).trans Erdos23Certificate90H8Core.number58_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host58 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host58 Erdos23Certificate90H8Core.tags58_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host58 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number58_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host58 = 249697152529158895849197393967042560 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host58 Erdos23Certificate90H8Core.tags58_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host58 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number58_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host58 = 69203964164083795236831127422566400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host58 Erdos23Certificate90H8Core.tags58_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host58 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number58_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host58 = 57933335147484669074332382839910400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host58 Erdos23Certificate90H8Core.tags58_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host58 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number58_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host58 = -45990122111157873773901788946063360 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host58 Erdos23Certificate90H8Core.tags58_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host58 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number58_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host58 = 75832141743231097846574871781632000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host58 Erdos23Certificate90H8Core.tags58_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host58 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number58_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host58 = 405638356663717925906048496130990080 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host58 Erdos23Certificate90H8Core.tags58_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host58 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number58_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host58 = -269039570310915354056459421388615680 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host58 Erdos23Certificate90H8Core.tags58_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host58 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number58_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host58 = 65976896940238115095853382034053120 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host58 Erdos23Certificate90H8Core.tags58_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host58 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number58_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host58 = -89604766551331864974770503370496000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host58 Erdos23Certificate90H8Core.tags58_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host58 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number58_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host58 = -53203469915638805099433980225126400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host58 Erdos23Certificate90H8Core.tags58_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host58 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number58_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host58 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host58 = -770245924566053983186258126171718400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost58
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host58 = -262765959674087117468129498561280 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host58).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked59 : score (matrix 8 0x108b) < 0 := by
  have padded : Erdos23Certificate90H8Core.host59 = matrix 8 0x108b :=
    Erdos23Certificate90H8.padded_eq 0x108b Erdos23Certificate90H8Core.padding59 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host59 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host59 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags59_2, Erdos23Certificate90H8Core.tagOK59_2, Erdos23Certificate90H8Core.tagLabel59_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host59 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags59_3, Erdos23Certificate90H8Core.tagOK59_3, Erdos23Certificate90H8Core.tagLabel59_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host59 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags59_4, Erdos23Certificate90H8Core.tagOK59_4, Erdos23Certificate90H8Core.tagLabel59_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host59 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags59_5, Erdos23Certificate90H8Core.tagOK59_5, Erdos23Certificate90H8Core.tagLabel59_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host59 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags59_6, Erdos23Certificate90H8Core.tagOK59_6, Erdos23Certificate90H8Core.tagLabel59_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host59 = -569625441392755461998592000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host59 tags4 tags5).trans Erdos23Certificate90H8Core.number59_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host59 = 73382032769682954240000000000000000 := by
    exact (blockEq1 Erdos23Certificate90H8Core.host59 tags5).trans Erdos23Certificate90H8Core.number59_Pairs1
  have bb2 : block2 Erdos23Certificate90H8Core.host59 = -3402984754320896274647040000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host59 tags6).trans Erdos23Certificate90H8Core.number59_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host59 = -1467186051363763121233920000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host59 tags6).trans Erdos23Certificate90H8Core.number59_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host59 = 956914787314256367421440000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host59 tags6).trans Erdos23Certificate90H8Core.number59_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host59 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host59 tags6).trans Erdos23Certificate90H8Core.number59_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host59 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host59 tags6).trans Erdos23Certificate90H8Core.number59_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host59 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host59 tags6).trans Erdos23Certificate90H8Core.number59_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host59 = -1062912097417704979737600000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host59 tags6).trans Erdos23Certificate90H8Core.number59_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host59 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host59 Erdos23Certificate90H8Core.tags59_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host59 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number59_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host59 = -309014503801303868952491240817868800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host59 Erdos23Certificate90H8Core.tags59_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host59 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number59_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host59 = 29305600766960237042869735509196800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host59 Erdos23Certificate90H8Core.tags59_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host59 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number59_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host59 = 3945135352478393792048533990745333760 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host59 Erdos23Certificate90H8Core.tags59_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host59 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number59_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host59 = -20459077333564942979187759251558400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host59 Erdos23Certificate90H8Core.tags59_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host59 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number59_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host59 = 71399222801965216393380533593497600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host59 Erdos23Certificate90H8Core.tags59_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host59 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number59_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host59 = 1061604576357963074416107087424819200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host59 Erdos23Certificate90H8Core.tags59_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host59 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number59_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host59 = 280165436955974962950173978943651840 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host59 Erdos23Certificate90H8Core.tags59_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host59 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number59_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host59 = 42483304719381786766463903979264000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host59 Erdos23Certificate90H8Core.tags59_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host59 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number59_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host59 = 103860545695815986275428458842521600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host59 Erdos23Certificate90H8Core.tags59_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host59 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number59_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host59 = 221041954818292853459889124157030400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host59 Erdos23Certificate90H8Core.tags59_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host59 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number59_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host59 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host59 = 46625830911897988555652492751321600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost59
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host59 = -263280039403429978891694122790400 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host59).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
