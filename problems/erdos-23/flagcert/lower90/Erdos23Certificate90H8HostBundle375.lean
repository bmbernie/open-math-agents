import Erdos23Certificate90H8BlockAssembly
import Erdos23Certificate90H8HostPadding
import Erdos23Certificate90H8CoreHost375Pairs
import Erdos23Certificate90H8CoreHost375Grams
import Erdos23Certificate90H8WideWindow375
import Erdos23Certificate90H8CoreHost376Pairs
import Erdos23Certificate90H8CoreHost376Grams
import Erdos23Certificate90H8CoreHost377Pairs
import Erdos23Certificate90H8CoreHost377Grams
import Erdos23Certificate90H8CoreHost378Pairs
import Erdos23Certificate90H8CoreHost378Grams
import Erdos23Certificate90H8CoreHost379Pairs
import Erdos23Certificate90H8CoreHost379Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked375 : score (matrix 8 0xc48a5b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host375 = matrix 8 0xc48a5b3 :=
    Erdos23Certificate90H8.padded_eq 0xc48a5b3 Erdos23Certificate90H8Core.padding375 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host375 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host375 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags375_2, Erdos23Certificate90H8Core.tagOK375_2, Erdos23Certificate90H8Core.tagLabel375_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host375 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags375_3, Erdos23Certificate90H8Core.tagOK375_3, Erdos23Certificate90H8Core.tagLabel375_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host375 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags375_4, Erdos23Certificate90H8Core.tagOK375_4, Erdos23Certificate90H8Core.tagLabel375_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host375 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags375_5, Erdos23Certificate90H8Core.tagOK375_5, Erdos23Certificate90H8Core.tagLabel375_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host375 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags375_6, Erdos23Certificate90H8Core.tagOK375_6, Erdos23Certificate90H8Core.tagLabel375_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host375 = -4806992549376855697305600000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host375 tags4 tags5).trans Erdos23Certificate90H8Core.number375_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host375 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host375 Erdos23Certificate90H8Core.tags375_5 Erdos23Certificate90H8Core.tagOK375_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host375 tags5).trans (hs.trans Erdos23Certificate90H8Core.number375_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host375 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host375 tags6).trans Erdos23Certificate90H8Core.number375_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host375 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host375 tags6).trans Erdos23Certificate90H8Core.number375_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host375 = 0 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host375 tags6).trans Erdos23Certificate90H8Core.number375_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host375 = -797557205993015346278400000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host375 tags6).trans Erdos23Certificate90H8Core.number375_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host375 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host375 tags6).trans Erdos23Certificate90H8Core.number375_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host375 = 10649357219244619651307000829566976000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host375 tags6).trans Erdos23Certificate90H8Core.number375_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host375 = 2046999137210934513868800000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host375 tags6).trans Erdos23Certificate90H8Core.number375_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host375 = -635182221049758936713325362924851200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host375 Erdos23Certificate90H8Core.tags375_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host375 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number375_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host375 = 567785151169595462955212453754224640 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host375 Erdos23Certificate90H8Core.tags375_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host375 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number375_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host375 = 15571999784536904026963687233945600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host375 Erdos23Certificate90H8Core.tags375_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host375 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number375_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host375 = 98724283740583531093186768486195200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host375 Erdos23Certificate90H8Core.tags375_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host375 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number375_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host375 = -46477292358327926502812972076195840 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host375 Erdos23Certificate90H8Core.tags375_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host375 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number375_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host375 = 335222400311143878368486487868416000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host375 Erdos23Certificate90H8Core.tags375_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host375 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number375_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host375 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host375 Erdos23Certificate90H8Core.tags375_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host375 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number375_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host375 = -4493400438017696151971480365651230720 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host375 Erdos23Certificate90H8Core.tags375_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host375 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number375_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host375 = 58814908017361974880756576268175360 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host375 Erdos23Certificate90H8Core.tags375_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host375 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number375_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host375 = 199837841433556684512340071218995200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host375 Erdos23Certificate90H8Core.tags375_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host375 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number375_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host375 = -15168879407894765580880593695539200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host375 Erdos23Certificate90H8Core.tags375_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host375 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number375_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host375 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host375 = -3177796722435352511350752817746316800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost375
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host375 = -262367726568734690505237697205760 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host375).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked376 : score (matrix 8 0x1825b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host376 = matrix 8 0x1825b3 :=
    Erdos23Certificate90H8.padded_eq 0x1825b3 Erdos23Certificate90H8Core.padding376 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host376 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host376 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags376_2, Erdos23Certificate90H8Core.tagOK376_2, Erdos23Certificate90H8Core.tagLabel376_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host376 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags376_3, Erdos23Certificate90H8Core.tagOK376_3, Erdos23Certificate90H8Core.tagLabel376_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host376 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags376_4, Erdos23Certificate90H8Core.tagOK376_4, Erdos23Certificate90H8Core.tagLabel376_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host376 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags376_5, Erdos23Certificate90H8Core.tagOK376_5, Erdos23Certificate90H8Core.tagLabel376_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host376 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags376_6, Erdos23Certificate90H8Core.tagOK376_6, Erdos23Certificate90H8Core.tagLabel376_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host376 = -214417441593412577372160000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host376 tags4 tags5).trans Erdos23Certificate90H8Core.number376_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host376 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host376 Erdos23Certificate90H8Core.tags376_5 Erdos23Certificate90H8Core.tagOK376_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host376 tags5).trans (hs.trans Erdos23Certificate90H8Core.number376_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host376 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host376 tags6).trans Erdos23Certificate90H8Core.number376_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host376 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host376 tags6).trans Erdos23Certificate90H8Core.number376_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host376 = 55927369096347711309092923161600000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host376 tags6).trans Erdos23Certificate90H8Core.number376_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host376 = -790729125746849971017205911681024000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host376 tags6).trans Erdos23Certificate90H8Core.number376_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host376 = 171232145204339325173760000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host376 tags6).trans Erdos23Certificate90H8Core.number376_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host376 = -645740803634973837880320000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host376 tags6).trans Erdos23Certificate90H8Core.number376_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host376 = -189066018035436037816320000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host376 tags6).trans Erdos23Certificate90H8Core.number376_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host376 = 425366055425668735326967374769459200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host376 Erdos23Certificate90H8Core.tags376_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host376 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number376_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host376 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host376 Erdos23Certificate90H8Core.tags376_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host376 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number376_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host376 = 76927031956257798355039469636812800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host376 Erdos23Certificate90H8Core.tags376_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host376 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number376_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host376 = -1701194606478300902481637347041280000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host376 Erdos23Certificate90H8Core.tags376_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host376 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number376_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host376 = -325584758599790670722620287051202560 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host376 Erdos23Certificate90H8Core.tags376_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host376 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number376_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host376 = 338972495496482596110843324359577600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host376 Erdos23Certificate90H8Core.tags376_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host376 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number376_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host376 = -436056193744566497374933518231306240 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host376 Erdos23Certificate90H8Core.tags376_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host376 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number376_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host376 = 402684932913212992437819885992509440 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host376 Erdos23Certificate90H8Core.tags376_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host376 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number376_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host376 = 29813857974785767275551949627217920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host376 Erdos23Certificate90H8Core.tags376_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host376 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number376_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host376 = -84080971139942864429801646308352000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host376 Erdos23Certificate90H8Core.tags376_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host376 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number376_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host376 = 612315946757203744507238598613401600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host376 Erdos23Certificate90H8Core.tags376_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host376 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number376_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host376 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host376 = 2273367677492789527378772381095296000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost376
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host376 = -262406656185161219912803057290240 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host376).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked377 : score (matrix 8 0x3825b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host377 = matrix 8 0x3825b3 :=
    Erdos23Certificate90H8.padded_eq 0x3825b3 Erdos23Certificate90H8Core.padding377 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host377 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host377 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags377_2, Erdos23Certificate90H8Core.tagOK377_2, Erdos23Certificate90H8Core.tagLabel377_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host377 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags377_3, Erdos23Certificate90H8Core.tagOK377_3, Erdos23Certificate90H8Core.tagLabel377_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host377 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags377_4, Erdos23Certificate90H8Core.tagOK377_4, Erdos23Certificate90H8Core.tagLabel377_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host377 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags377_5, Erdos23Certificate90H8Core.tagOK377_5, Erdos23Certificate90H8Core.tagLabel377_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host377 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags377_6, Erdos23Certificate90H8Core.tagOK377_6, Erdos23Certificate90H8Core.tagLabel377_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host377 = -1245132617275181850614784000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host377 tags4 tags5).trans Erdos23Certificate90H8Core.number377_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host377 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host377 Erdos23Certificate90H8Core.tags377_5 Erdos23Certificate90H8Core.tagOK377_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host377 tags5).trans (hs.trans Erdos23Certificate90H8Core.number377_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host377 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host377 tags6).trans Erdos23Certificate90H8Core.number377_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host377 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host377 tags6).trans Erdos23Certificate90H8Core.number377_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host377 = -78887292405152046520320000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host377 tags6).trans Erdos23Certificate90H8Core.number377_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host377 = 636826995017714903592960000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host377 tags6).trans Erdos23Certificate90H8Core.number377_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host377 = 1627729803581556410588160000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host377 tags6).trans Erdos23Certificate90H8Core.number377_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host377 = -3423811850757829667727360000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host377 tags6).trans Erdos23Certificate90H8Core.number377_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host377 = -35350829401014092528640000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host377 tags6).trans Erdos23Certificate90H8Core.number377_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host377 = 257838224852440711820382377847920640 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host377 Erdos23Certificate90H8Core.tags377_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host377 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number377_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host377 = 16994520369451187054626521422407680 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host377 Erdos23Certificate90H8Core.tags377_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host377 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number377_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host377 = 61415938085627523406057350458572800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host377 Erdos23Certificate90H8Core.tags377_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host377 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number377_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host377 = -9747522932899167462330553238323200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host377 Erdos23Certificate90H8Core.tags377_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host377 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number377_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host377 = 31555538347207124492151552217344000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host377 Erdos23Certificate90H8Core.tags377_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host377 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number377_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host377 = 279840027735697402748936404083456000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host377 Erdos23Certificate90H8Core.tags377_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host377 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number377_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host377 = 513850334219216716179493276815974400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host377 Erdos23Certificate90H8Core.tags377_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host377 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number377_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host377 = 193175923874015983830429602569420800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host377 Erdos23Certificate90H8Core.tags377_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host377 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number377_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host377 = 44440739604105834890065855680291840 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host377 Erdos23Certificate90H8Core.tags377_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host377 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number377_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host377 = 18311882907621546905726113272115200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host377 Erdos23Certificate90H8Core.tags377_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host377 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number377_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host377 = 225230182395682559986645476419174400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host377 Erdos23Certificate90H8Core.tags377_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host377 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number377_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host377 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host377 = 885457629085297031939491462171872000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost377
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host377 = -262372696441887418308560279773440 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host377).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked378 : score (matrix 8 0x21825b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host378 = matrix 8 0x21825b3 :=
    Erdos23Certificate90H8.padded_eq 0x21825b3 Erdos23Certificate90H8Core.padding378 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host378 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host378 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags378_2, Erdos23Certificate90H8Core.tagOK378_2, Erdos23Certificate90H8Core.tagLabel378_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host378 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags378_3, Erdos23Certificate90H8Core.tagOK378_3, Erdos23Certificate90H8Core.tagLabel378_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host378 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags378_4, Erdos23Certificate90H8Core.tagOK378_4, Erdos23Certificate90H8Core.tagLabel378_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host378 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags378_5, Erdos23Certificate90H8Core.tagOK378_5, Erdos23Certificate90H8Core.tagLabel378_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host378 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags378_6, Erdos23Certificate90H8Core.tagOK378_6, Erdos23Certificate90H8Core.tagLabel378_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host378 = -1184419828693212671121408000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host378 tags4 tags5).trans Erdos23Certificate90H8Core.number378_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host378 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host378 Erdos23Certificate90H8Core.tags378_5 Erdos23Certificate90H8Core.tagOK378_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host378 tags5).trans (hs.trans Erdos23Certificate90H8Core.number378_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host378 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host378 tags6).trans Erdos23Certificate90H8Core.number378_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host378 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host378 tags6).trans Erdos23Certificate90H8Core.number378_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host378 = -24596471945850805932859659916800000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host378 tags6).trans Erdos23Certificate90H8Core.number378_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host378 = -1146074327410633570380803380614144000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host378 tags6).trans Erdos23Certificate90H8Core.number378_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host378 = 2031687025807003864104960000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host378 tags6).trans Erdos23Certificate90H8Core.number378_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host378 = -1497995662781660985169920000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host378 tags6).trans Erdos23Certificate90H8Core.number378_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host378 = -33354375146070626672640000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host378 tags6).trans Erdos23Certificate90H8Core.number378_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host378 = -602128986074929901545196093542195200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host378 Erdos23Certificate90H8Core.tags378_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host378 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number378_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host378 = 277727586241869274202563467419873280 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host378 Erdos23Certificate90H8Core.tags378_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host378 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number378_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host378 = 72627754104406973845145366131507200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host378 Erdos23Certificate90H8Core.tags378_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host378 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number378_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host378 = 681371856534190190667028935716413440 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host378 Erdos23Certificate90H8Core.tags378_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host378 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number378_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host378 = -481198970671653786696771917671772160 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host378 Erdos23Certificate90H8Core.tags378_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host378 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number378_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host378 = 187245798556500675508479261833318400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host378 Erdos23Certificate90H8Core.tags378_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host378 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number378_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host378 = -311021208360746291283303173454213120 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host378 Erdos23Certificate90H8Core.tags378_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host378 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number378_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host378 = 688522344484025044801073830336819200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host378 Erdos23Certificate90H8Core.tags378_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host378 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number378_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host378 = -75461373331669594419576702647669760 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host378 Erdos23Certificate90H8Core.tags378_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host378 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number378_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host378 = -76276273368214983186839706262272000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host378 Erdos23Certificate90H8Core.tags378_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host378 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number378_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host378 = -2165260597755486914032714815897600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host378 Erdos23Certificate90H8Core.tags378_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host378 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number378_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host378 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host378 = 1495247874722635763504292358233254400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost378
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host378 = -262497931766916689808129253777920 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host378).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked379 : score (matrix 8 0x61825b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host379 = matrix 8 0x61825b3 :=
    Erdos23Certificate90H8.padded_eq 0x61825b3 Erdos23Certificate90H8Core.padding379 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host379 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host379 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags379_2, Erdos23Certificate90H8Core.tagOK379_2, Erdos23Certificate90H8Core.tagLabel379_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host379 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags379_3, Erdos23Certificate90H8Core.tagOK379_3, Erdos23Certificate90H8Core.tagLabel379_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host379 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags379_4, Erdos23Certificate90H8Core.tagOK379_4, Erdos23Certificate90H8Core.tagLabel379_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host379 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags379_5, Erdos23Certificate90H8Core.tagOK379_5, Erdos23Certificate90H8Core.tagLabel379_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host379 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags379_6, Erdos23Certificate90H8Core.tagOK379_6, Erdos23Certificate90H8Core.tagLabel379_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host379 = -1354597782940884783071232000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host379 tags4 tags5).trans Erdos23Certificate90H8Core.number379_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host379 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host379 Erdos23Certificate90H8Core.tags379_5 Erdos23Certificate90H8Core.tagOK379_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host379 tags5).trans (hs.trans Erdos23Certificate90H8Core.number379_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host379 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host379 tags6).trans Erdos23Certificate90H8Core.number379_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host379 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host379 tags6).trans Erdos23Certificate90H8Core.number379_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host379 = -7245325683565040332800000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host379 tags6).trans Erdos23Certificate90H8Core.number379_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host379 = -150505028433550228838400000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host379 tags6).trans Erdos23Certificate90H8Core.number379_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host379 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host379 tags6).trans Erdos23Certificate90H8Core.number379_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host379 = -7384405204345629912883200000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host379 tags6).trans Erdos23Certificate90H8Core.number379_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host379 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host379 tags6).trans Erdos23Certificate90H8Core.number379_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host379 = 1534661102053572711751848632812830720 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host379 Erdos23Certificate90H8Core.tags379_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host379 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number379_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host379 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host379 Erdos23Certificate90H8Core.tags379_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host379 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number379_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host379 = 50830146908665577697184019664076800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host379 Erdos23Certificate90H8Core.tags379_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host379 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number379_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host379 = 3382834953266882757618424542332190720 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host379 Erdos23Certificate90H8Core.tags379_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host379 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number379_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host379 = -871794635966396350509135405213941760 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host379 Erdos23Certificate90H8Core.tags379_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host379 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number379_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host379 = 82671470753726682016992767720448000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host379 Erdos23Certificate90H8Core.tags379_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host379 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number379_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host379 = -1012142527283493153395438232475975680 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host379 Erdos23Certificate90H8Core.tags379_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host379 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number379_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host379 = 1723435605972424773858993021346775040 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host379 Erdos23Certificate90H8Core.tags379_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host379 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number379_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host379 = -8457515095076221274008095285288960 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host379 Erdos23Certificate90H8Core.tags379_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host379 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number379_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host379 = 53470883334685294129195640478412800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host379 Erdos23Certificate90H8Core.tags379_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host379 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number379_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host379 = 181092045551500317043913503879987200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host379 Erdos23Certificate90H8Core.tags379_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host379 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number379_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host379 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host379 = 3779888781868493771001529722337804800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost379
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host379 = -263030038643805186131882402680320 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host379).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
