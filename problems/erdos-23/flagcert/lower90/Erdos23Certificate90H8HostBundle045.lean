import Erdos23Certificate90H8BlockAssembly
import Erdos23Certificate90H8HostPadding
import Erdos23Certificate90H8CoreHost045Pairs
import Erdos23Certificate90H8CoreHost045Grams
import Erdos23Certificate90H8WideWindow045
import Erdos23Certificate90H8CoreHost046Pairs
import Erdos23Certificate90H8CoreHost046Grams
import Erdos23Certificate90H8CoreHost047Pairs
import Erdos23Certificate90H8CoreHost047Grams
import Erdos23Certificate90H8CoreHost048Pairs
import Erdos23Certificate90H8CoreHost048Grams
import Erdos23Certificate90H8CoreHost049Pairs
import Erdos23Certificate90H8CoreHost049Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked45 : score (matrix 8 0x401084b) < 0 := by
  have padded : Erdos23Certificate90H8Core.host45 = matrix 8 0x401084b :=
    Erdos23Certificate90H8.padded_eq 0x401084b Erdos23Certificate90H8Core.padding45 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host45 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host45 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags45_2, Erdos23Certificate90H8Core.tagOK45_2, Erdos23Certificate90H8Core.tagLabel45_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host45 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags45_3, Erdos23Certificate90H8Core.tagOK45_3, Erdos23Certificate90H8Core.tagLabel45_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host45 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags45_4, Erdos23Certificate90H8Core.tagOK45_4, Erdos23Certificate90H8Core.tagLabel45_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host45 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags45_5, Erdos23Certificate90H8Core.tagOK45_5, Erdos23Certificate90H8Core.tagLabel45_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host45 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags45_6, Erdos23Certificate90H8Core.tagOK45_6, Erdos23Certificate90H8Core.tagLabel45_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host45 = 431808577610896672800768000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host45 tags4 tags5).trans Erdos23Certificate90H8Core.number45_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host45 = -51799081955070320640000000000000000 := by
    exact (blockEq1 Erdos23Certificate90H8Core.host45 tags5).trans Erdos23Certificate90H8Core.number45_Pairs1
  have bb2 : block2 Erdos23Certificate90H8Core.host45 = 6591637010179946296535040000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host45 tags6).trans Erdos23Certificate90H8Core.number45_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host45 = -1007181349368052560290840094294528000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host45 tags6).trans Erdos23Certificate90H8Core.number45_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host45 = -835983545780295488378880000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host45 tags6).trans Erdos23Certificate90H8Core.number45_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host45 = -2331075757838370076638720000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host45 tags6).trans Erdos23Certificate90H8Core.number45_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host45 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host45 tags6).trans Erdos23Certificate90H8Core.number45_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host45 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host45 tags6).trans Erdos23Certificate90H8Core.number45_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host45 = -561582189008839505041920000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host45 tags6).trans Erdos23Certificate90H8Core.number45_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host45 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host45 Erdos23Certificate90H8Core.tags45_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host45 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number45_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host45 = -602980346266408609640145834144860160 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host45 Erdos23Certificate90H8Core.tags45_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host45 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number45_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host45 = 47072628185367645035768202559488000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host45 Erdos23Certificate90H8Core.tags45_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host45 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number45_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host45 = 424667211704198061331872453679411200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host45 Erdos23Certificate90H8Core.tags45_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host45 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number45_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host45 = -112426817138312329950228510241259520 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host45 Erdos23Certificate90H8Core.tags45_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host45 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number45_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host45 = 42980262721648174014181673562316800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host45 Erdos23Certificate90H8Core.tags45_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host45 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number45_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host45 = -377317042893502939203190983482757120 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host45 Erdos23Certificate90H8Core.tags45_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host45 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number45_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host45 = 232835236573789117266047239636131840 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host45 Erdos23Certificate90H8Core.tags45_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host45 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number45_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host45 = -187528189383827308837368565179402240 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host45 Erdos23Certificate90H8Core.tags45_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host45 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number45_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host45 = -145399985363725151158305073982822400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host45 Erdos23Certificate90H8Core.tags45_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host45 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number45_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host45 = -234835039442909495927579275011686400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host45 Erdos23Certificate90H8Core.tags45_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host45 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number45_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host45 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host45 = -1323154564284087829145103240941568000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost45
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host45 = -262981747555647868604007841536000 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host45).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked46 : score (matrix 8 0x2084b) < 0 := by
  have padded : Erdos23Certificate90H8Core.host46 = matrix 8 0x2084b :=
    Erdos23Certificate90H8.padded_eq 0x2084b Erdos23Certificate90H8Core.padding46 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host46 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host46 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags46_2, Erdos23Certificate90H8Core.tagOK46_2, Erdos23Certificate90H8Core.tagLabel46_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host46 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags46_3, Erdos23Certificate90H8Core.tagOK46_3, Erdos23Certificate90H8Core.tagLabel46_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host46 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags46_4, Erdos23Certificate90H8Core.tagOK46_4, Erdos23Certificate90H8Core.tagLabel46_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host46 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags46_5, Erdos23Certificate90H8Core.tagOK46_5, Erdos23Certificate90H8Core.tagLabel46_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host46 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags46_6, Erdos23Certificate90H8Core.tagOK46_6, Erdos23Certificate90H8Core.tagLabel46_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host46 = 429817543652109125044224000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host46 tags4 tags5).trans Erdos23Certificate90H8Core.number46_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host46 = -34532721303380213760000000000000000 := by
    exact (blockEq1 Erdos23Certificate90H8Core.host46 tags5).trans Erdos23Certificate90H8Core.number46_Pairs1
  have bb2 : block2 Erdos23Certificate90H8Core.host46 = -1374747370250719705067520000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host46 tags6).trans Erdos23Certificate90H8Core.number46_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host46 = -906017538683242378229760000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host46 tags6).trans Erdos23Certificate90H8Core.number46_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host46 = 494357399190615750451200000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host46 tags6).trans Erdos23Certificate90H8Core.number46_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host46 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host46 tags6).trans Erdos23Certificate90H8Core.number46_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host46 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host46 tags6).trans Erdos23Certificate90H8Core.number46_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host46 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host46 tags6).trans Erdos23Certificate90H8Core.number46_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host46 = -739372671942729039452160000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host46 tags6).trans Erdos23Certificate90H8Core.number46_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host46 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host46 Erdos23Certificate90H8Core.tags46_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host46 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number46_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host46 = -27372543432587261421259882047897600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host46 Erdos23Certificate90H8Core.tags46_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host46 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number46_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host46 = 12610155200337132508245461542502400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host46 Erdos23Certificate90H8Core.tags46_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host46 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number46_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host46 = 714431775444025677091295100995727360 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host46 Erdos23Certificate90H8Core.tags46_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host46 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number46_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host46 = 66613581321053611647791409553735680 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host46 Erdos23Certificate90H8Core.tags46_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host46 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number46_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host46 = 53707894342808083369850906991820800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host46 Erdos23Certificate90H8Core.tags46_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host46 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number46_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host46 = 59377000909739239087399702299525120 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host46 Erdos23Certificate90H8Core.tags46_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host46 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number46_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host46 = 1382703012761155746457336919843143680 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host46 Erdos23Certificate90H8Core.tags46_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host46 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number46_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host46 = -106773500073108448886904680924835840 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host46 Erdos23Certificate90H8Core.tags46_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host46 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number46_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host46 = -19084725606648247400675982002688000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host46 Erdos23Certificate90H8Core.tags46_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host46 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number46_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host46 = -123287671439135981867985813769420800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host46 Erdos23Certificate90H8Core.tags46_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host46 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number46_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host46 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host46 = 117307137394390011415526542108838400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost46
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host46 = -263242515316899013396315409548800 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host46).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked47 : score (matrix 8 0x102084b) < 0 := by
  have padded : Erdos23Certificate90H8Core.host47 = matrix 8 0x102084b :=
    Erdos23Certificate90H8.padded_eq 0x102084b Erdos23Certificate90H8Core.padding47 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host47 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host47 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags47_2, Erdos23Certificate90H8Core.tagOK47_2, Erdos23Certificate90H8Core.tagLabel47_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host47 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags47_3, Erdos23Certificate90H8Core.tagOK47_3, Erdos23Certificate90H8Core.tagLabel47_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host47 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags47_4, Erdos23Certificate90H8Core.tagOK47_4, Erdos23Certificate90H8Core.tagLabel47_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host47 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags47_5, Erdos23Certificate90H8Core.tagOK47_5, Erdos23Certificate90H8Core.tagLabel47_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host47 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags47_6, Erdos23Certificate90H8Core.tagOK47_6, Erdos23Certificate90H8Core.tagLabel47_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host47 = 787408115115587009780736000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host47 tags4 tags5).trans Erdos23Certificate90H8Core.number47_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host47 = 0 := by
    exact (blockEq1 Erdos23Certificate90H8Core.host47 tags5).trans Erdos23Certificate90H8Core.number47_Pairs1
  have bb2 : block2 Erdos23Certificate90H8Core.host47 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host47 tags6).trans Erdos23Certificate90H8Core.number47_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host47 = -1314819055549474788741120000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host47 tags6).trans Erdos23Certificate90H8Core.number47_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host47 = 569299588014968524707840000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host47 tags6).trans Erdos23Certificate90H8Core.number47_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host47 = 1296177778100451191575997362963968000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host47 tags6).trans Erdos23Certificate90H8Core.number47_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host47 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host47 tags6).trans Erdos23Certificate90H8Core.number47_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host47 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host47 tags6).trans Erdos23Certificate90H8Core.number47_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host47 = -338925805301193012080640000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host47 tags6).trans Erdos23Certificate90H8Core.number47_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host47 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host47 Erdos23Certificate90H8Core.tags47_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host47 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number47_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host47 = -833274784654781673169239915327160320 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host47 Erdos23Certificate90H8Core.tags47_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host47 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number47_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host47 = 9613742054956737272675671715020800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host47 Erdos23Certificate90H8Core.tags47_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host47 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number47_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host47 = -720104388016325516623758534477004800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host47 Erdos23Certificate90H8Core.tags47_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host47 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number47_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host47 = 94943587845272492409707690858373120 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host47 Erdos23Certificate90H8Core.tags47_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host47 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number47_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host47 = 11225684432594538665973699070924800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host47 Erdos23Certificate90H8Core.tags47_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host47 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number47_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host47 = -769722286045081823665743377949143040 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host47 Erdos23Certificate90H8Core.tags47_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host47 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number47_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host47 = 1485664838400169747048312544132874240 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host47 Erdos23Certificate90H8Core.tags47_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host47 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number47_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host47 = 117623339794507651193946069488056320 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host47 Erdos23Certificate90H8Core.tags47_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host47 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number47_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host47 = -97942129295482850430097973091225600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host47 Erdos23Certificate90H8Core.tags47_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host47 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number47_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host47 = -248529138235365757494776180922777600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host47 Erdos23Certificate90H8Core.tags47_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host47 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number47_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host47 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host47 = -48902194825045902239190863429088000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost47
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host47 = -263108164243431789377806967182080 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host47).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked48 : score (matrix 8 0x402084b) < 0 := by
  have padded : Erdos23Certificate90H8Core.host48 = matrix 8 0x402084b :=
    Erdos23Certificate90H8.padded_eq 0x402084b Erdos23Certificate90H8Core.padding48 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host48 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host48 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags48_2, Erdos23Certificate90H8Core.tagOK48_2, Erdos23Certificate90H8Core.tagLabel48_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host48 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags48_3, Erdos23Certificate90H8Core.tagOK48_3, Erdos23Certificate90H8Core.tagLabel48_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host48 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags48_4, Erdos23Certificate90H8Core.tagOK48_4, Erdos23Certificate90H8Core.tagLabel48_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host48 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags48_5, Erdos23Certificate90H8Core.tagOK48_5, Erdos23Certificate90H8Core.tagLabel48_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host48 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags48_6, Erdos23Certificate90H8Core.tagOK48_6, Erdos23Certificate90H8Core.tagLabel48_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host48 = 938843118605558583115776000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host48 tags4 tags5).trans Erdos23Certificate90H8Core.number48_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host48 = 38849311466302740480000000000000000 := by
    exact (blockEq1 Erdos23Certificate90H8Core.host48 tags5).trans Erdos23Certificate90H8Core.number48_Pairs1
  have bb2 : block2 Erdos23Certificate90H8Core.host48 = -1476635571860420303861760000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host48 tags6).trans Erdos23Certificate90H8Core.number48_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host48 = -2004719960634218225895097000705536000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host48 tags6).trans Erdos23Certificate90H8Core.number48_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host48 = 455539038887268867041280000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host48 tags6).trans Erdos23Certificate90H8Core.number48_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host48 = -82368286316756120862720000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host48 tags6).trans Erdos23Certificate90H8Core.number48_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host48 = 104433475289673738700800000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host48 tags6).trans Erdos23Certificate90H8Core.number48_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host48 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host48 tags6).trans Erdos23Certificate90H8Core.number48_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host48 = -107272528741614188145097725714432000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host48 tags6).trans Erdos23Certificate90H8Core.number48_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host48 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host48 Erdos23Certificate90H8Core.tags48_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host48 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number48_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host48 = -477295372042904508423985494645442560 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host48 Erdos23Certificate90H8Core.tags48_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host48 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number48_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host48 = -10964605613557825638011199563366400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host48 Erdos23Certificate90H8Core.tags48_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host48 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number48_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host48 = 736944004844566887465488319794933760 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host48 Erdos23Certificate90H8Core.tags48_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host48 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number48_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host48 = -45736509194150437789743470321233920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host48 Erdos23Certificate90H8Core.tags48_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host48 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number48_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host48 = 29747343744153067093451950571827200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host48 Erdos23Certificate90H8Core.tags48_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host48 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number48_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host48 = 532981435352010780429936078827765760 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host48 Erdos23Certificate90H8Core.tags48_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host48 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number48_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host48 = 615685366935345138827466866039562240 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host48 Erdos23Certificate90H8Core.tags48_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host48 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number48_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host48 = -65078601499664528370122566126556160 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host48 Erdos23Certificate90H8Core.tags48_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host48 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number48_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host48 = -17934472510535293346208607206451200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host48 Erdos23Certificate90H8Core.tags48_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host48 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number48_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host48 = 15492283475079410444720349256089600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host48 Erdos23Certificate90H8Core.tags48_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host48 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number48_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host48 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host48 = 819227538043875962190561495345868800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost48
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host48 = -262991769986256543265004446970880 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host48).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked49 : score (matrix 8 0x10084b) < 0 := by
  have padded : Erdos23Certificate90H8Core.host49 = matrix 8 0x10084b :=
    Erdos23Certificate90H8.padded_eq 0x10084b Erdos23Certificate90H8Core.padding49 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host49 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host49 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags49_2, Erdos23Certificate90H8Core.tagOK49_2, Erdos23Certificate90H8Core.tagLabel49_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host49 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags49_3, Erdos23Certificate90H8Core.tagOK49_3, Erdos23Certificate90H8Core.tagLabel49_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host49 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags49_4, Erdos23Certificate90H8Core.tagOK49_4, Erdos23Certificate90H8Core.tagLabel49_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host49 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags49_5, Erdos23Certificate90H8Core.tagOK49_5, Erdos23Certificate90H8Core.tagLabel49_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host49 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags49_6, Erdos23Certificate90H8Core.tagOK49_6, Erdos23Certificate90H8Core.tagLabel49_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host49 = 758723995010451990998016000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host49 tags4 tags5).trans Erdos23Certificate90H8Core.number49_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host49 = -60432262280915374080000000000000000 := by
    exact (blockEq1 Erdos23Certificate90H8Core.host49 tags5).trans Erdos23Certificate90H8Core.number49_Pairs1
  have bb2 : block2 Erdos23Certificate90H8Core.host49 = -687373685125359852533760000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host49 tags6).trans Erdos23Certificate90H8Core.number49_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host49 = 1738409299463516713705959905705472000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host49 tags6).trans Erdos23Certificate90H8Core.number49_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host49 = 578761845567413212615680000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host49 tags6).trans Erdos23Certificate90H8Core.number49_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host49 = -511134708239596202065920000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host49 tags6).trans Erdos23Certificate90H8Core.number49_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host49 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host49 tags6).trans Erdos23Certificate90H8Core.number49_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host49 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host49 tags6).trans Erdos23Certificate90H8Core.number49_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host49 = -1280740695587142630382080000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host49 tags6).trans Erdos23Certificate90H8Core.number49_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host49 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host49 Erdos23Certificate90H8Core.tags49_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host49 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number49_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host49 = -723293041859455139465006158834544640 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host49 Erdos23Certificate90H8Core.tags49_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host49 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number49_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host49 = -10106336464996921961248922178355200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host49 Erdos23Certificate90H8Core.tags49_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host49 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number49_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host49 = 1879002087221697504552632181027041280 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host49 Erdos23Certificate90H8Core.tags49_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host49 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number49_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host49 = 82055186109804283694224688133918720 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host49 Erdos23Certificate90H8Core.tags49_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host49 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number49_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host49 = 1665335960670338104193209901721600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host49 Erdos23Certificate90H8Core.tags49_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host49 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number49_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host49 = -1145330867415425153227266436299509760 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host49 Erdos23Certificate90H8Core.tags49_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host49 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number49_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host49 = 144170319245123564974397953467555840 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host49 Erdos23Certificate90H8Core.tags49_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host49 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number49_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host49 = 224506384147200619726994939809029120 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host49 Erdos23Certificate90H8Core.tags49_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host49 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number49_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host49 = -19648004693650375889656655467776000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host49 Erdos23Certificate90H8Core.tags49_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host49 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number49_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host49 = -21569582146125983783009295620505600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host49 Erdos23Certificate90H8Core.tags49_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host49 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number49_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host49 = -2938357669058453047633920000000000000 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host49 = 1990429109794074340207996412272300800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost49
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host49 = -263290351168112441772178083651840 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host49).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
