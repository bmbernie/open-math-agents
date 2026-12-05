import Erdos23Certificate90H8BlockAssembly
import Erdos23Certificate90H8HostPadding
import Erdos23Certificate90H8CoreHost355Pairs
import Erdos23Certificate90H8CoreHost355Grams
import Erdos23Certificate90H8WideWindow345
import Erdos23Certificate90H8CoreHost356Pairs
import Erdos23Certificate90H8CoreHost356Grams
import Erdos23Certificate90H8CoreHost357Pairs
import Erdos23Certificate90H8CoreHost357Grams
import Erdos23Certificate90H8CoreHost358Pairs
import Erdos23Certificate90H8CoreHost358Grams
import Erdos23Certificate90H8CoreHost359Pairs
import Erdos23Certificate90H8CoreHost359Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked355 : score (matrix 8 0x20a5b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host355 = matrix 8 0x20a5b3 :=
    Erdos23Certificate90H8.padded_eq 0x20a5b3 Erdos23Certificate90H8Core.padding355 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host355 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host355 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags355_2, Erdos23Certificate90H8Core.tagOK355_2, Erdos23Certificate90H8Core.tagLabel355_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host355 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags355_3, Erdos23Certificate90H8Core.tagOK355_3, Erdos23Certificate90H8Core.tagLabel355_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host355 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags355_4, Erdos23Certificate90H8Core.tagOK355_4, Erdos23Certificate90H8Core.tagLabel355_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host355 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags355_5, Erdos23Certificate90H8Core.tagOK355_5, Erdos23Certificate90H8Core.tagLabel355_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host355 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags355_6, Erdos23Certificate90H8Core.tagOK355_6, Erdos23Certificate90H8Core.tagLabel355_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host355 = 580530304316786612253696000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host355 tags4 tags5).trans Erdos23Certificate90H8Core.number355_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host355 = 30216131140457687040000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host355 Erdos23Certificate90H8Core.tags355_5 Erdos23Certificate90H8Core.tagOK355_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host355 tags5).trans (hs.trans Erdos23Certificate90H8Core.number355_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host355 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host355 tags6).trans Erdos23Certificate90H8Core.number355_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host355 = 247342769778330513745920000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host355 tags6).trans Erdos23Certificate90H8Core.number355_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host355 = 22760955282302753725440000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host355 tags6).trans Erdos23Certificate90H8Core.number355_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host355 = -1446446065118763217259520000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host355 tags6).trans Erdos23Certificate90H8Core.number355_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host355 = -260792915679798567690240000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host355 tags6).trans Erdos23Certificate90H8Core.number355_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host355 = -101198804062993654026240000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host355 tags6).trans Erdos23Certificate90H8Core.number355_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host355 = -312274293906682895800320000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host355 tags6).trans Erdos23Certificate90H8Core.number355_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host355 = 416175921400794961739909400114554880 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host355 Erdos23Certificate90H8Core.tags355_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host355 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number355_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host355 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host355 Erdos23Certificate90H8Core.tags355_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host355 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number355_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host355 = -84601973229582169705589641293004800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host355 Erdos23Certificate90H8Core.tags355_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host355 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number355_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host355 = 346206203384701892194115795782103040 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host355 Erdos23Certificate90H8Core.tags355_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host355 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number355_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host355 = 825809591941425399493714220307517440 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host355 Erdos23Certificate90H8Core.tags355_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host355 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number355_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host355 = 169162987365196190315400129790003200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host355 Erdos23Certificate90H8Core.tags355_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host355 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number355_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host355 = 130048640611370681553187163913830400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host355 Erdos23Certificate90H8Core.tags355_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host355 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number355_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host355 = -238860372456981125644079369569812480 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host355 Erdos23Certificate90H8Core.tags355_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host355 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number355_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host355 = -154428305368997247055564867911275520 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host355 Erdos23Certificate90H8Core.tags355_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host355 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number355_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host355 = -136455004514860731892197121658572800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host355 Erdos23Certificate90H8Core.tags355_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host355 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number355_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host355 = 88664841972301196373457970272665600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host355 Erdos23Certificate90H8Core.tags355_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host355 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number355_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host355 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host355 = -122123606688708449118322944400531200 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost355
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host355 = -262993833700169757233264652522240 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host355).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked356 : score (matrix 8 0x40a5b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host356 = matrix 8 0x40a5b3 :=
    Erdos23Certificate90H8.padded_eq 0x40a5b3 Erdos23Certificate90H8Core.padding356 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host356 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host356 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags356_2, Erdos23Certificate90H8Core.tagOK356_2, Erdos23Certificate90H8Core.tagLabel356_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host356 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags356_3, Erdos23Certificate90H8Core.tagOK356_3, Erdos23Certificate90H8Core.tagLabel356_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host356 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags356_4, Erdos23Certificate90H8Core.tagOK356_4, Erdos23Certificate90H8Core.tagLabel356_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host356 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags356_5, Erdos23Certificate90H8Core.tagOK356_5, Erdos23Certificate90H8Core.tagLabel356_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host356 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags356_6, Erdos23Certificate90H8Core.tagOK356_6, Erdos23Certificate90H8Core.tagLabel356_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host356 = 724353613904437924442112000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host356 tags4 tags5).trans Erdos23Certificate90H8Core.number356_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host356 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host356 Erdos23Certificate90H8Core.tags356_5 Erdos23Certificate90H8Core.tagOK356_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host356 tags5).trans (hs.trans Erdos23Certificate90H8Core.number356_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host356 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host356 tags6).trans Erdos23Certificate90H8Core.number356_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host356 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host356 tags6).trans Erdos23Certificate90H8Core.number356_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host356 = -301044659397643545753600000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host356 tags6).trans Erdos23Certificate90H8Core.number356_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host356 = 117837018827948024478720000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host356 tags6).trans Erdos23Certificate90H8Core.number356_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host356 = 482623944511594557450240000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host356 tags6).trans Erdos23Certificate90H8Core.number356_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host356 = -101198804062993654026240000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host356 tags6).trans Erdos23Certificate90H8Core.number356_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host356 = 562226353689982331750400000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host356 tags6).trans Erdos23Certificate90H8Core.number356_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host356 = -142379246612008546224465332677017600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host356 Erdos23Certificate90H8Core.tags356_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host356 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number356_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host356 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host356 Erdos23Certificate90H8Core.tags356_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host356 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number356_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host356 = -33386593429730033911967754859315200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host356 Erdos23Certificate90H8Core.tags356_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host356 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number356_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host356 = 62028139623778996235876135867719680 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host356 Erdos23Certificate90H8Core.tags356_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host356 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number356_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host356 = -439762958777327468557237652007137280 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host356 Erdos23Certificate90H8Core.tags356_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host356 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number356_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host356 = -77961353439254820253666043404492800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host356 Erdos23Certificate90H8Core.tags356_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host356 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number356_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host356 = 629969716005311688076216574581063680 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host356 Erdos23Certificate90H8Core.tags356_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host356 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number356_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host356 = 154134778092239491064376782241669120 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host356 Erdos23Certificate90H8Core.tags356_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host356 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number356_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host356 = 70772549325879753008581696162406400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host356 Erdos23Certificate90H8Core.tags356_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host356 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number356_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host356 = -103718898036068060071234833316761600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host356 Erdos23Certificate90H8Core.tags356_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host356 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number356_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host356 = -264887735595832605909729120229785600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host356 Erdos23Certificate90H8Core.tags356_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host356 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number356_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host356 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host356 = -1339868843675979132982320670584384000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost356
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host356 = -262979045665101183938218226035200 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host356).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked357 : score (matrix 8 0x100a5b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host357 = matrix 8 0x100a5b3 :=
    Erdos23Certificate90H8.padded_eq 0x100a5b3 Erdos23Certificate90H8Core.padding357 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host357 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host357 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags357_2, Erdos23Certificate90H8Core.tagOK357_2, Erdos23Certificate90H8Core.tagLabel357_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host357 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags357_3, Erdos23Certificate90H8Core.tagOK357_3, Erdos23Certificate90H8Core.tagLabel357_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host357 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags357_4, Erdos23Certificate90H8Core.tagOK357_4, Erdos23Certificate90H8Core.tagLabel357_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host357 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags357_5, Erdos23Certificate90H8Core.tagOK357_5, Erdos23Certificate90H8Core.tagLabel357_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host357 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags357_6, Erdos23Certificate90H8Core.tagOK357_6, Erdos23Certificate90H8Core.tagLabel357_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host357 = -34045932897439132336128000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host357 tags4 tags5).trans Erdos23Certificate90H8Core.number357_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host357 = 30216131140457687040000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host357 Erdos23Certificate90H8Core.tags357_5 Erdos23Certificate90H8Core.tagOK357_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host357 tags5).trans (hs.trans Erdos23Certificate90H8Core.number357_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host357 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host357 tags6).trans Erdos23Certificate90H8Core.number357_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host357 = -297677441085788815349760000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host357 tags6).trans Erdos23Certificate90H8Core.number357_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host357 = 110085438259774110228480000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host357 tags6).trans Erdos23Certificate90H8Core.number357_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host357 = -191047724540660861153280000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host357 tags6).trans Erdos23Certificate90H8Core.number357_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host357 = -253029657403223567032320000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host357 tags6).trans Erdos23Certificate90H8Core.number357_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host357 = 54600920556311673815040000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host357 tags6).trans Erdos23Certificate90H8Core.number357_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host357 = 881591857018261400309760000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host357 tags6).trans Erdos23Certificate90H8Core.number357_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host357 = -115286618276690803434852950028257280 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host357 Erdos23Certificate90H8Core.tags357_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host357 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number357_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host357 = 53663981181352581120842654672486400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host357 Erdos23Certificate90H8Core.tags357_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host357 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number357_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host357 = 16909614656772451906485582279475200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host357 Erdos23Certificate90H8Core.tags357_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host357 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number357_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host357 = -74631832220702173775677970594549760 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host357 Erdos23Certificate90H8Core.tags357_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host357 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number357_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host357 = 666622037015068481257289942785474560 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host357 Erdos23Certificate90H8Core.tags357_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host357 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number357_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host357 = -299646786598225373312776985408409600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host357 Erdos23Certificate90H8Core.tags357_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host357 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number357_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host357 = -1141313376391169285936775311491276800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host357 Erdos23Certificate90H8Core.tags357_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host357 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number357_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host357 = 1191116992800618075733254084306862080 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host357 Erdos23Certificate90H8Core.tags357_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host357 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number357_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host357 = 25855240450322733060831469169141760 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host357 Erdos23Certificate90H8Core.tags357_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host357 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number357_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host357 = 6731258597950793985045007410585600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host357 Erdos23Certificate90H8Core.tags357_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host357 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number357_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host357 = -189742952638221387095060394393600000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host357 Erdos23Certificate90H8Core.tags357_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host357 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number357_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host357 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host357 = -441234197066078888210805039187737600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost357
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host357 = -263047441310299180407910479805440 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host357).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked358 : score (matrix 8 0x200a5b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host358 = matrix 8 0x200a5b3 :=
    Erdos23Certificate90H8.padded_eq 0x200a5b3 Erdos23Certificate90H8Core.padding358 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host358 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host358 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags358_2, Erdos23Certificate90H8Core.tagOK358_2, Erdos23Certificate90H8Core.tagLabel358_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host358 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags358_3, Erdos23Certificate90H8Core.tagOK358_3, Erdos23Certificate90H8Core.tagLabel358_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host358 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags358_4, Erdos23Certificate90H8Core.tagOK358_4, Erdos23Certificate90H8Core.tagLabel358_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host358 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags358_5, Erdos23Certificate90H8Core.tagOK358_5, Erdos23Certificate90H8Core.tagLabel358_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host358 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags358_6, Erdos23Certificate90H8Core.tagOK358_6, Erdos23Certificate90H8Core.tagLabel358_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host358 = -1010735647780764231051264000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host358 tags4 tags5).trans Erdos23Certificate90H8Core.number358_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host358 = 30216131140457687040000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host358 Erdos23Certificate90H8Core.tags358_5 Erdos23Certificate90H8Core.tagOK358_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host358 tags5).trans (hs.trans Erdos23Certificate90H8Core.number358_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host358 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host358 tags6).trans Erdos23Certificate90H8Core.number358_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host358 = 91973184337385682186240000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host358 tags6).trans Erdos23Certificate90H8Core.number358_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host358 = -172526923625581129651200000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host358 tags6).trans Erdos23Certificate90H8Core.number358_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host358 = 1302072134925660978459164615331840000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host358 tags6).trans Erdos23Certificate90H8Core.number358_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host358 = -201067582456134351175680000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host358 tags6).trans Erdos23Certificate90H8Core.number358_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host358 = -97790289516254788992000000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host358 tags6).trans Erdos23Certificate90H8Core.number358_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host358 = -37974229604242440408917563392000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host358 tags6).trans Erdos23Certificate90H8Core.number358_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host358 = 280801064364641637742673232615567360 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host358 Erdos23Certificate90H8Core.tags358_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host358 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number358_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host358 = 237901204934239458014979107945656320 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host358 Erdos23Certificate90H8Core.tags358_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host358 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number358_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host358 = 78665352752492705730149557921382400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host358 Erdos23Certificate90H8Core.tags358_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host358 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number358_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host358 = 69942050183577233501710767952957440 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host358 Erdos23Certificate90H8Core.tags358_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host358 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number358_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host358 = 75010602026329304152076494661099520 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host358 Erdos23Certificate90H8Core.tags358_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host358 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number358_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host358 = 144761180390229161380500502241587200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host358 Erdos23Certificate90H8Core.tags358_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host358 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number358_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host358 = 567859537411694963731896027095162880 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host358 Erdos23Certificate90H8Core.tags358_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host358 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number358_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host358 = 285063720472105157248583337280143360 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host358 Erdos23Certificate90H8Core.tags358_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host358 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number358_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host358 = 46392560895445986504609997795998720 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host358 Erdos23Certificate90H8Core.tags358_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host358 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number358_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host358 = -240204053394917373786614257657651200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host358 Erdos23Certificate90H8Core.tags358_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host358 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number358_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host358 = 12874802728414358389782963467059200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host358 Erdos23Certificate90H8Core.tags358_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host358 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number358_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host358 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host358 = -1501433752477738816204251551047526400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost358
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host358 = -262696918320619219052121960115200 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host358).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked359 : score (matrix 8 0x400a5b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host359 = matrix 8 0x400a5b3 :=
    Erdos23Certificate90H8.padded_eq 0x400a5b3 Erdos23Certificate90H8Core.padding359 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host359 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host359 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags359_2, Erdos23Certificate90H8Core.tagOK359_2, Erdos23Certificate90H8Core.tagLabel359_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host359 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags359_3, Erdos23Certificate90H8Core.tagOK359_3, Erdos23Certificate90H8Core.tagLabel359_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host359 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags359_4, Erdos23Certificate90H8Core.tagOK359_4, Erdos23Certificate90H8Core.tagLabel359_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host359 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags359_5, Erdos23Certificate90H8Core.tagOK359_5, Erdos23Certificate90H8Core.tagLabel359_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host359 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags359_6, Erdos23Certificate90H8Core.tagOK359_6, Erdos23Certificate90H8Core.tagLabel359_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host359 = 310421873956874075827200000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host359 tags4 tags5).trans Erdos23Certificate90H8Core.number359_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host359 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host359 Erdos23Certificate90H8Core.tags359_5 Erdos23Certificate90H8Core.tagOK359_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host359 tags5).trans (hs.trans Erdos23Certificate90H8Core.number359_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host359 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host359 tags6).trans Erdos23Certificate90H8Core.number359_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host359 = -172707385518960643169280000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host359 tags6).trans Erdos23Certificate90H8Core.number359_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host359 = -864277631686865825775623418527232000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host359 tags6).trans Erdos23Certificate90H8Core.number359_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host359 = -277268187133027805265923380614144000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host359 tags6).trans Erdos23Certificate90H8Core.number359_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host359 = -338262726150901849651200000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host359 tags6).trans Erdos23Certificate90H8Core.number359_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host359 = 536345363500500302622720000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host359 tags6).trans Erdos23Certificate90H8Core.number359_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host359 = -43948356144646465290240000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host359 tags6).trans Erdos23Certificate90H8Core.number359_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host359 = -59797235308978048367362867750932480 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host359 Erdos23Certificate90H8Core.tags359_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host359 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number359_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host359 = 18274149950690773749803296796098560 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host359 Erdos23Certificate90H8Core.tags359_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host359 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number359_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host359 = 67873775459703871353469239081369600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host359 Erdos23Certificate90H8Core.tags359_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host359 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number359_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host359 = 902209996855721598459552345610321920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host359 Erdos23Certificate90H8Core.tags359_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host359 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number359_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host359 = 411731577421920117610800767016130560 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host359 Erdos23Certificate90H8Core.tags359_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host359 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number359_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host359 = 186330446751211970562402008716339200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host359 Erdos23Certificate90H8Core.tags359_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host359 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number359_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host359 = -401773656995370152481696601926574080 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host359 Erdos23Certificate90H8Core.tags359_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host359 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number359_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host359 = 703778149588479272478020746621992960 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host359 Erdos23Certificate90H8Core.tags359_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host359 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number359_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host359 = -90891152539029586730163518340679680 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host359 Erdos23Certificate90H8Core.tags359_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host359 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number359_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host359 = -117820741664544685841284669015603200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host359 Erdos23Certificate90H8Core.tags359_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host359 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number359_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host359 = -20680129725300037267916235846451200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host359 Erdos23Certificate90H8Core.tags359_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host359 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number359_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host359 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host359 = -749800682917293624076580702772960000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost359
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host359 = -262552299816741253302990952323840 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host359).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
