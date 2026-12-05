import Erdos23Certificate90H8BlockAssembly
import Erdos23Certificate90H8HostPadding
import Erdos23Certificate90H8CoreHost180Pairs
import Erdos23Certificate90H8CoreHost180Grams
import Erdos23Certificate90H8WideWindow180
import Erdos23Certificate90H8CoreHost181Pairs
import Erdos23Certificate90H8CoreHost181Grams
import Erdos23Certificate90H8CoreHost182Pairs
import Erdos23Certificate90H8CoreHost182Grams
import Erdos23Certificate90H8CoreHost183Pairs
import Erdos23Certificate90H8CoreHost183Grams
import Erdos23Certificate90H8CoreHost184Pairs
import Erdos23Certificate90H8CoreHost184Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked180 : score (matrix 8 0x6049b13) < 0 := by
  have padded : Erdos23Certificate90H8Core.host180 = matrix 8 0x6049b13 :=
    Erdos23Certificate90H8.padded_eq 0x6049b13 Erdos23Certificate90H8Core.padding180 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host180 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host180 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags180_2, Erdos23Certificate90H8Core.tagOK180_2, Erdos23Certificate90H8Core.tagLabel180_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host180 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags180_3, Erdos23Certificate90H8Core.tagOK180_3, Erdos23Certificate90H8Core.tagLabel180_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host180 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags180_4, Erdos23Certificate90H8Core.tagOK180_4, Erdos23Certificate90H8Core.tagLabel180_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host180 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags180_5, Erdos23Certificate90H8Core.tagOK180_5, Erdos23Certificate90H8Core.tagLabel180_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host180 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags180_6, Erdos23Certificate90H8Core.tagOK180_6, Erdos23Certificate90H8Core.tagLabel180_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host180 = -3032601812638822167625728000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host180 tags4 tags5).trans Erdos23Certificate90H8Core.number180_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host180 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host180 Erdos23Certificate90H8Core.tags180_5 Erdos23Certificate90H8Core.tagOK180_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host180 tags5).trans (hs.trans Erdos23Certificate90H8Core.number180_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host180 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host180 tags6).trans Erdos23Certificate90H8Core.number180_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host180 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host180 tags6).trans Erdos23Certificate90H8Core.number180_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host180 = -82615762262841921146880000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host180 tags6).trans Erdos23Certificate90H8Core.number180_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host180 = -477378862973378916802560000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host180 tags6).trans Erdos23Certificate90H8Core.number180_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host180 = -2545495657390069094430720000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host180 tags6).trans Erdos23Certificate90H8Core.number180_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host180 = 2030912720310790632172223779872768000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host180 tags6).trans Erdos23Certificate90H8Core.number180_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host180 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host180 tags6).trans Erdos23Certificate90H8Core.number180_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host180 = 1459427354678971902280454128159672320 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host180 Erdos23Certificate90H8Core.tags180_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host180 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number180_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host180 = 233546416715292120345976980862740480 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host180 Erdos23Certificate90H8Core.tags180_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host180 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number180_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host180 = 63963579429323767447750639219507200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host180 Erdos23Certificate90H8Core.tags180_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host180 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number180_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host180 = -188952859529808716856283660467118080 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host180 Erdos23Certificate90H8Core.tags180_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host180 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number180_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host180 = 366720529616023100258123121886371840 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host180 Erdos23Certificate90H8Core.tags180_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host180 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number180_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host180 = 160892256531787002693594011750400000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host180 Erdos23Certificate90H8Core.tags180_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host180 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number180_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host180 = -219257753805355967287683572021944320 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host180 Erdos23Certificate90H8Core.tags180_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host180 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number180_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host180 = -1060451688327703068753105372564480000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host180 Erdos23Certificate90H8Core.tags180_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host180 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number180_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host180 = -35232901203396700594783965769251840 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host180 Erdos23Certificate90H8Core.tags180_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host180 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number180_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host180 = -78956342103259994361680017680076800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host180 Erdos23Certificate90H8Core.tags180_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host180 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number180_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host180 = 483540652655622363772818511508275200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host180 Erdos23Certificate90H8Core.tags180_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host180 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number180_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host180 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host180 = 2921677483569862032808568992605312000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost180
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host180 = -262646726963626079914422637824000 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host180).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked181 : score (matrix 8 0xc049b13) < 0 := by
  have padded : Erdos23Certificate90H8Core.host181 = matrix 8 0xc049b13 :=
    Erdos23Certificate90H8.padded_eq 0xc049b13 Erdos23Certificate90H8Core.padding181 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host181 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host181 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags181_2, Erdos23Certificate90H8Core.tagOK181_2, Erdos23Certificate90H8Core.tagLabel181_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host181 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags181_3, Erdos23Certificate90H8Core.tagOK181_3, Erdos23Certificate90H8Core.tagLabel181_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host181 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags181_4, Erdos23Certificate90H8Core.tagOK181_4, Erdos23Certificate90H8Core.tagLabel181_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host181 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags181_5, Erdos23Certificate90H8Core.tagOK181_5, Erdos23Certificate90H8Core.tagLabel181_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host181 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags181_6, Erdos23Certificate90H8Core.tagOK181_6, Erdos23Certificate90H8Core.tagLabel181_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host181 = -2125069950578105218609152000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host181 tags4 tags5).trans Erdos23Certificate90H8Core.number181_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host181 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host181 Erdos23Certificate90H8Core.tags181_5 Erdos23Certificate90H8Core.tagOK181_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host181 tags5).trans (hs.trans Erdos23Certificate90H8Core.number181_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host181 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host181 tags6).trans Erdos23Certificate90H8Core.number181_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host181 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host181 tags6).trans Erdos23Certificate90H8Core.number181_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host181 = 0 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host181 tags6).trans Erdos23Certificate90H8Core.number181_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host181 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host181 tags6).trans Erdos23Certificate90H8Core.number181_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host181 = 1204961325325204270602240000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host181 tags6).trans Erdos23Certificate90H8Core.number181_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host181 = 1202427840641456056320000000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host181 tags6).trans Erdos23Certificate90H8Core.number181_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host181 = 404537890629125729710080000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host181 tags6).trans Erdos23Certificate90H8Core.number181_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host181 = 1230275843764024810448090164975349760 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host181 Erdos23Certificate90H8Core.tags181_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host181 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number181_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host181 = 669120490213208482176034966100090880 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host181 Erdos23Certificate90H8Core.tags181_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host181 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number181_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host181 = 61083818143530496899986551062528000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host181 Erdos23Certificate90H8Core.tags181_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host181 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number181_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host181 = -38640085381763500705049445704663040 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host181 Erdos23Certificate90H8Core.tags181_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host181 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number181_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host181 = 187294095418260373494363198548213760 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host181 Erdos23Certificate90H8Core.tags181_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host181 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number181_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host181 = 259637726013619785997379475824640000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host181 Erdos23Certificate90H8Core.tags181_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host181 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number181_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host181 = 569067928252384181987702112689848320 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host181 Erdos23Certificate90H8Core.tags181_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host181 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number181_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host181 = -1525659746166267516574130680732385280 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host181 Erdos23Certificate90H8Core.tags181_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host181 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number181_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host181 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host181 Erdos23Certificate90H8Core.tags181_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host181 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number181_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host181 = -70979435726188191182014539610828800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host181 Erdos23Certificate90H8Core.tags181_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host181 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number181_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host181 = 122204887291456603418872543002624000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host181 Erdos23Certificate90H8Core.tags181_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host181 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number181_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host181 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host181 = -2150525319527518843047771912376204800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost181
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host181 = -262691687572479063369566220787200 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host181).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked182 : score (matrix 8 0x50a4873) < 0 := by
  have padded : Erdos23Certificate90H8Core.host182 = matrix 8 0x50a4873 :=
    Erdos23Certificate90H8.padded_eq 0x50a4873 Erdos23Certificate90H8Core.padding182 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host182 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host182 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags182_2, Erdos23Certificate90H8Core.tagOK182_2, Erdos23Certificate90H8Core.tagLabel182_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host182 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags182_3, Erdos23Certificate90H8Core.tagOK182_3, Erdos23Certificate90H8Core.tagLabel182_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host182 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags182_4, Erdos23Certificate90H8Core.tagOK182_4, Erdos23Certificate90H8Core.tagLabel182_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host182 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags182_5, Erdos23Certificate90H8Core.tagOK182_5, Erdos23Certificate90H8Core.tagLabel182_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host182 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags182_6, Erdos23Certificate90H8Core.tagOK182_6, Erdos23Certificate90H8Core.tagLabel182_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host182 = -2317940153823055013683200000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host182 tags4 tags5).trans Erdos23Certificate90H8Core.number182_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host182 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host182 Erdos23Certificate90H8Core.tags182_5 Erdos23Certificate90H8Core.tagOK182_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host182 tags5).trans (hs.trans Erdos23Certificate90H8Core.number182_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host182 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host182 tags6).trans Erdos23Certificate90H8Core.number182_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host182 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host182 tags6).trans Erdos23Certificate90H8Core.number182_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host182 = -47670144037217217331200000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host182 tags6).trans Erdos23Certificate90H8Core.number182_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host182 = -252746522396621521551360000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host182 tags6).trans Erdos23Certificate90H8Core.number182_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host182 = 4220820259395552557015040000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host182 tags6).trans Erdos23Certificate90H8Core.number182_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host182 = 2171404674470926953162744371601408000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host182 tags6).trans Erdos23Certificate90H8Core.number182_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host182 = 1767489214860847070208000000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host182 tags6).trans Erdos23Certificate90H8Core.number182_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host182 = -845574155125623539469245559315456000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host182 Erdos23Certificate90H8Core.tags182_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host182 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number182_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host182 = -1244819720342058798067520811658997760 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host182 Erdos23Certificate90H8Core.tags182_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host182 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number182_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host182 = 61747153372001840994997688549376000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host182 Erdos23Certificate90H8Core.tags182_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host182 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number182_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host182 = -206858695394528707817904484220559360 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host182 Erdos23Certificate90H8Core.tags182_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host182 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number182_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host182 = -144678964594140712942967127127326720 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host182 Erdos23Certificate90H8Core.tags182_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host182 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number182_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host182 = 110875879623767929916723918202470400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host182 Erdos23Certificate90H8Core.tags182_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host182 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number182_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host182 = 177096657951598555200747954611404800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host182 Erdos23Certificate90H8Core.tags182_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host182 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number182_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host182 = -2652676831798613838205589093680742400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host182 Erdos23Certificate90H8Core.tags182_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host182 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number182_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host182 = 62696003657674198985381028900710400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host182 Erdos23Certificate90H8Core.tags182_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host182 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number182_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host182 = -95805865624779592742252802381926400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host182 Erdos23Certificate90H8Core.tags182_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host182 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number182_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host182 = 22953442599970942792269588155596800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host182 Erdos23Certificate90H8Core.tags182_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host182 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number182_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host182 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host182 = -786574456718974451729682833118412800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost182
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host182 = -262223923273345265018161482455040 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host182).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked183 : score (matrix 8 0xe049b13) < 0 := by
  have padded : Erdos23Certificate90H8Core.host183 = matrix 8 0xe049b13 :=
    Erdos23Certificate90H8.padded_eq 0xe049b13 Erdos23Certificate90H8Core.padding183 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host183 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host183 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags183_2, Erdos23Certificate90H8Core.tagOK183_2, Erdos23Certificate90H8Core.tagLabel183_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host183 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags183_3, Erdos23Certificate90H8Core.tagOK183_3, Erdos23Certificate90H8Core.tagLabel183_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host183 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags183_4, Erdos23Certificate90H8Core.tagOK183_4, Erdos23Certificate90H8Core.tagLabel183_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host183 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags183_5, Erdos23Certificate90H8Core.tagOK183_5, Erdos23Certificate90H8Core.tagLabel183_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host183 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags183_6, Erdos23Certificate90H8Core.tagOK183_6, Erdos23Certificate90H8Core.tagLabel183_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host183 = -2759699083012947543638016000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host183 tags4 tags5).trans Erdos23Certificate90H8Core.number183_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host183 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host183 Erdos23Certificate90H8Core.tags183_5 Erdos23Certificate90H8Core.tagOK183_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host183 tags5).trans (hs.trans Erdos23Certificate90H8Core.number183_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host183 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host183 tags6).trans Erdos23Certificate90H8Core.number183_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host183 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host183 tags6).trans Erdos23Certificate90H8Core.number183_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host183 = 0 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host183 tags6).trans Erdos23Certificate90H8Core.number183_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host183 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host183 tags6).trans Erdos23Certificate90H8Core.number183_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host183 = -1533992502034719913697280000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host183 tags6).trans Erdos23Certificate90H8Core.number183_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host183 = -3113515003427519825756160000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host183 tags6).trans Erdos23Certificate90H8Core.number183_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host183 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host183 tags6).trans Erdos23Certificate90H8Core.number183_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host183 = 5620542383306087164492094942669537280 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host183 Erdos23Certificate90H8Core.tags183_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host183 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number183_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host183 = 779446792271787492232236104891596800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host183 Erdos23Certificate90H8Core.tags183_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host183 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number183_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host183 = 132129866461001698842310720998604800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host183 Erdos23Certificate90H8Core.tags183_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host183 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number183_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host183 = 874359382099316291122550124041994240 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host183 Erdos23Certificate90H8Core.tags183_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host183 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number183_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host183 = 1087734218175146962594205473715159040 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host183 Erdos23Certificate90H8Core.tags183_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host183 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number183_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host183 = 433703073686962116683396055262003200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host183 Erdos23Certificate90H8Core.tags183_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host183 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number183_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host183 = -1532132391206376812142158413635256320 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host183 Erdos23Certificate90H8Core.tags183_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host183 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number183_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host183 = -2281112621382017701891382722175139840 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host183 Erdos23Certificate90H8Core.tags183_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host183 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number183_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host183 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host183 Erdos23Certificate90H8Core.tags183_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host183 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number183_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host183 = -186792871462702709631740771744563200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host183 Erdos23Certificate90H8Core.tags183_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host183 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number183_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host183 = 434832960264828340494896030298931200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host183 Erdos23Certificate90H8Core.tags183_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host183 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number183_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host183 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host183 = 2044232595993102649514656335427737600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost183
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host183 = -263200268051790780392120249395200 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host183).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked184 : score (matrix 8 0xd0a4873) < 0 := by
  have padded : Erdos23Certificate90H8Core.host184 = matrix 8 0xd0a4873 :=
    Erdos23Certificate90H8.padded_eq 0xd0a4873 Erdos23Certificate90H8Core.padding184 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host184 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host184 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags184_2, Erdos23Certificate90H8Core.tagOK184_2, Erdos23Certificate90H8Core.tagLabel184_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host184 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags184_3, Erdos23Certificate90H8Core.tagOK184_3, Erdos23Certificate90H8Core.tagLabel184_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host184 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags184_4, Erdos23Certificate90H8Core.tagOK184_4, Erdos23Certificate90H8Core.tagLabel184_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host184 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags184_5, Erdos23Certificate90H8Core.tagOK184_5, Erdos23Certificate90H8Core.tagLabel184_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host184 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags184_6, Erdos23Certificate90H8Core.tagOK184_6, Erdos23Certificate90H8Core.tagLabel184_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host184 = -3806669041045318103040000000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host184 tags4 tags5).trans Erdos23Certificate90H8Core.number184_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host184 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host184 Erdos23Certificate90H8Core.tags184_5 Erdos23Certificate90H8Core.tagOK184_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host184 tags5).trans (hs.trans Erdos23Certificate90H8Core.number184_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host184 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host184 tags6).trans Erdos23Certificate90H8Core.number184_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host184 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host184 tags6).trans Erdos23Certificate90H8Core.number184_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host184 = 0 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host184 tags6).trans Erdos23Certificate90H8Core.number184_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host184 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host184 tags6).trans Erdos23Certificate90H8Core.number184_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host184 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host184 tags6).trans Erdos23Certificate90H8Core.number184_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host184 = 7544322006482709295328723502661632000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host184 tags6).trans Erdos23Certificate90H8Core.number184_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host184 = -246626402073606567936000000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host184 tags6).trans Erdos23Certificate90H8Core.number184_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host184 = 1062241774876065820794002555498496000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host184 Erdos23Certificate90H8Core.tags184_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host184 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number184_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host184 = 1989859301121737512271472232100659200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host184 Erdos23Certificate90H8Core.tags184_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host184 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number184_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host184 = 127823813711953671481928129013350400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host184 Erdos23Certificate90H8Core.tags184_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host184 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number184_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host184 = 1443339532235527247501304842895851520 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host184 Erdos23Certificate90H8Core.tags184_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host184 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number184_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host184 = -503060603019707278318082880235438080 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host184 Erdos23Certificate90H8Core.tags184_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host184 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number184_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host184 = 250413918765446378649825783447552000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host184 Erdos23Certificate90H8Core.tags184_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host184 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number184_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host184 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host184 Erdos23Certificate90H8Core.tags184_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host184 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number184_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host184 = -7876567996483585841179163614305976320 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host184 Erdos23Certificate90H8Core.tags184_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host184 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number184_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host184 = -97465360856048295007272688476979200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host184 Erdos23Certificate90H8Core.tags184_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host184 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number184_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host184 = -139602190768345390722733097758310400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host184 Erdos23Certificate90H8Core.tags184_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host184 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number184_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host184 = 177493552412278848114047758132838400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host184 Erdos23Certificate90H8Core.tags184_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host184 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number184_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host184 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host184 = 74235227140714584514553957901312000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost184
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host184 = -262467500178117547393519125012480 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host184).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
