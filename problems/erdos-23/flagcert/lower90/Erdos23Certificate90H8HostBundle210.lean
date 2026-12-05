import Erdos23Certificate90H8BlockAssembly
import Erdos23Certificate90H8HostPadding
import Erdos23Certificate90H8CoreQuad54Proof
import Erdos23Certificate90H8CoreQuad53Proof
import Erdos23Certificate90H8CoreBoost51Proof
import Erdos23Certificate90H8CoreHalf50Proof
import Erdos23Certificate90H8CoreBoost49Proof
import Erdos23Certificate90H8CoreQuad48Proof
import Erdos23Certificate90H8CoreBoost47Proof
import Erdos23Certificate90H8CoreHalf46Proof
import Erdos23Certificate90H8CoreQuad44Proof
import Erdos23Certificate90H8CoreBoost41Proof
import Erdos23Certificate90H8CoreBoost38Proof
import Erdos23Certificate90H8CoreHost210Pairs
import Erdos23Certificate90H8CoreHost210Grams
import Erdos23Certificate90H8WideWindow210
import Erdos23Certificate90H8CoreHost211Pairs
import Erdos23Certificate90H8CoreHost211Grams
import Erdos23Certificate90H8CoreHost212Pairs
import Erdos23Certificate90H8CoreHost212Grams
import Erdos23Certificate90H8CoreHost213Pairs
import Erdos23Certificate90H8CoreHost213Grams
import Erdos23Certificate90H8CoreHost214Pairs
import Erdos23Certificate90H8CoreHost214Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked210 : score (matrix 8 0x73) < 0 := by
  have padded : Erdos23Certificate90H8Core.host210 = matrix 8 0x73 :=
    Erdos23Certificate90H8.padded_eq 0x73 Erdos23Certificate90H8Core.padding210 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host210 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host210 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags210_2, Erdos23Certificate90H8Core.tagOK210_2, Erdos23Certificate90H8Core.tagLabel210_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host210 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags210_3, Erdos23Certificate90H8Core.tagOK210_3, Erdos23Certificate90H8Core.tagLabel210_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host210 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags210_4, Erdos23Certificate90H8Core.tagOK210_4, Erdos23Certificate90H8Core.tagLabel210_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host210 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags210_5, Erdos23Certificate90H8Core.tagOK210_5, Erdos23Certificate90H8Core.tagLabel210_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host210 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags210_6, Erdos23Certificate90H8Core.tagOK210_6, Erdos23Certificate90H8Core.tagLabel210_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host210 = 126024529861355742296064000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host210 tags4 tags5).trans Erdos23Certificate90H8Core.number210_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host210 = 73382032769682954240000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host210 Erdos23Certificate90H8Core.tags210_5 Erdos23Certificate90H8Core.tagOK210_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host210 tags5).trans (hs.trans Erdos23Certificate90H8Core.number210_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host210 = -968871997197974914007040000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host210 tags6).trans Erdos23Certificate90H8Core.number210_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host210 = 963274518304668062760960000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host210 tags6).trans Erdos23Certificate90H8Core.number210_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host210 = 522997157715237848079360000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host210 tags6).trans Erdos23Certificate90H8Core.number210_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host210 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host210 tags6).trans Erdos23Certificate90H8Core.number210_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host210 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host210 tags6).trans Erdos23Certificate90H8Core.number210_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host210 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host210 tags6).trans Erdos23Certificate90H8Core.number210_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host210 = 2159631647129911638942720000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host210 tags6).trans Erdos23Certificate90H8Core.number210_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host210 = 45785766054122014555231868255846400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host210 Erdos23Certificate90H8Core.tags210_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host210 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number210_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host210 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host210 Erdos23Certificate90H8Core.tags210_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host210 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number210_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host210 = -21707223440614224137655809974272000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host210 symm Erdos23Certificate90H8Core.tags210_2 Erdos23Certificate90H8Core.tagOK210_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host210 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number210_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host210 = 1451269098272381020679979865971118080 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host210 Erdos23Certificate90H8Core.tags210_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host210 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number210_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host210 = -106411280887087176430309155552460800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host210 Erdos23Certificate90H8Core.tags210_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host210 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number210_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host210 = 7214027017160836858003800406732800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host210 symm Erdos23Certificate90H8Core.tags210_3 Erdos23Certificate90H8Core.tagOK210_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host210 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number210_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host210 = -1396251049667555339297421513605591040 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host210 Erdos23Certificate90H8Core.tags210_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host210 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number210_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host210 = -198453224040596294228659337763225600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host210 Erdos23Certificate90H8Core.tags210_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host210 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number210_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host210 = -112636924321048882328105143902259200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host210 Erdos23Certificate90H8Core.tags210_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host210 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number210_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host210 = 405724445692542478391716688133888000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host210 symm Erdos23Certificate90H8Core.tags210_3 Erdos23Certificate90H8Core.tagOK210_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host210 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number210_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host210 = 861574610801319529868765988854169600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host210 symm Erdos23Certificate90H8Core.tags210_3 Erdos23Certificate90H8Core.tagOK210_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host210 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number210_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host210 = -2907000643165605370137600000000000000 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host210 = -905808707987504615821266537303475200 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost210
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host210 = -263217089604689715255286479528960 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host210).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked211 : score (matrix 8 0x473) < 0 := by
  have padded : Erdos23Certificate90H8Core.host211 = matrix 8 0x473 :=
    Erdos23Certificate90H8.padded_eq 0x473 Erdos23Certificate90H8Core.padding211 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host211 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host211 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags211_2, Erdos23Certificate90H8Core.tagOK211_2, Erdos23Certificate90H8Core.tagLabel211_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host211 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags211_3, Erdos23Certificate90H8Core.tagOK211_3, Erdos23Certificate90H8Core.tagLabel211_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host211 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags211_4, Erdos23Certificate90H8Core.tagOK211_4, Erdos23Certificate90H8Core.tagLabel211_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host211 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags211_5, Erdos23Certificate90H8Core.tagOK211_5, Erdos23Certificate90H8Core.tagLabel211_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host211 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags211_6, Erdos23Certificate90H8Core.tagOK211_6, Erdos23Certificate90H8Core.tagLabel211_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host211 = 483550235487130242816000000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host211 tags4 tags5).trans Erdos23Certificate90H8Core.number211_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host211 = -133814295050598328320000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host211 Erdos23Certificate90H8Core.tags211_5 Erdos23Certificate90H8Core.tagOK211_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host211 tags5).trans (hs.trans Erdos23Certificate90H8Core.number211_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host211 = 875498116135616233666560000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host211 tags6).trans Erdos23Certificate90H8Core.number211_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host211 = -987516086708682296156160000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host211 tags6).trans Erdos23Certificate90H8Core.number211_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host211 = 164839330269132626257920000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host211 tags6).trans Erdos23Certificate90H8Core.number211_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host211 = -143207829476147558707200000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host211 tags6).trans Erdos23Certificate90H8Core.number211_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host211 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host211 tags6).trans Erdos23Certificate90H8Core.number211_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host211 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host211 tags6).trans Erdos23Certificate90H8Core.number211_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host211 = -1234606686730432930252800000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host211 tags6).trans Erdos23Certificate90H8Core.number211_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host211 = 1151327908112457503010220546891530240 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host211 Erdos23Certificate90H8Core.tags211_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host211 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number211_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host211 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host211 Erdos23Certificate90H8Core.tags211_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host211 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number211_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host211 = -40062258465429859118257616643686400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host211 symm Erdos23Certificate90H8Core.tags211_2 Erdos23Certificate90H8Core.tagOK211_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host211 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number211_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host211 = 286881331319290743418359576159436800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host211 Erdos23Certificate90H8Core.tags211_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host211 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number211_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host211 = -39966098401687512088466543446917120 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host211 Erdos23Certificate90H8Core.tags211_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host211 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number211_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host211 = -104652280733546082476680424538624000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host211 symm Erdos23Certificate90H8Core.tags211_3 Erdos23Certificate90H8Core.tagOK211_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host211 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number211_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host211 = 1423363134536905520992322939577016320 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host211 Erdos23Certificate90H8Core.tags211_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host211 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number211_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host211 = 241972001980386728064237380815257600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host211 Erdos23Certificate90H8Core.tags211_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host211 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number211_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host211 = 290176894822186394636369390969241600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host211 Erdos23Certificate90H8Core.tags211_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host211 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number211_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host211 = 199805671373621208901788274936012800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host211 symm Erdos23Certificate90H8Core.tags211_3 Erdos23Certificate90H8Core.tagOK211_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host211 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number211_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host211 = 246889245641441700855651763912704000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host211 symm Erdos23Certificate90H8Core.tags211_3 Erdos23Certificate90H8Core.tagOK211_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host211 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number211_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host211 = -2938357669058453047633920000000000000 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host211 = 257616146427161858876729076210892800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost211
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host211 = -263188519646853257325635157135360 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host211).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked212 : score (matrix 8 0x8473) < 0 := by
  have padded : Erdos23Certificate90H8Core.host212 = matrix 8 0x8473 :=
    Erdos23Certificate90H8.padded_eq 0x8473 Erdos23Certificate90H8Core.padding212 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host212 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host212 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags212_2, Erdos23Certificate90H8Core.tagOK212_2, Erdos23Certificate90H8Core.tagLabel212_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host212 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags212_3, Erdos23Certificate90H8Core.tagOK212_3, Erdos23Certificate90H8Core.tagLabel212_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host212 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags212_4, Erdos23Certificate90H8Core.tagOK212_4, Erdos23Certificate90H8Core.tagLabel212_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host212 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags212_5, Erdos23Certificate90H8Core.tagOK212_5, Erdos23Certificate90H8Core.tagLabel212_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host212 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags212_6, Erdos23Certificate90H8Core.tagOK212_6, Erdos23Certificate90H8Core.tagLabel212_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host212 = 807595457860537063280640000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host212 tags4 tags5).trans Erdos23Certificate90H8Core.number212_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host212 = -267628590101196656640000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host212 Erdos23Certificate90H8Core.tags212_5 Erdos23Certificate90H8Core.tagOK212_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host212 tags5).trans (hs.trans Erdos23Certificate90H8Core.number212_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host212 = 1059365386872201655572480000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host212 tags6).trans Erdos23Certificate90H8Core.number212_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host212 = -67917930063664498836480000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host212 tags6).trans Erdos23Certificate90H8Core.number212_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host212 = -446550845394642024960000000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host212 tags6).trans Erdos23Certificate90H8Core.number212_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host212 = -407579028573598400977920000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host212 tags6).trans Erdos23Certificate90H8Core.number212_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host212 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host212 tags6).trans Erdos23Certificate90H8Core.number212_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host212 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host212 tags6).trans Erdos23Certificate90H8Core.number212_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host212 = -728270818394763204126720000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host212 tags6).trans Erdos23Certificate90H8Core.number212_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host212 = 2586912467477404636363565386137600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host212 Erdos23Certificate90H8Core.tags212_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host212 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number212_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host212 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host212 Erdos23Certificate90H8Core.tags212_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host212 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number212_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host212 = -157890366191949267139499926609920000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host212 symm Erdos23Certificate90H8Core.tags212_2 Erdos23Certificate90H8Core.tagOK212_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host212 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number212_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host212 = 768471674762995095371466901482455040 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host212 Erdos23Certificate90H8Core.tags212_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host212 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number212_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host212 = -9448797487916646548631018285834240 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host212 Erdos23Certificate90H8Core.tags212_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host212 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number212_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host212 = -221194530515469372301127267448422400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host212 symm Erdos23Certificate90H8Core.tags212_3 Erdos23Certificate90H8Core.tagOK212_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host212 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number212_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host212 = 2781324731233102090224868245161164800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host212 Erdos23Certificate90H8Core.tags212_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host212 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number212_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host212 = -881055890535509438152722285181501440 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host212 Erdos23Certificate90H8Core.tags212_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host212 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number212_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host212 = 503096968101950644296729623429928960 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host212 Erdos23Certificate90H8Core.tags212_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host212 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number212_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host212 = -61088706422527703681941345677772800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host212 symm Erdos23Certificate90H8Core.tags212_3 Erdos23Certificate90H8Core.tagOK212_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host212 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number212_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host212 = -167604451812652220082821987617996800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host212 symm Erdos23Certificate90H8Core.tags212_3 Erdos23Certificate90H8Core.tagOK212_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host212 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number212_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host212 = -2969714694951300725130240000000000000 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host212 = 463240472440285889053439740950067200 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost212
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host212 = -263046706640316142115754411694080 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host212).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked213 : score (matrix 8 0x208473) < 0 := by
  have padded : Erdos23Certificate90H8Core.host213 = matrix 8 0x208473 :=
    Erdos23Certificate90H8.padded_eq 0x208473 Erdos23Certificate90H8Core.padding213 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host213 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host213 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags213_2, Erdos23Certificate90H8Core.tagOK213_2, Erdos23Certificate90H8Core.tagLabel213_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host213 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags213_3, Erdos23Certificate90H8Core.tagOK213_3, Erdos23Certificate90H8Core.tagLabel213_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host213 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags213_4, Erdos23Certificate90H8Core.tagOK213_4, Erdos23Certificate90H8Core.tagLabel213_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host213 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags213_5, Erdos23Certificate90H8Core.tagOK213_5, Erdos23Certificate90H8Core.tagLabel213_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host213 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags213_6, Erdos23Certificate90H8Core.tagOK213_6, Erdos23Certificate90H8Core.tagLabel213_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host213 = 1148808349841706435796992000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host213 tags4 tags5).trans Erdos23Certificate90H8Core.number213_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host213 = -401442885151794984960000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host213 Erdos23Certificate90H8Core.tags213_5 Erdos23Certificate90H8Core.tagOK213_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host213 tags5).trans (hs.trans Erdos23Certificate90H8Core.number213_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host213 = 1243232657608787077478400000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host213 tags6).trans Erdos23Certificate90H8Core.number213_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host213 = -175609926452847932559360000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host213 tags6).trans Erdos23Certificate90H8Core.number213_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host213 = -746813788126093033758720000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host213 tags6).trans Erdos23Certificate90H8Core.number213_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host213 = -771069137437508251668480000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host213 tags6).trans Erdos23Certificate90H8Core.number213_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host213 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host213 tags6).trans Erdos23Certificate90H8Core.number213_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host213 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host213 tags6).trans Erdos23Certificate90H8Core.number213_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host213 = -1184740392534123627417600000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host213 tags6).trans Erdos23Certificate90H8Core.number213_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host213 = 529271072492908611885993100405555200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host213 Erdos23Certificate90H8Core.tags213_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host213 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number213_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host213 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host213 Erdos23Certificate90H8Core.tags213_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host213 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number213_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host213 = 205409110136542622761545111719116800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host213 symm Erdos23Certificate90H8Core.tags213_2 Erdos23Certificate90H8Core.tagOK213_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host213 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number213_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host213 = 3881248005331630878784104352799416320 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host213 Erdos23Certificate90H8Core.tags213_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host213 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number213_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host213 = -2530294487173446438273198169339330560 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host213 Erdos23Certificate90H8Core.tags213_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host213 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number213_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host213 = 146288472420235930362314843633049600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host213 symm Erdos23Certificate90H8Core.tags213_3 Erdos23Certificate90H8Core.tagOK213_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host213 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number213_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host213 = -4229730054239308107930011578784071680 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host213 Erdos23Certificate90H8Core.tags213_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host213 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number213_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host213 = 880002845347446015801257662798233600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host213 Erdos23Certificate90H8Core.tags213_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host213 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number213_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host213 = 1322408604781215431381031968108113920 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host213 Erdos23Certificate90H8Core.tags213_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host213 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number213_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host213 = -67448577671487572998685883193958400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host213 symm Erdos23Certificate90H8Core.tags213_3 Erdos23Certificate90H8Core.tagOK213_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host213 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number213_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host213 = 769912187774522040611081223811891200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host213 symm Erdos23Certificate90H8Core.tags213_3 Erdos23Certificate90H8Core.tagOK213_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host213 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number213_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host213 = -3001071720844148402626560000000000000 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host213 = 2981376515930308726846634427139315200 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost213
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host213 = -263147965454580483260940902668800 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host213).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked214 : score (matrix 8 0x408473) < 0 := by
  have padded : Erdos23Certificate90H8Core.host214 = matrix 8 0x408473 :=
    Erdos23Certificate90H8.padded_eq 0x408473 Erdos23Certificate90H8Core.padding214 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host214 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host214 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags214_2, Erdos23Certificate90H8Core.tagOK214_2, Erdos23Certificate90H8Core.tagLabel214_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host214 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags214_3, Erdos23Certificate90H8Core.tagOK214_3, Erdos23Certificate90H8Core.tagLabel214_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host214 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags214_4, Erdos23Certificate90H8Core.tagOK214_4, Erdos23Certificate90H8Core.tagLabel214_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host214 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags214_5, Erdos23Certificate90H8Core.tagOK214_5, Erdos23Certificate90H8Core.tagLabel214_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host214 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags214_6, Erdos23Certificate90H8Core.tagOK214_6, Erdos23Certificate90H8Core.tagLabel214_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host214 = 560693699376602821843968000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host214 tags4 tags5).trans Erdos23Certificate90H8Core.number214_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host214 = -151080655702288435200000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host214 Erdos23Certificate90H8Core.tags214_5 Erdos23Certificate90H8Core.tagOK214_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host214 tags5).trans (hs.trans Erdos23Certificate90H8Core.number214_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host214 = 6775504280916531718440960000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host214 tags6).trans Erdos23Certificate90H8Core.number214_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host214 = 545710796889653856384000000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host214 tags6).trans Erdos23Certificate90H8Core.number214_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host214 = -962022427920461698560000000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host214 tags6).trans Erdos23Certificate90H8Core.number214_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host214 = -2028166849424815284810240000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host214 tags6).trans Erdos23Certificate90H8Core.number214_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host214 = -272316656202681226752000000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host214 tags6).trans Erdos23Certificate90H8Core.number214_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host214 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host214 tags6).trans Erdos23Certificate90H8Core.number214_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host214 = -505167202966850478996480000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host214 tags6).trans Erdos23Certificate90H8Core.number214_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host214 = 229248760155210334669028529073766400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host214 Erdos23Certificate90H8Core.tags214_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host214 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number214_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host214 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host214 Erdos23Certificate90H8Core.tags214_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host214 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number214_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host214 = -122206825508030246390372053091942400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host214 symm Erdos23Certificate90H8Core.tags214_2 Erdos23Certificate90H8Core.tagOK214_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host214 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number214_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host214 = -1439321652729975085917576040890961920 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host214 Erdos23Certificate90H8Core.tags214_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host214 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number214_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host214 = 285013877291767014706880706695178240 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host214 Erdos23Certificate90H8Core.tags214_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host214 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number214_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host214 = -86550971986829858966588038380595200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host214 symm Erdos23Certificate90H8Core.tags214_3 Erdos23Certificate90H8Core.tagOK214_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host214 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number214_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host214 = 1943650773821713872036448608707543040 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host214 Erdos23Certificate90H8Core.tags214_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host214 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number214_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host214 = -1619178170074107050246767598799360000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host214 Erdos23Certificate90H8Core.tags214_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host214 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number214_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host214 = 26910652877215641055001839822848000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host214 Erdos23Certificate90H8Core.tags214_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host214 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number214_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host214 = -189279657018621067195633096625356800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host214 symm Erdos23Certificate90H8Core.tags214_3 Erdos23Certificate90H8Core.tagOK214_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host214 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number214_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host214 = -357660807214171154578941761342668800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host214 symm Erdos23Certificate90H8Core.tags214_3 Erdos23Certificate90H8Core.tagOK214_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host214 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number214_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host214 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host214 = -2634044044622589280498228551326880000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost214
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host214 = -263080042725608976539456158429440 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host214).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
