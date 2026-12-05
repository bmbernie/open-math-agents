import Erdos23Certificate90H8BlockAssembly
import Erdos23Certificate90H8HostPadding
import Erdos23Certificate90H8CoreHost385Pairs
import Erdos23Certificate90H8CoreHost385Grams
import Erdos23Certificate90H8WideWindow375
import Erdos23Certificate90H8CoreHost386Pairs
import Erdos23Certificate90H8CoreHost386Grams
import Erdos23Certificate90H8CoreHost387Pairs
import Erdos23Certificate90H8CoreHost387Grams
import Erdos23Certificate90H8CoreHost388Pairs
import Erdos23Certificate90H8CoreHost388Grams
import Erdos23Certificate90H8CoreHost389Pairs
import Erdos23Certificate90H8CoreHost389Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked385 : score (matrix 8 0x20e5b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host385 = matrix 8 0x20e5b3 :=
    Erdos23Certificate90H8.padded_eq 0x20e5b3 Erdos23Certificate90H8Core.padding385 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host385 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host385 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags385_2, Erdos23Certificate90H8Core.tagOK385_2, Erdos23Certificate90H8Core.tagLabel385_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host385 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags385_3, Erdos23Certificate90H8Core.tagOK385_3, Erdos23Certificate90H8Core.tagLabel385_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host385 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags385_4, Erdos23Certificate90H8Core.tagOK385_4, Erdos23Certificate90H8Core.tagLabel385_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host385 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags385_5, Erdos23Certificate90H8Core.tagOK385_5, Erdos23Certificate90H8Core.tagLabel385_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host385 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags385_6, Erdos23Certificate90H8Core.tagOK385_6, Erdos23Certificate90H8Core.tagLabel385_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host385 = -390550973594786783944704000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host385 tags4 tags5).trans Erdos23Certificate90H8Core.number385_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host385 = 21582950814612633600000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host385 Erdos23Certificate90H8Core.tags385_5 Erdos23Certificate90H8Core.tagOK385_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host385 tags5).trans (hs.trans Erdos23Certificate90H8Core.number385_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host385 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host385 tags6).trans Erdos23Certificate90H8Core.number385_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host385 = 216288079093894846832640000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host385 tags6).trans Erdos23Certificate90H8Core.number385_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host385 = 308650874119870718177280000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host385 tags6).trans Erdos23Certificate90H8Core.number385_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host385 = -2913306349943591440824951552254976000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host385 tags6).trans Erdos23Certificate90H8Core.number385_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host385 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host385 tags6).trans Erdos23Certificate90H8Core.number385_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host385 = -24233820517544414515200000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host385 tags6).trans Erdos23Certificate90H8Core.number385_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host385 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host385 tags6).trans Erdos23Certificate90H8Core.number385_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host385 = -909133528586752834992473547080540160 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host385 Erdos23Certificate90H8Core.tags385_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host385 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number385_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host385 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host385 Erdos23Certificate90H8Core.tags385_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host385 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number385_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host385 = -42558789035797086674138208052838400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host385 Erdos23Certificate90H8Core.tags385_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host385 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number385_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host385 = -490235103826230327466491767521935360 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host385 Erdos23Certificate90H8Core.tags385_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host385 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number385_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host385 = 2545395170525423127692896242850652160 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host385 Erdos23Certificate90H8Core.tags385_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host385 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number385_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host385 = 621854933912863121605872738360729600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host385 Erdos23Certificate90H8Core.tags385_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host385 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number385_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host385 = 1088386610614456318453229202298920960 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host385 Erdos23Certificate90H8Core.tags385_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host385 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number385_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host385 = 92734851546603246208866614596730880 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host385 Erdos23Certificate90H8Core.tags385_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host385 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number385_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host385 = 13982426201307987082592713718784000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host385 Erdos23Certificate90H8Core.tags385_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host385 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number385_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host385 = -282947248244574101674590966573465600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host385 Erdos23Certificate90H8Core.tags385_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host385 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number385_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host385 = 310118421238342443121180262400000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host385 Erdos23Certificate90H8Core.tags385_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host385 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number385_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host385 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host385 = -166291387914892118547239712471052800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost385
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host385 = -262883596794665865231979728990720 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host385).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked386 : score (matrix 8 0x40e5b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host386 = matrix 8 0x40e5b3 :=
    Erdos23Certificate90H8.padded_eq 0x40e5b3 Erdos23Certificate90H8Core.padding386 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host386 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host386 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags386_2, Erdos23Certificate90H8Core.tagOK386_2, Erdos23Certificate90H8Core.tagLabel386_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host386 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags386_3, Erdos23Certificate90H8Core.tagOK386_3, Erdos23Certificate90H8Core.tagLabel386_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host386 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags386_4, Erdos23Certificate90H8Core.tagOK386_4, Erdos23Certificate90H8Core.tagLabel386_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host386 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags386_5, Erdos23Certificate90H8Core.tagOK386_5, Erdos23Certificate90H8Core.tagLabel386_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host386 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags386_6, Erdos23Certificate90H8Core.tagOK386_6, Erdos23Certificate90H8Core.tagLabel386_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host386 = 8097724361484747601920000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host386 tags4 tags5).trans Erdos23Certificate90H8Core.number386_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host386 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host386 Erdos23Certificate90H8Core.tags386_5 Erdos23Certificate90H8Core.tagOK386_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host386 tags5).trans (hs.trans Erdos23Certificate90H8Core.number386_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host386 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host386 tags6).trans Erdos23Certificate90H8Core.number386_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host386 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host386 tags6).trans Erdos23Certificate90H8Core.number386_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host386 = -123375267209168064891411562828800000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host386 tags6).trans Erdos23Certificate90H8Core.number386_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host386 = 377193648412134517267906254664704000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host386 tags6).trans Erdos23Certificate90H8Core.number386_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host386 = 1276161423977022105600000000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host386 tags6).trans Erdos23Certificate90H8Core.number386_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host386 = -122031100505670487971840000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host386 tags6).trans Erdos23Certificate90H8Core.number386_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host386 = 16639250164328064430080000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host386 tags6).trans Erdos23Certificate90H8Core.number386_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host386 = -165975596994881457958644992251699200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host386 Erdos23Certificate90H8Core.tags386_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host386 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number386_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host386 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host386 Erdos23Certificate90H8Core.tags386_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host386 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number386_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host386 = 13044161889092770791730125108019200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host386 Erdos23Certificate90H8Core.tags386_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host386 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number386_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host386 = 1703648889233170528060350972761333760 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host386 Erdos23Certificate90H8Core.tags386_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host386 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number386_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host386 = -892459313078365930864867033980887040 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host386 Erdos23Certificate90H8Core.tags386_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host386 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number386_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host386 = 200200305194385283122497830092902400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host386 Erdos23Certificate90H8Core.tags386_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host386 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number386_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host386 = -467648975186794199139715509406064640 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host386 Erdos23Certificate90H8Core.tags386_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host386 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number386_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host386 = 46647267640001432639847026844549120 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host386 Erdos23Certificate90H8Core.tags386_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host386 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number386_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host386 = -58715844782483017963929582179911680 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host386 Erdos23Certificate90H8Core.tags386_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host386 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number386_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host386 = -146588908821349817053380885049036800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host386 Erdos23Certificate90H8Core.tags386_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host386 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number386_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host386 = 47929989381280736454309613967769600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host386 Erdos23Certificate90H8Core.tags386_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host386 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number386_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host386 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host386 = -1713030526714511731796590126885171200 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost386
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host386 = -262873040324521671737869142292480 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host386).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked387 : score (matrix 8 0x100e5b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host387 = matrix 8 0x100e5b3 :=
    Erdos23Certificate90H8.padded_eq 0x100e5b3 Erdos23Certificate90H8Core.padding387 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host387 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host387 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags387_2, Erdos23Certificate90H8Core.tagOK387_2, Erdos23Certificate90H8Core.tagLabel387_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host387 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags387_3, Erdos23Certificate90H8Core.tagOK387_3, Erdos23Certificate90H8Core.tagLabel387_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host387 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags387_4, Erdos23Certificate90H8Core.tagOK387_4, Erdos23Certificate90H8Core.tagLabel387_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host387 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags387_5, Erdos23Certificate90H8Core.tagOK387_5, Erdos23Certificate90H8Core.tagLabel387_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host387 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags387_6, Erdos23Certificate90H8Core.tagOK387_6, Erdos23Certificate90H8Core.tagLabel387_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host387 = -1645981248519159573288960000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host387 tags4 tags5).trans Erdos23Certificate90H8Core.number387_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host387 = 21582950814612633600000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host387 Erdos23Certificate90H8Core.tags387_5 Erdos23Certificate90H8Core.tagOK387_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host387 tags5).trans (hs.trans Erdos23Certificate90H8Core.number387_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host387 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host387 tags6).trans Erdos23Certificate90H8Core.number387_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host387 = -201945843422567354880000000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host387 tags6).trans Erdos23Certificate90H8Core.number387_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host387 = 195110770675423609036800000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host387 tags6).trans Erdos23Certificate90H8Core.number387_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host387 = 528277500339049856536519365098496000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host387 tags6).trans Erdos23Certificate90H8Core.number387_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host387 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host387 tags6).trans Erdos23Certificate90H8Core.number387_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host387 = 443165353340371569008640000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host387 tags6).trans Erdos23Certificate90H8Core.number387_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host387 = 1262584309468637675520000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host387 tags6).trans Erdos23Certificate90H8Core.number387_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host387 = 488369767918056102325570608418129920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host387 Erdos23Certificate90H8Core.tags387_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host387 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number387_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host387 = -57624421865376533861231001973555200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host387 Erdos23Certificate90H8Core.tags387_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host387 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number387_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host387 = 63340369975595256610183462246809600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host387 Erdos23Certificate90H8Core.tags387_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host387 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number387_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host387 = 510231356465410852053644280579194880 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host387 Erdos23Certificate90H8Core.tags387_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host387 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number387_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host387 = 437098162487296793053165097428316160 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host387 Erdos23Certificate90H8Core.tags387_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host387 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number387_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host387 = -62572893967119669116661396388454400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host387 Erdos23Certificate90H8Core.tags387_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host387 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number387_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host387 = 663748322847584505624334878445670400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host387 Erdos23Certificate90H8Core.tags387_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host387 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number387_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host387 = 1408481579449876496993654925102243840 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host387 Erdos23Certificate90H8Core.tags387_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host387 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number387_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host387 = -208624272502940294517791037719746560 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host387 Erdos23Certificate90H8Core.tags387_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host387 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number387_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host387 = -193809070956421068384533948472729600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host387 Erdos23Certificate90H8Core.tags387_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host387 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number387_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host387 = 22654213805577904543254211588915200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host387 Erdos23Certificate90H8Core.tags387_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host387 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number387_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host387 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host387 = -2413027870439092635881880521746444800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost387
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host387 = -262689244352912869771077393154560 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host387).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked388 : score (matrix 8 0x800e5b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host388 = matrix 8 0x800e5b3 :=
    Erdos23Certificate90H8.padded_eq 0x800e5b3 Erdos23Certificate90H8Core.padding388 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host388 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host388 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags388_2, Erdos23Certificate90H8Core.tagOK388_2, Erdos23Certificate90H8Core.tagLabel388_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host388 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags388_3, Erdos23Certificate90H8Core.tagOK388_3, Erdos23Certificate90H8Core.tagLabel388_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host388 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags388_4, Erdos23Certificate90H8Core.tagOK388_4, Erdos23Certificate90H8Core.tagLabel388_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host388 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags388_5, Erdos23Certificate90H8Core.tagOK388_5, Erdos23Certificate90H8Core.tagLabel388_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host388 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags388_6, Erdos23Certificate90H8Core.tagOK388_6, Erdos23Certificate90H8Core.tagLabel388_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host388 = -2783913735916762053986304000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host388 tags4 tags5).trans Erdos23Certificate90H8Core.number388_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host388 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host388 Erdos23Certificate90H8Core.tags388_5 Erdos23Certificate90H8Core.tagOK388_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host388 tags5).trans (hs.trans Erdos23Certificate90H8Core.number388_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host388 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host388 tags6).trans Erdos23Certificate90H8Core.number388_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host388 = 120838895067746493704246999132160000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host388 tags6).trans Erdos23Certificate90H8Core.number388_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host388 = -46262801034359745454080000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host388 tags6).trans Erdos23Certificate90H8Core.number388_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host388 = -2804315702039574775008663581005824000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host388 tags6).trans Erdos23Certificate90H8Core.number388_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host388 = 1285345855415010178806367427822592000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host388 tags6).trans Erdos23Certificate90H8Core.number388_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host388 = 3892878304513976776965120000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host388 tags6).trans Erdos23Certificate90H8Core.number388_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host388 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host388 tags6).trans Erdos23Certificate90H8Core.number388_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host388 = -943205404459375820617584486108549120 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host388 Erdos23Certificate90H8Core.tags388_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host388 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number388_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host388 = 798067859003263131392067544670515200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host388 Erdos23Certificate90H8Core.tags388_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host388 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number388_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host388 = 64014518639295664232647151724134400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host388 Erdos23Certificate90H8Core.tags388_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host388 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number388_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host388 = 960838546811533286222537694341591040 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host388 Erdos23Certificate90H8Core.tags388_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host388 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number388_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host388 = 500861229067936612248131743918940160 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host388 Erdos23Certificate90H8Core.tags388_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host388 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number388_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host388 = 29879945952039925378660583168716800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host388 Erdos23Certificate90H8Core.tags388_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host388 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number388_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host388 = 161436104979393753904354190421442560 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host388 Erdos23Certificate90H8Core.tags388_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host388 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number388_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host388 = 970413611203052582922542089507000320 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host388 Erdos23Certificate90H8Core.tags388_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host388 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number388_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host388 = 165897835979452527044197216113960960 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host388 Erdos23Certificate90H8Core.tags388_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host388 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number388_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host388 = -108280879718462980008677871196723200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host388 Erdos23Certificate90H8Core.tags388_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host388 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number388_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host388 = -176171824726611225049088628011827200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host388 Erdos23Certificate90H8Core.tags388_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host388 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number388_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host388 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host388 = -5028726704252457323602818373599820800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost388
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host388 = -2940404345514902990906344299101690880 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host388).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked389 : score (matrix 8 0x840e5b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host389 = matrix 8 0x840e5b3 :=
    Erdos23Certificate90H8.padded_eq 0x840e5b3 Erdos23Certificate90H8Core.padding389 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host389 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host389 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags389_2, Erdos23Certificate90H8Core.tagOK389_2, Erdos23Certificate90H8Core.tagLabel389_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host389 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags389_3, Erdos23Certificate90H8Core.tagOK389_3, Erdos23Certificate90H8Core.tagLabel389_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host389 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags389_4, Erdos23Certificate90H8Core.tagOK389_4, Erdos23Certificate90H8Core.tagLabel389_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host389 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags389_5, Erdos23Certificate90H8Core.tagOK389_5, Erdos23Certificate90H8Core.tagLabel389_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host389 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags389_6, Erdos23Certificate90H8Core.tagOK389_6, Erdos23Certificate90H8Core.tagLabel389_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host389 = -3733058482626802996187136000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host389 tags4 tags5).trans Erdos23Certificate90H8Core.number389_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host389 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host389 Erdos23Certificate90H8Core.tags389_5 Erdos23Certificate90H8Core.tagOK389_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host389 tags5).trans (hs.trans Erdos23Certificate90H8Core.number389_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host389 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host389 tags6).trans Erdos23Certificate90H8Core.number389_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host389 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host389 tags6).trans Erdos23Certificate90H8Core.number389_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host389 = 0 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host389 tags6).trans Erdos23Certificate90H8Core.number389_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host389 = -1149003148074232584538788726841344000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host389 tags6).trans Erdos23Certificate90H8Core.number389_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host389 = 1143140062527811101412308914288640000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host389 tags6).trans Erdos23Certificate90H8Core.number389_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host389 = 5713472629716187260277802061398016000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host389 tags6).trans Erdos23Certificate90H8Core.number389_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host389 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host389 tags6).trans Erdos23Certificate90H8Core.number389_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host389 = 298712038077279892791214486572072960 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host389 Erdos23Certificate90H8Core.tags389_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host389 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number389_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host389 = 839931089548401616396128207316992000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host389 Erdos23Certificate90H8Core.tags389_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host389 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number389_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host389 = -38396108470822581076548175901491200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host389 Erdos23Certificate90H8Core.tags389_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host389 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number389_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host389 = -343074648780535603289578436205158400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host389 Erdos23Certificate90H8Core.tags389_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host389 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number389_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host389 = -600253077985741493796210821275607040 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host389 Erdos23Certificate90H8Core.tags389_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host389 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number389_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host389 = 19480925536353306055289094196838400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host389 Erdos23Certificate90H8Core.tags389_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host389 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number389_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host389 = 328764805645612085971036804251648000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host389 Erdos23Certificate90H8Core.tags389_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host389 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number389_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host389 = 1463041059388695018070843153007738880 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host389 Erdos23Certificate90H8Core.tags389_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host389 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number389_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host389 = 2346647279359715092311101389977600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host389 Erdos23Certificate90H8Core.tags389_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host389 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number389_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host389 = 212179656402173340559732526374809600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host389 Erdos23Certificate90H8Core.tags389_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host389 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number389_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host389 = 123293275436898434417688951953817600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host389 Erdos23Certificate90H8Core.tags389_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host389 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number389_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host389 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host389 = -4280838845055302534052006792914572800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost389
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host389 = -262121434666021895913652387622400 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host389).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
