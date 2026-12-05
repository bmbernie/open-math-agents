import Erdos23Certificate90H8BlockAssembly
import Erdos23Certificate90H8HostPadding
import Erdos23Certificate90H8CoreHost370Pairs
import Erdos23Certificate90H8CoreHost370Grams
import Erdos23Certificate90H8WideWindow360
import Erdos23Certificate90H8CoreHost371Pairs
import Erdos23Certificate90H8CoreHost371Grams
import Erdos23Certificate90H8CoreHost372Pairs
import Erdos23Certificate90H8CoreHost372Grams
import Erdos23Certificate90H8CoreHost373Pairs
import Erdos23Certificate90H8CoreHost373Grams
import Erdos23Certificate90H8CoreHost374Pairs
import Erdos23Certificate90H8CoreHost374Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked370 : score (matrix 8 0x308a5b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host370 = matrix 8 0x308a5b3 :=
    Erdos23Certificate90H8.padded_eq 0x308a5b3 Erdos23Certificate90H8Core.padding370 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host370 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host370 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags370_2, Erdos23Certificate90H8Core.tagOK370_2, Erdos23Certificate90H8Core.tagLabel370_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host370 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags370_3, Erdos23Certificate90H8Core.tagOK370_3, Erdos23Certificate90H8Core.tagLabel370_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host370 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags370_4, Erdos23Certificate90H8Core.tagOK370_4, Erdos23Certificate90H8Core.tagLabel370_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host370 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags370_5, Erdos23Certificate90H8Core.tagOK370_5, Erdos23Certificate90H8Core.tagLabel370_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host370 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags370_6, Erdos23Certificate90H8Core.tagOK370_6, Erdos23Certificate90H8Core.tagLabel370_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host370 = -3219513580897367349657600000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host370 tags4 tags5).trans Erdos23Certificate90H8Core.number370_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host370 = 12949770488767580160000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host370 Erdos23Certificate90H8Core.tags370_5 Erdos23Certificate90H8Core.tagOK370_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host370 tags5).trans (hs.trans Erdos23Certificate90H8Core.number370_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host370 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host370 tags6).trans Erdos23Certificate90H8Core.number370_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host370 = -173507344466454149437440000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host370 tags6).trans Erdos23Certificate90H8Core.number370_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host370 = 0 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host370 tags6).trans Erdos23Certificate90H8Core.number370_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host370 = 4077254720801177630668800000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host370 tags6).trans Erdos23Certificate90H8Core.number370_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host370 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host370 tags6).trans Erdos23Certificate90H8Core.number370_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host370 = -1404855305446713858561783069057024000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host370 tags6).trans Erdos23Certificate90H8Core.number370_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host370 = -61656600518401641984000000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host370 tags6).trans Erdos23Certificate90H8Core.number370_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host370 = 488988745811240991221871512643317760 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host370 Erdos23Certificate90H8Core.tags370_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host370 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number370_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host370 = -244172205973431323761753614009507840 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host370 Erdos23Certificate90H8Core.tags370_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host370 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number370_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host370 = 11408348292723592888807451905228800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host370 Erdos23Certificate90H8Core.tags370_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host370 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number370_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host370 = -87419685461969821721364834858270720 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host370 Erdos23Certificate90H8Core.tags370_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host370 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number370_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host370 = 2918560892648243183251621450629120 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host370 Erdos23Certificate90H8Core.tags370_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host370 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number370_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host370 = -693520003135200613420729116463104000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host370 Erdos23Certificate90H8Core.tags370_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host370 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number370_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host370 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host370 Erdos23Certificate90H8Core.tags370_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host370 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number370_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host370 = 1736264221782383590197505529550151680 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host370 Erdos23Certificate90H8Core.tags370_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host370 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number370_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host370 = -83042534694119107050631195483852800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host370 Erdos23Certificate90H8Core.tags370_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host370 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number370_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host370 = 34287201146768902294712599000166400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host370 Erdos23Certificate90H8Core.tags370_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host370 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number370_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host370 = -216888739342155449811632086902374400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host370 Erdos23Certificate90H8Core.tags370_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host370 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number370_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host370 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host370 = -179757857320497288490175156074867200 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost370
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host370 = -262288040600073282160358299507200 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host370).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked371 : score (matrix 8 0x408a5b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host371 = matrix 8 0x408a5b3 :=
    Erdos23Certificate90H8.padded_eq 0x408a5b3 Erdos23Certificate90H8Core.padding371 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host371 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host371 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags371_2, Erdos23Certificate90H8Core.tagOK371_2, Erdos23Certificate90H8Core.tagLabel371_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host371 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags371_3, Erdos23Certificate90H8Core.tagOK371_3, Erdos23Certificate90H8Core.tagLabel371_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host371 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags371_4, Erdos23Certificate90H8Core.tagOK371_4, Erdos23Certificate90H8Core.tagLabel371_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host371 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags371_5, Erdos23Certificate90H8Core.tagOK371_5, Erdos23Certificate90H8Core.tagLabel371_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host371 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags371_6, Erdos23Certificate90H8Core.tagOK371_6, Erdos23Certificate90H8Core.tagLabel371_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host371 = -1404837681005383547231232000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host371 tags4 tags5).trans Erdos23Certificate90H8Core.number371_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host371 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host371 Erdos23Certificate90H8Core.tags371_5 Erdos23Certificate90H8Core.tagOK371_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host371 tags5).trans (hs.trans Erdos23Certificate90H8Core.number371_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host371 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host371 tags6).trans Erdos23Certificate90H8Core.number371_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host371 = 132761289015305626774932831900672000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host371 tags6).trans Erdos23Certificate90H8Core.number371_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host371 = -102722364423760655185920000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host371 tags6).trans Erdos23Certificate90H8Core.number371_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host371 = -506040940290438270005869305736704000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host371 tags6).trans Erdos23Certificate90H8Core.number371_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host371 = 3461137557254322095969280000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host371 tags6).trans Erdos23Certificate90H8Core.number371_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host371 = 1461012531555919448670170088480768000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host371 tags6).trans Erdos23Certificate90H8Core.number371_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host371 = 4159812541082016107520000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host371 tags6).trans Erdos23Certificate90H8Core.number371_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host371 = -286358493486592477125116671666083840 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host371 Erdos23Certificate90H8Core.tags371_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host371 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number371_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host371 = 681479085482794132859350468063272960 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host371 Erdos23Certificate90H8Core.tags371_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host371 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number371_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host371 = 78668547866698837472209203329433600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host371 Erdos23Certificate90H8Core.tags371_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host371 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number371_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host371 = -23877571577590574885794877993594880 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host371 Erdos23Certificate90H8Core.tags371_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host371 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number371_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host371 = 338112167229752326021329677598689280 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host371 Erdos23Certificate90H8Core.tags371_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host371 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number371_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host371 = 173249465189567626259951315927500800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host371 Erdos23Certificate90H8Core.tags371_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host371 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number371_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host371 = -509821850230496128709498787741573120 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host371 Erdos23Certificate90H8Core.tags371_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host371 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number371_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host371 = -124957117521702444218884692157992960 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host371 Erdos23Certificate90H8Core.tags371_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host371 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number371_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host371 = 26086491166529884166521447190200320 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host371 Erdos23Certificate90H8Core.tags371_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host371 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number371_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host371 = -142448237207338969460986461256550400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host371 Erdos23Certificate90H8Core.tags371_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host371 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number371_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host371 = -289475006612093853696968413976985600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host371 Erdos23Certificate90H8Core.tags371_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host371 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number371_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host371 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host371 = -2966390343517206873238049031502348800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost371
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host371 = -262658570631799457055209541296640 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host371).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked372 : score (matrix 8 0x448a5b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host372 = matrix 8 0x448a5b3 :=
    Erdos23Certificate90H8.padded_eq 0x448a5b3 Erdos23Certificate90H8Core.padding372 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host372 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host372 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags372_2, Erdos23Certificate90H8Core.tagOK372_2, Erdos23Certificate90H8Core.tagLabel372_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host372 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags372_3, Erdos23Certificate90H8Core.tagOK372_3, Erdos23Certificate90H8Core.tagLabel372_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host372 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags372_4, Erdos23Certificate90H8Core.tagOK372_4, Erdos23Certificate90H8Core.tagLabel372_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host372 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags372_5, Erdos23Certificate90H8Core.tagOK372_5, Erdos23Certificate90H8Core.tagLabel372_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host372 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags372_6, Erdos23Certificate90H8Core.tagOK372_6, Erdos23Certificate90H8Core.tagLabel372_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host372 = -2606815695730703429339136000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host372 tags4 tags5).trans Erdos23Certificate90H8Core.number372_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host372 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host372 Erdos23Certificate90H8Core.tags372_5 Erdos23Certificate90H8Core.tagOK372_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host372 tags5).trans (hs.trans Erdos23Certificate90H8Core.number372_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host372 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host372 tags6).trans Erdos23Certificate90H8Core.number372_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host372 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host372 tags6).trans Erdos23Certificate90H8Core.number372_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host372 = -4039073704456251310080000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host372 tags6).trans Erdos23Certificate90H8Core.number372_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host372 = -931285896446022674135040000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host372 tags6).trans Erdos23Certificate90H8Core.number372_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host372 = 2531869452273011891927040000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host372 tags6).trans Erdos23Certificate90H8Core.number372_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host372 = 3611913450693168727970889098895360000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host372 tags6).trans Erdos23Certificate90H8Core.number372_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host372 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host372 tags6).trans Erdos23Certificate90H8Core.number372_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host372 = -491557245272004078121341920973834240 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host372 Erdos23Certificate90H8Core.tags372_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host372 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number372_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host372 = -586693549296086846704678649372129280 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host372 Erdos23Certificate90H8Core.tags372_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host372 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number372_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host372 = -29551532514875427528520166729318400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host372 Erdos23Certificate90H8Core.tags372_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host372 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number372_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host372 = 97580313356202350706210997241364480 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host372 Erdos23Certificate90H8Core.tags372_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host372 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number372_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host372 = -493124289224794084824088150225612800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host372 Erdos23Certificate90H8Core.tags372_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host372 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number372_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host372 = 45442836454183100733943321901568000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host372 Erdos23Certificate90H8Core.tags372_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host372 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number372_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host372 = 31359751677755803692363332975616000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host372 Erdos23Certificate90H8Core.tags372_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host372 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number372_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host372 = 980585815553455531698056492890767360 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host372 Erdos23Certificate90H8Core.tags372_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host372 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number372_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host372 = -14164238459406689855598028050693120 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host372 Erdos23Certificate90H8Core.tags372_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host372 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number372_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host372 = 154927843830058859524629607786905600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host372 Erdos23Certificate90H8Core.tags372_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host372 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number372_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host372 = -218515291988048859045763399856947200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host372 Erdos23Certificate90H8Core.tags372_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host372 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number372_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host372 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host372 = -2078195482277265902374126336993344000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost372
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host372 = -262831075827976985239800510297600 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host372).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked373 : score (matrix 8 0x608a5b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host373 = matrix 8 0x608a5b3 :=
    Erdos23Certificate90H8.padded_eq 0x608a5b3 Erdos23Certificate90H8Core.padding373 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host373 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host373 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags373_2, Erdos23Certificate90H8Core.tagOK373_2, Erdos23Certificate90H8Core.tagLabel373_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host373 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags373_3, Erdos23Certificate90H8Core.tagOK373_3, Erdos23Certificate90H8Core.tagLabel373_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host373 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags373_4, Erdos23Certificate90H8Core.tagOK373_4, Erdos23Certificate90H8Core.tagLabel373_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host373 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags373_5, Erdos23Certificate90H8Core.tagOK373_5, Erdos23Certificate90H8Core.tagLabel373_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host373 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags373_6, Erdos23Certificate90H8Core.tagOK373_6, Erdos23Certificate90H8Core.tagLabel373_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host373 = -1538256013665716024773632000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host373 tags4 tags5).trans Erdos23Certificate90H8Core.number373_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host373 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host373 Erdos23Certificate90H8Core.tags373_5 Erdos23Certificate90H8Core.tagOK373_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host373 tags5).trans (hs.trans Erdos23Certificate90H8Core.number373_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host373 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host373 tags6).trans Erdos23Certificate90H8Core.number373_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host373 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host373 tags6).trans Erdos23Certificate90H8Core.number373_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host373 = -80625333046158712627200000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host373 tags6).trans Erdos23Certificate90H8Core.number373_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host373 = 1209625106889602125578240000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host373 tags6).trans Erdos23Certificate90H8Core.number373_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host373 = 1057424554929009457935360000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host373 tags6).trans Erdos23Certificate90H8Core.number373_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host373 = -2242007983850783385055053312000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host373 tags6).trans Erdos23Certificate90H8Core.number373_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host373 = 4159812541082016107520000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host373 tags6).trans Erdos23Certificate90H8Core.number373_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host373 = 429617603242503139209729238226442240 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host373 Erdos23Certificate90H8Core.tags373_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host373 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number373_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host373 = -72979008911091501237866296741294080 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host373 Erdos23Certificate90H8Core.tags373_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host373 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number373_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host373 = 35384902754260472112799479840768000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host373 Erdos23Certificate90H8Core.tags373_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host373 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number373_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host373 = -14955038207709915968206445616721920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host373 Erdos23Certificate90H8Core.tags373_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host373 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number373_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host373 = 66555369009398123175102880613222400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host373 Erdos23Certificate90H8Core.tags373_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host373 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number373_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host373 = -57396871568672248994523253378713600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host373 Erdos23Certificate90H8Core.tags373_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host373 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number373_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host373 = 209242273559264934134349516126105600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host373 Erdos23Certificate90H8Core.tags373_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host373 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number373_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host373 = 1093292407835370281216484493157560320 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host373 Erdos23Certificate90H8Core.tags373_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host373 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number373_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host373 = 30749567219693593263224494386432000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host373 Erdos23Certificate90H8Core.tags373_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host373 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number373_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host373 = -36730332342060574434086200117248000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host373 Erdos23Certificate90H8Core.tags373_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host373 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number373_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host373 = -10619589943322291375787747601612800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host373 Erdos23Certificate90H8Core.tags373_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host373 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number373_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host373 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host373 = -82743942651353321966175878504697600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost373
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host373 = -262516206683833699721031609757440 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host373).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked374 : score (matrix 8 0xc08a5b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host374 = matrix 8 0xc08a5b3 :=
    Erdos23Certificate90H8.padded_eq 0xc08a5b3 Erdos23Certificate90H8Core.padding374 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host374 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host374 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags374_2, Erdos23Certificate90H8Core.tagOK374_2, Erdos23Certificate90H8Core.tagLabel374_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host374 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags374_3, Erdos23Certificate90H8Core.tagOK374_3, Erdos23Certificate90H8Core.tagLabel374_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host374 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags374_4, Erdos23Certificate90H8Core.tagOK374_4, Erdos23Certificate90H8Core.tagLabel374_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host374 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags374_5, Erdos23Certificate90H8Core.tagOK374_5, Erdos23Certificate90H8Core.tagLabel374_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host374 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags374_6, Erdos23Certificate90H8Core.tagOK374_6, Erdos23Certificate90H8Core.tagLabel374_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host374 = -4045300340092867622688768000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host374 tags4 tags5).trans Erdos23Certificate90H8Core.number374_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host374 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host374 Erdos23Certificate90H8Core.tags374_5 Erdos23Certificate90H8Core.tagOK374_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host374 tags5).trans (hs.trans Erdos23Certificate90H8Core.number374_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host374 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host374 tags6).trans Erdos23Certificate90H8Core.number374_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host374 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host374 tags6).trans Erdos23Certificate90H8Core.number374_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host374 = 0 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host374 tags6).trans Erdos23Certificate90H8Core.number374_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host374 = -261579361632213122527700401403904000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host374 tags6).trans Erdos23Certificate90H8Core.number374_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host374 = 44286472031913853378560000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host374 tags6).trans Erdos23Certificate90H8Core.number374_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host374 = 9616386595060644785795726735007744000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host374 tags6).trans Erdos23Certificate90H8Core.number374_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host374 = 1204358930126112073420800000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host374 tags6).trans Erdos23Certificate90H8Core.number374_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host374 = -819507898550474544797044494232320000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host374 Erdos23Certificate90H8Core.tags374_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host374 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number374_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host374 = -126291543694464608997473235217121280 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host374 Erdos23Certificate90H8Core.tags374_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host374 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number374_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host374 = 58891604675244928186437318220185600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host374 Erdos23Certificate90H8Core.tags374_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host374 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number374_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host374 = -179325274558336639346228588687831040 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host374 Erdos23Certificate90H8Core.tags374_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host374 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number374_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host374 = 340790889286345632634912054841425920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host374 Erdos23Certificate90H8Core.tags374_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host374 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number374_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host374 = 199326953344816549299861933338419200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host374 Erdos23Certificate90H8Core.tags374_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host374 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number374_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host374 = 262583550947645763178974400504627200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host374 Erdos23Certificate90H8Core.tags374_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host374 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number374_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host374 = -3501533258804178855376296788036321280 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host374 Erdos23Certificate90H8Core.tags374_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host374 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number374_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host374 = 7161398623610877291854579039370240 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host374 Erdos23Certificate90H8Core.tags374_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host374 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number374_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host374 = 7550145144723281005268701022361600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host374 Erdos23Certificate90H8Core.tags374_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host374 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number374_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host374 = 53853420501396161103711069831168000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host374 Erdos23Certificate90H8Core.tags374_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host374 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number374_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host374 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host374 = -2861914416687767410179019273613318400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost374
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host374 = -262134277848898616423989385514240 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host374).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
