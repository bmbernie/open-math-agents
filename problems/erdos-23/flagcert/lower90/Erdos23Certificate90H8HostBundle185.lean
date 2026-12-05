import Erdos23Certificate90H8BlockAssembly
import Erdos23Certificate90H8HostPadding
import Erdos23Certificate90H8CoreHost185Pairs
import Erdos23Certificate90H8CoreHost185Grams
import Erdos23Certificate90H8WideWindow180
import Erdos23Certificate90H8CoreHost186Pairs
import Erdos23Certificate90H8CoreHost186Grams
import Erdos23Certificate90H8CoreHost187Pairs
import Erdos23Certificate90H8CoreHost187Grams
import Erdos23Certificate90H8CoreHost188Pairs
import Erdos23Certificate90H8CoreHost188Grams
import Erdos23Certificate90H8CoreHost189Pairs
import Erdos23Certificate90H8CoreHost189Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked185 : score (matrix 8 0x61b13) < 0 := by
  have padded : Erdos23Certificate90H8Core.host185 = matrix 8 0x61b13 :=
    Erdos23Certificate90H8.padded_eq 0x61b13 Erdos23Certificate90H8Core.padding185 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host185 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host185 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags185_2, Erdos23Certificate90H8Core.tagOK185_2, Erdos23Certificate90H8Core.tagLabel185_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host185 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags185_3, Erdos23Certificate90H8Core.tagOK185_3, Erdos23Certificate90H8Core.tagLabel185_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host185 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags185_4, Erdos23Certificate90H8Core.tagOK185_4, Erdos23Certificate90H8Core.tagLabel185_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host185 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags185_5, Erdos23Certificate90H8Core.tagOK185_5, Erdos23Certificate90H8Core.tagLabel185_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host185 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags185_6, Erdos23Certificate90H8Core.tagOK185_6, Erdos23Certificate90H8Core.tagLabel185_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host185 = -103728342552509090820096000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host185 tags4 tags5).trans Erdos23Certificate90H8Core.number185_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host185 = -34532721303380213760000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host185 Erdos23Certificate90H8Core.tags185_5 Erdos23Certificate90H8Core.tagOK185_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host185 tags5).trans (hs.trans Erdos23Certificate90H8Core.number185_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host185 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host185 tags6).trans Erdos23Certificate90H8Core.number185_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host185 = 1004098321819970032803840000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host185 tags6).trans Erdos23Certificate90H8Core.number185_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host185 = 1148550773656904804229120000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host185 tags6).trans Erdos23Certificate90H8Core.number185_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host185 = -685884489693284198338560000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host185 tags6).trans Erdos23Certificate90H8Core.number185_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host185 = -64902506650031840993280000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host185 tags6).trans Erdos23Certificate90H8Core.number185_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host185 = -154788354024183081861120000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host185 tags6).trans Erdos23Certificate90H8Core.number185_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host185 = -835414849035135274752000000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host185 tags6).trans Erdos23Certificate90H8Core.number185_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host185 = -514489495020539944946269220503142400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host185 Erdos23Certificate90H8Core.tags185_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host185 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number185_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host185 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host185 Erdos23Certificate90H8Core.tags185_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host185 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number185_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host185 = -12071855198278816179585284181196800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host185 Erdos23Certificate90H8Core.tags185_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host185 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number185_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host185 = -708496229134963719679922379262033920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host185 Erdos23Certificate90H8Core.tags185_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host185 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number185_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host185 = 404309955660975030283298739987578880 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host185 Erdos23Certificate90H8Core.tags185_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host185 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number185_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host185 = -7166118101458657177069619574988800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host185 Erdos23Certificate90H8Core.tags185_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host185 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number185_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host185 = -122826501567536751555200355580968960 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host185 Erdos23Certificate90H8Core.tags185_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host185 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number185_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host185 = -665368652756225568611292456513208320 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host185 Erdos23Certificate90H8Core.tags185_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host185 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number185_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host185 = 10253151983015847262602626945034240 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host185 Erdos23Certificate90H8Core.tags185_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host185 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number185_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host185 = 20489507819309453665413866586624000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host185 Erdos23Certificate90H8Core.tags185_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host185 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number185_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host185 = 289384640383582504659512330551296000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host185 Erdos23Certificate90H8Core.tags185_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host185 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number185_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host185 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host185 = 1032320460902398369098146858962022400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost185
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host185 = -263302811371116672460892582983680 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host185).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked186 : score (matrix 8 0x261b13) < 0 := by
  have padded : Erdos23Certificate90H8Core.host186 = matrix 8 0x261b13 :=
    Erdos23Certificate90H8.padded_eq 0x261b13 Erdos23Certificate90H8Core.padding186 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host186 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host186 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags186_2, Erdos23Certificate90H8Core.tagOK186_2, Erdos23Certificate90H8Core.tagLabel186_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host186 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags186_3, Erdos23Certificate90H8Core.tagOK186_3, Erdos23Certificate90H8Core.tagLabel186_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host186 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags186_4, Erdos23Certificate90H8Core.tagOK186_4, Erdos23Certificate90H8Core.tagLabel186_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host186 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags186_5, Erdos23Certificate90H8Core.tagOK186_5, Erdos23Certificate90H8Core.tagLabel186_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host186 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags186_6, Erdos23Certificate90H8Core.tagOK186_6, Erdos23Certificate90H8Core.tagLabel186_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host186 = -568682373754297570876416000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host186 tags4 tags5).trans Erdos23Certificate90H8Core.number186_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host186 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host186 Erdos23Certificate90H8Core.tags186_5 Erdos23Certificate90H8Core.tagOK186_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host186 tags5).trans (hs.trans Erdos23Certificate90H8Core.number186_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host186 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host186 tags6).trans Erdos23Certificate90H8Core.number186_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host186 = -171847193797697449489920000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host186 tags6).trans Erdos23Certificate90H8Core.number186_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host186 = 506976213308782932126720000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host186 tags6).trans Erdos23Certificate90H8Core.number186_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host186 = -686709761220659041367040000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host186 tags6).trans Erdos23Certificate90H8Core.number186_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host186 = 160191006442595375385600000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host186 tags6).trans Erdos23Certificate90H8Core.number186_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host186 = 162643451051282545935360000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host186 tags6).trans Erdos23Certificate90H8Core.number186_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host186 = -53364262553246557946880000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host186 tags6).trans Erdos23Certificate90H8Core.number186_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host186 = -83287190417289372648283751596431360 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host186 Erdos23Certificate90H8Core.tags186_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host186 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number186_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host186 = 200969984908043982750416524602439680 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host186 Erdos23Certificate90H8Core.tags186_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host186 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number186_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host186 = 36421308891608506649166981788467200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host186 Erdos23Certificate90H8Core.tags186_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host186 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number186_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host186 = 121901866752813025060960155863654400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host186 Erdos23Certificate90H8Core.tags186_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host186 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number186_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host186 = -238559047241227543029963120455239680 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host186 Erdos23Certificate90H8Core.tags186_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host186 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number186_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host186 = 22739160442600027582495379489433600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host186 Erdos23Certificate90H8Core.tags186_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host186 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number186_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host186 = 27953839762381059002777522521681920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host186 Erdos23Certificate90H8Core.tags186_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host186 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number186_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host186 = -418771862256602042164074870006681600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host186 Erdos23Certificate90H8Core.tags186_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host186 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number186_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host186 = -1966442576427071895486234057400320 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host186 Erdos23Certificate90H8Core.tags186_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host186 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number186_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host186 = 145508402400752527798143364175462400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host186 Erdos23Certificate90H8Core.tags186_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host186 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number186_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host186 = 52367883782649490084988050735104000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host186 Erdos23Certificate90H8Core.tags186_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host186 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number186_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host186 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host186 = 785252229884152260952411123400736000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost186
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host186 = -262786189784916089024873538773760 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host186).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked187 : score (matrix 8 0x461b13) < 0 := by
  have padded : Erdos23Certificate90H8Core.host187 = matrix 8 0x461b13 :=
    Erdos23Certificate90H8.padded_eq 0x461b13 Erdos23Certificate90H8Core.padding187 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host187 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host187 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags187_2, Erdos23Certificate90H8Core.tagOK187_2, Erdos23Certificate90H8Core.tagLabel187_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host187 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags187_3, Erdos23Certificate90H8Core.tagOK187_3, Erdos23Certificate90H8Core.tagLabel187_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host187 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags187_4, Erdos23Certificate90H8Core.tagOK187_4, Erdos23Certificate90H8Core.tagLabel187_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host187 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags187_5, Erdos23Certificate90H8Core.tagOK187_5, Erdos23Certificate90H8Core.tagLabel187_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host187 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags187_6, Erdos23Certificate90H8Core.tagOK187_6, Erdos23Certificate90H8Core.tagLabel187_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host187 = -240930567940728370940928000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host187 tags4 tags5).trans Erdos23Certificate90H8Core.number187_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host187 = -43165901629225267200000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host187 Erdos23Certificate90H8Core.tags187_5 Erdos23Certificate90H8Core.tagOK187_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host187 tags5).trans (hs.trans Erdos23Certificate90H8Core.number187_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host187 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host187 tags6).trans Erdos23Certificate90H8Core.number187_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host187 = 367391298363335943459840000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host187 tags6).trans Erdos23Certificate90H8Core.number187_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host187 = 1060183219019858841600000000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host187 tags6).trans Erdos23Certificate90H8Core.number187_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host187 = 1935568352187990037647360000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host187 tags6).trans Erdos23Certificate90H8Core.number187_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host187 = -791878924626499192412160000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host187 tags6).trans Erdos23Certificate90H8Core.number187_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host187 = -192367565261572583393280000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host187 tags6).trans Erdos23Certificate90H8Core.number187_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host187 = -346289847857799632962560000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host187 tags6).trans Erdos23Certificate90H8Core.number187_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host187 = -565529488939519313820261548857344000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host187 Erdos23Certificate90H8Core.tags187_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host187 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number187_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host187 = -823165571939732641556161901169500160 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host187 Erdos23Certificate90H8Core.tags187_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host187 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number187_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host187 = -6000606559892618006948940319948800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host187 Erdos23Certificate90H8Core.tags187_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host187 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number187_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host187 = -55608686512001933889319890695884800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host187 Erdos23Certificate90H8Core.tags187_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host187 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number187_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host187 = 360891235513037282126466931526123520 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host187 Erdos23Certificate90H8Core.tags187_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host187 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number187_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host187 = -116322609239384781992951366715340800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host187 Erdos23Certificate90H8Core.tags187_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host187 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number187_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host187 = -931647232025099348894418371250032640 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host187 Erdos23Certificate90H8Core.tags187_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host187 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number187_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host187 = 804826627132932330300141843206799360 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host187 Erdos23Certificate90H8Core.tags187_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host187 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number187_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host187 = -119597946209230717086540062710855680 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host187 Erdos23Certificate90H8Core.tags187_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host187 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number187_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host187 = 188104798739335420259749364663808000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host187 Erdos23Certificate90H8Core.tags187_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host187 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number187_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host187 = -384190394403182866644175169539276800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host187 Erdos23Certificate90H8Core.tags187_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host187 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number187_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host187 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host187 = -100533113483196262078838299533523200 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost187
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host187 = -262925670575675484985411394976000 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host187).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked188 : score (matrix 8 0x861b13) < 0 := by
  have padded : Erdos23Certificate90H8Core.host188 = matrix 8 0x861b13 :=
    Erdos23Certificate90H8.padded_eq 0x861b13 Erdos23Certificate90H8Core.padding188 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host188 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host188 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags188_2, Erdos23Certificate90H8Core.tagOK188_2, Erdos23Certificate90H8Core.tagLabel188_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host188 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags188_3, Erdos23Certificate90H8Core.tagOK188_3, Erdos23Certificate90H8Core.tagLabel188_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host188 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags188_4, Erdos23Certificate90H8Core.tagOK188_4, Erdos23Certificate90H8Core.tagLabel188_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host188 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags188_5, Erdos23Certificate90H8Core.tagOK188_5, Erdos23Certificate90H8Core.tagLabel188_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host188 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags188_6, Erdos23Certificate90H8Core.tagOK188_6, Erdos23Certificate90H8Core.tagLabel188_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host188 = 778939940009616986861568000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host188 tags4 tags5).trans Erdos23Certificate90H8Core.number188_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host188 = -43165901629225267200000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host188 Erdos23Certificate90H8Core.tags188_5 Erdos23Certificate90H8Core.tagOK188_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host188 tags5).trans (hs.trans Erdos23Certificate90H8Core.number188_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host188 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host188 tags6).trans Erdos23Certificate90H8Core.number188_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host188 = -497795931866951955578880000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host188 tags6).trans Erdos23Certificate90H8Core.number188_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host188 = -247836434112641493504000000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host188 tags6).trans Erdos23Certificate90H8Core.number188_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host188 = 2223652686127649725132800000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host188 tags6).trans Erdos23Certificate90H8Core.number188_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host188 = -539633923390637923921920000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host188 tags6).trans Erdos23Certificate90H8Core.number188_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host188 = -313478780337280938885120000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host188 tags6).trans Erdos23Certificate90H8Core.number188_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host188 = -646202456989373664737280000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host188 tags6).trans Erdos23Certificate90H8Core.number188_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host188 = -646021245641272501160984603397488640 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host188 Erdos23Certificate90H8Core.tags188_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host188 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number188_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host188 = 1030202061319484247306472295507066880 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host188 Erdos23Certificate90H8Core.tags188_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host188 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number188_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host188 = -35779491591048791477062371783475200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host188 Erdos23Certificate90H8Core.tags188_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host188 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number188_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host188 = -2265001950678900021739221474601820160 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host188 Erdos23Certificate90H8Core.tags188_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host188 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number188_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host188 = 460063001163468207847855344650649600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host188 Erdos23Certificate90H8Core.tags188_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host188 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number188_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host188 = -37777785545170422042078767874048000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host188 Erdos23Certificate90H8Core.tags188_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host188 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number188_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host188 = 2963641575864168561561848851605258240 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host188 Erdos23Certificate90H8Core.tags188_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host188 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number188_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host188 = -2676549082502006388224028341721907200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host188 Erdos23Certificate90H8Core.tags188_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host188 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number188_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host188 = 86259838272639434883584762823137280 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host188 Erdos23Certificate90H8Core.tags188_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host188 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number188_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host188 = 239087949930237094669208527670476800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host188 Erdos23Certificate90H8Core.tags188_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host188 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number188_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host188 = 128292853421878592239408561776230400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host188 Erdos23Certificate90H8Core.tags188_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host188 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number188_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host188 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host188 = 38840383923855519508102953185817600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost188
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host188 = -262694251510998459726262160102400 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host188).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked189 : score (matrix 8 0x4261b13) < 0 := by
  have padded : Erdos23Certificate90H8Core.host189 = matrix 8 0x4261b13 :=
    Erdos23Certificate90H8.padded_eq 0x4261b13 Erdos23Certificate90H8Core.padding189 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host189 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host189 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags189_2, Erdos23Certificate90H8Core.tagOK189_2, Erdos23Certificate90H8Core.tagLabel189_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host189 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags189_3, Erdos23Certificate90H8Core.tagOK189_3, Erdos23Certificate90H8Core.tagLabel189_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host189 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags189_4, Erdos23Certificate90H8Core.tagOK189_4, Erdos23Certificate90H8Core.tagLabel189_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host189 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags189_5, Erdos23Certificate90H8Core.tagOK189_5, Erdos23Certificate90H8Core.tagLabel189_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host189 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags189_6, Erdos23Certificate90H8Core.tagOK189_6, Erdos23Certificate90H8Core.tagLabel189_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host189 = -2323237730719956479041536000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host189 tags4 tags5).trans Erdos23Certificate90H8Core.number189_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host189 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host189 Erdos23Certificate90H8Core.tags189_5 Erdos23Certificate90H8Core.tagOK189_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host189 tags5).trans (hs.trans Erdos23Certificate90H8Core.number189_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host189 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host189 tags6).trans Erdos23Certificate90H8Core.number189_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host189 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host189 tags6).trans Erdos23Certificate90H8Core.number189_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host189 = -128046601254854882014323607480320000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host189 tags6).trans Erdos23Certificate90H8Core.number189_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host189 = -268403010919224926976000000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host189 tags6).trans Erdos23Certificate90H8Core.number189_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host189 = -2557048135528221627156480000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host189 tags6).trans Erdos23Certificate90H8Core.number189_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host189 = -3026078082652029580707840000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host189 tags6).trans Erdos23Certificate90H8Core.number189_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host189 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host189 tags6).trans Erdos23Certificate90H8Core.number189_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host189 = 435491528606811272183912728574607360 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host189 Erdos23Certificate90H8Core.tags189_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host189 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number189_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host189 = 1583227092497897755200879183052431360 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host189 Erdos23Certificate90H8Core.tags189_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host189 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number189_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host189 = 19887766507841577114970878006067200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host189 Erdos23Certificate90H8Core.tags189_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host189 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number189_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host189 = 669555258372093594055075164547706880 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host189 Erdos23Certificate90H8Core.tags189_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host189 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number189_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host189 = -173848086934077391378633366443847680 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host189 Erdos23Certificate90H8Core.tags189_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host189 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number189_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host189 = 65128680886840047739677486642278400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host189 Erdos23Certificate90H8Core.tags189_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host189 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number189_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host189 = 836562102050989313790785209044910080 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host189 Erdos23Certificate90H8Core.tags189_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host189 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number189_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host189 = 341233149212522792266124324237230080 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host189 Erdos23Certificate90H8Core.tags189_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host189 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number189_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host189 = 8318593374169500396644630414361600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host189 Erdos23Certificate90H8Core.tags189_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host189 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number189_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host189 = 73508194186469629090919745484492800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host189 Erdos23Certificate90H8Core.tags189_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host189 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number189_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host189 = 366295698458928946311382802438553600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host189 Erdos23Certificate90H8Core.tags189_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host189 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number189_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host189 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host189 = 4077190558569423285705582398215238400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost189
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host189 = -263025284377173418858423266289920 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host189).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
