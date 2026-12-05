import Erdos23Certificate90H8BlockAssembly
import Erdos23Certificate90H8HostPadding
import Erdos23Certificate90H8CoreHost170Pairs
import Erdos23Certificate90H8CoreHost170Grams
import Erdos23Certificate90H8WideWindow165
import Erdos23Certificate90H8CoreHost171Pairs
import Erdos23Certificate90H8CoreHost171Grams
import Erdos23Certificate90H8CoreHost172Pairs
import Erdos23Certificate90H8CoreHost172Grams
import Erdos23Certificate90H8CoreHost173Pairs
import Erdos23Certificate90H8CoreHost173Grams
import Erdos23Certificate90H8CoreHost174Pairs
import Erdos23Certificate90H8CoreHost174Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked170 : score (matrix 8 0x8041b13) < 0 := by
  have padded : Erdos23Certificate90H8Core.host170 = matrix 8 0x8041b13 :=
    Erdos23Certificate90H8.padded_eq 0x8041b13 Erdos23Certificate90H8Core.padding170 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host170 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host170 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags170_2, Erdos23Certificate90H8Core.tagOK170_2, Erdos23Certificate90H8Core.tagLabel170_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host170 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags170_3, Erdos23Certificate90H8Core.tagOK170_3, Erdos23Certificate90H8Core.tagLabel170_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host170 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags170_4, Erdos23Certificate90H8Core.tagOK170_4, Erdos23Certificate90H8Core.tagLabel170_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host170 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags170_5, Erdos23Certificate90H8Core.tagOK170_5, Erdos23Certificate90H8Core.tagLabel170_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host170 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags170_6, Erdos23Certificate90H8Core.tagOK170_6, Erdos23Certificate90H8Core.tagLabel170_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host170 = -946658163974429995748352000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host170 tags4 tags5).trans Erdos23Certificate90H8Core.number170_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host170 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host170 Erdos23Certificate90H8Core.tags170_5 Erdos23Certificate90H8Core.tagOK170_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host170 tags5).trans (hs.trans Erdos23Certificate90H8Core.number170_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host170 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host170 tags6).trans Erdos23Certificate90H8Core.number170_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host170 = -166159423560749327434690116590592000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host170 tags6).trans Erdos23Certificate90H8Core.number170_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host170 = -86248979677500858153737372583936000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host170 tags6).trans Erdos23Certificate90H8Core.number170_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host170 = -324538783324303389811200000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host170 tags6).trans Erdos23Certificate90H8Core.number170_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host170 = -1532077951453103980967632019573760000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host170 tags6).trans Erdos23Certificate90H8Core.number170_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host170 = 1527426078563892913781760000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host170 tags6).trans Erdos23Certificate90H8Core.number170_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host170 = -72708934404123014325178030000128000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host170 tags6).trans Erdos23Certificate90H8Core.number170_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host170 = -81422512436345354356599266728366080 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host170 Erdos23Certificate90H8Core.tags170_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host170 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number170_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host170 = 525060436071321344699799806906634240 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host170 Erdos23Certificate90H8Core.tags170_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host170 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number170_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host170 = -7982404294310355961641262443724800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host170 Erdos23Certificate90H8Core.tags170_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host170 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number170_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host170 = -56996842131117303680972046914703360 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host170 Erdos23Certificate90H8Core.tags170_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host170 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number170_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host170 = -176027496502128342355118966132305920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host170 Erdos23Certificate90H8Core.tags170_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host170 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number170_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host170 = 41465258604674454626851541898700800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host170 Erdos23Certificate90H8Core.tags170_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host170 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number170_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host170 = 238626452341674522754628325442744320 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host170 Erdos23Certificate90H8Core.tags170_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host170 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number170_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host170 = 323313427602626691474724350760243200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host170 Erdos23Certificate90H8Core.tags170_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host170 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number170_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host170 = -24445713258378789026026308987095040 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host170 Erdos23Certificate90H8Core.tags170_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host170 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number170_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host170 = 134676135524398056353117948131891200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host170 Erdos23Certificate90H8Core.tags170_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host170 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number170_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host170 = 97444843288823878372974855271219200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host170 Erdos23Certificate90H8Core.tags170_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host170 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number170_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host170 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host170 = 586991538586718813059309437690758400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost170
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host170 = -263034432360036697981123852419840 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host170).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked171 : score (matrix 8 0x49b13) < 0 := by
  have padded : Erdos23Certificate90H8Core.host171 = matrix 8 0x49b13 :=
    Erdos23Certificate90H8.padded_eq 0x49b13 Erdos23Certificate90H8Core.padding171 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host171 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host171 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags171_2, Erdos23Certificate90H8Core.tagOK171_2, Erdos23Certificate90H8Core.tagLabel171_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host171 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags171_3, Erdos23Certificate90H8Core.tagOK171_3, Erdos23Certificate90H8Core.tagLabel171_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host171 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags171_4, Erdos23Certificate90H8Core.tagOK171_4, Erdos23Certificate90H8Core.tagLabel171_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host171 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags171_5, Erdos23Certificate90H8Core.tagOK171_5, Erdos23Certificate90H8Core.tagLabel171_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host171 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags171_6, Erdos23Certificate90H8Core.tagOK171_6, Erdos23Certificate90H8Core.tagLabel171_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host171 = 366242673255047540582400000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host171 tags4 tags5).trans Erdos23Certificate90H8Core.number171_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host171 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host171 Erdos23Certificate90H8Core.tags171_5 Erdos23Certificate90H8Core.tagOK171_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host171 tags5).trans (hs.trans Erdos23Certificate90H8Core.number171_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host171 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host171 tags6).trans Erdos23Certificate90H8Core.number171_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host171 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host171 tags6).trans Erdos23Certificate90H8Core.number171_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host171 = -121037059819521280512000000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host171 tags6).trans Erdos23Certificate90H8Core.number171_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host171 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host171 tags6).trans Erdos23Certificate90H8Core.number171_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host171 = -430339958968750675891200000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host171 tags6).trans Erdos23Certificate90H8Core.number171_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host171 = -283240299909601442580480000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host171 tags6).trans Erdos23Certificate90H8Core.number171_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host171 = -179800327180143916646400000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host171 tags6).trans Erdos23Certificate90H8Core.number171_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host171 = 123529044950652768845767040461271040 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host171 Erdos23Certificate90H8Core.tags171_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host171 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number171_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host171 = -57690988775095753183725079452794880 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host171 Erdos23Certificate90H8Core.tags171_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host171 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number171_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host171 = 11768012830464971721765880179916800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host171 Erdos23Certificate90H8Core.tags171_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host171 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number171_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host171 = 718489409630037837089967569134080000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host171 Erdos23Certificate90H8Core.tags171_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host171 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number171_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host171 = -85670052184770516382508107673763840 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host171 Erdos23Certificate90H8Core.tags171_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host171 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number171_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host171 = 90710309765550451180354272815616000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host171 Erdos23Certificate90H8Core.tags171_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host171 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number171_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host171 = -803132841998836173512074845356236800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host171 Erdos23Certificate90H8Core.tags171_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host171 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number171_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host171 = -436958207636140012406929867799101440 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host171 Erdos23Certificate90H8Core.tags171_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host171 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number171_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host171 = -46560409527585315025742872982200320 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host171 Erdos23Certificate90H8Core.tags171_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host171 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number171_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host171 = -43922266035788228535695420957030400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host171 Erdos23Certificate90H8Core.tags171_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host171 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number171_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host171 = 384733871229396659508765116286566400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host171 Erdos23Certificate90H8Core.tags171_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host171 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number171_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host171 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host171 = 792616171066162511095663255078905600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost171
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host171 = -262919308920574652073060264771840 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host171).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked172 : score (matrix 8 0x249b13) < 0 := by
  have padded : Erdos23Certificate90H8Core.host172 = matrix 8 0x249b13 :=
    Erdos23Certificate90H8.padded_eq 0x249b13 Erdos23Certificate90H8Core.padding172 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host172 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host172 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags172_2, Erdos23Certificate90H8Core.tagOK172_2, Erdos23Certificate90H8Core.tagLabel172_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host172 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags172_3, Erdos23Certificate90H8Core.tagOK172_3, Erdos23Certificate90H8Core.tagLabel172_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host172 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags172_4, Erdos23Certificate90H8Core.tagOK172_4, Erdos23Certificate90H8Core.tagLabel172_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host172 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags172_5, Erdos23Certificate90H8Core.tagOK172_5, Erdos23Certificate90H8Core.tagLabel172_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host172 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags172_6, Erdos23Certificate90H8Core.tagOK172_6, Erdos23Certificate90H8Core.tagLabel172_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host172 = -347345365471762621759488000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host172 tags4 tags5).trans Erdos23Certificate90H8Core.number172_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host172 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host172 Erdos23Certificate90H8Core.tags172_5 Erdos23Certificate90H8Core.tagOK172_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host172 tags5).trans (hs.trans Erdos23Certificate90H8Core.number172_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host172 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host172 tags6).trans Erdos23Certificate90H8Core.number172_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host172 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host172 tags6).trans Erdos23Certificate90H8Core.number172_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host172 = -408565882977654632186880000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host172 tags6).trans Erdos23Certificate90H8Core.number172_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host172 = 1545977923851350578659840000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host172 tags6).trans Erdos23Certificate90H8Core.number172_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host172 = -257512971908984261944320000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host172 tags6).trans Erdos23Certificate90H8Core.number172_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host172 = -313634331109811090611529812601856000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host172 tags6).trans Erdos23Certificate90H8Core.number172_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host172 = -67818378174767111485440000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host172 tags6).trans Erdos23Certificate90H8Core.number172_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host172 = -908791488819020165695058677206067200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host172 Erdos23Certificate90H8Core.tags172_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host172 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number172_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host172 = -183513718961601742832944841496391680 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host172 Erdos23Certificate90H8Core.tags172_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host172 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number172_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host172 = 2821094207970113059727869757030400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host172 Erdos23Certificate90H8Core.tags172_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host172 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number172_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host172 = -191005213607033165023028727574241280 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host172 Erdos23Certificate90H8Core.tags172_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host172 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number172_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host172 = -21375877115092347173090435846461440 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host172 Erdos23Certificate90H8Core.tags172_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host172 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number172_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host172 = -3257556525562409754821025586790400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host172 Erdos23Certificate90H8Core.tags172_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host172 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number172_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host172 = 105079194332264709894830161496002560 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host172 Erdos23Certificate90H8Core.tags172_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host172 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number172_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host172 = 360082792986005611988587002280734720 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host172 Erdos23Certificate90H8Core.tags172_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host172 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number172_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host172 = 19380355700980790824089492095616000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host172 Erdos23Certificate90H8Core.tags172_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host172 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number172_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host172 = 44636447546537767405751828101478400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host172 Erdos23Certificate90H8Core.tags172_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host172 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number172_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host172 = 103152955839553914833359222972416000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host172 Erdos23Certificate90H8Core.tags172_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host172 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number172_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host172 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host172 = 521427497822429473269337496661446400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost172
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host172 = -262522384196588531078446947083520 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host172).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked173 : score (matrix 8 0x849b13) < 0 := by
  have padded : Erdos23Certificate90H8Core.host173 = matrix 8 0x849b13 :=
    Erdos23Certificate90H8.padded_eq 0x849b13 Erdos23Certificate90H8Core.padding173 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host173 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host173 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags173_2, Erdos23Certificate90H8Core.tagOK173_2, Erdos23Certificate90H8Core.tagLabel173_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host173 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags173_3, Erdos23Certificate90H8Core.tagOK173_3, Erdos23Certificate90H8Core.tagLabel173_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host173 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags173_4, Erdos23Certificate90H8Core.tagOK173_4, Erdos23Certificate90H8Core.tagLabel173_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host173 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags173_5, Erdos23Certificate90H8Core.tagOK173_5, Erdos23Certificate90H8Core.tagLabel173_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host173 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags173_6, Erdos23Certificate90H8Core.tagOK173_6, Erdos23Certificate90H8Core.tagLabel173_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host173 = 32549273292409117719552000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host173 tags4 tags5).trans Erdos23Certificate90H8Core.number173_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host173 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host173 Erdos23Certificate90H8Core.tags173_5 Erdos23Certificate90H8Core.tagOK173_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host173 tags5).trans (hs.trans Erdos23Certificate90H8Core.number173_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host173 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host173 tags6).trans Erdos23Certificate90H8Core.number173_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host173 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host173 tags6).trans Erdos23Certificate90H8Core.number173_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host173 = 281325922537799345310720000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host173 tags6).trans Erdos23Certificate90H8Core.number173_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host173 = 8968053918278521059840000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host173 tags6).trans Erdos23Certificate90H8Core.number173_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host173 = -665186092694147651235840000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host173 tags6).trans Erdos23Certificate90H8Core.number173_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host173 = -253375338767254942765728110063616000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host173 tags6).trans Erdos23Certificate90H8Core.number173_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host173 = -44062266041094619422720000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host173 tags6).trans Erdos23Certificate90H8Core.number173_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host173 = 240642146546232431702721568592440320 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host173 Erdos23Certificate90H8Core.tags173_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host173 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number173_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host173 = 17841440159162568797839497909642240 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host173 Erdos23Certificate90H8Core.tags173_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host173 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number173_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host173 = 13557077528489423422905652745011200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host173 Erdos23Certificate90H8Core.tags173_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host173 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number173_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host173 = 293210207005008729546630864922152960 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host173 Erdos23Certificate90H8Core.tags173_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host173 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number173_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host173 = -62925096229487797683944125001164800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host173 Erdos23Certificate90H8Core.tags173_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host173 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number173_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host173 = 41990437953366685684008020544153600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host173 Erdos23Certificate90H8Core.tags173_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host173 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number173_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host173 = 24658300026823325897406796570460160 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host173 Erdos23Certificate90H8Core.tags173_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host173 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number173_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host173 = -152501003272755584332153237191720960 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host173 Erdos23Certificate90H8Core.tags173_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host173 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number173_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host173 = 32589214212548485965112978741455360 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host173 Erdos23Certificate90H8Core.tags173_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host173 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number173_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host173 = 57734281638631637023620788038656000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host173 Erdos23Certificate90H8Core.tags173_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host173 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number173_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host173 = -146815585418983716239775591673036800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host173 Erdos23Certificate90H8Core.tags173_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host173 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number173_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host173 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host173 = 279536397816075972275712331741017600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost173
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host173 = -262629788898067274090564124549120 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host173).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked174 : score (matrix 8 0x1849b13) < 0 := by
  have padded : Erdos23Certificate90H8Core.host174 = matrix 8 0x1849b13 :=
    Erdos23Certificate90H8.padded_eq 0x1849b13 Erdos23Certificate90H8Core.padding174 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host174 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host174 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags174_2, Erdos23Certificate90H8Core.tagOK174_2, Erdos23Certificate90H8Core.tagLabel174_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host174 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags174_3, Erdos23Certificate90H8Core.tagOK174_3, Erdos23Certificate90H8Core.tagLabel174_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host174 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags174_4, Erdos23Certificate90H8Core.tagOK174_4, Erdos23Certificate90H8Core.tagLabel174_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host174 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags174_5, Erdos23Certificate90H8Core.tagOK174_5, Erdos23Certificate90H8Core.tagLabel174_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host174 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags174_6, Erdos23Certificate90H8Core.tagOK174_6, Erdos23Certificate90H8Core.tagLabel174_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host174 = -389918019854929050777600000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host174 tags4 tags5).trans Erdos23Certificate90H8Core.number174_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host174 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host174 Erdos23Certificate90H8Core.tags174_5 Erdos23Certificate90H8Core.tagOK174_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host174 tags5).trans (hs.trans Erdos23Certificate90H8Core.number174_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host174 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host174 tags6).trans Erdos23Certificate90H8Core.number174_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host174 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host174 tags6).trans Erdos23Certificate90H8Core.number174_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host174 = 464202929330712938741760000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host174 tags6).trans Erdos23Certificate90H8Core.number174_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host174 = -483424481967944476861440000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host174 tags6).trans Erdos23Certificate90H8Core.number174_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host174 = 12401747922122105057280000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host174 tags6).trans Erdos23Certificate90H8Core.number174_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host174 = -2162834183410497053614080000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host174 tags6).trans Erdos23Certificate90H8Core.number174_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host174 = -50104749724268726108160000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host174 tags6).trans Erdos23Certificate90H8Core.number174_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host174 = 628670948255684875835381099916288000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host174 Erdos23Certificate90H8Core.tags174_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host174 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number174_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host174 = -344738414474356941919641292810629120 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host174 Erdos23Certificate90H8Core.tags174_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host174 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number174_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host174 = 136076798990693260410714036633600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host174 Erdos23Certificate90H8Core.tags174_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host174 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number174_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host174 = 970854042619198347997394631740497920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host174 Erdos23Certificate90H8Core.tags174_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host174 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number174_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host174 = 239873062601386563932022821939712000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host174 Erdos23Certificate90H8Core.tags174_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host174 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number174_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host174 = -98348219870775236722835774201548800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host174 Erdos23Certificate90H8Core.tags174_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host174 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number174_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host174 = -1137912182514223701371496466804776960 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host174 Erdos23Certificate90H8Core.tags174_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host174 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number174_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host174 = 1501146419258779658337632711830732800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host174 Erdos23Certificate90H8Core.tags174_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host174 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number174_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host174 = 150625480809122000683133805539328000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host174 Erdos23Certificate90H8Core.tags174_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host174 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number174_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host174 = 149159441596549392178691877683712000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host174 Erdos23Certificate90H8Core.tags174_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host174 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number174_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host174 = -136692787385854733135823290607206400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host174 Erdos23Certificate90H8Core.tags174_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host174 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number174_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host174 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host174 = 686640474472385496398741698669977600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost174
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host174 = -262415537917848088627463067279360 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host174).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
