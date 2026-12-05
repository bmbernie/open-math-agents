import Erdos23Certificate90H8BlockAssembly
import Erdos23Certificate90H8HostPadding
import Erdos23Certificate90H8CoreHost190Pairs
import Erdos23Certificate90H8CoreHost190Grams
import Erdos23Certificate90H8WideWindow180
import Erdos23Certificate90H8CoreHost191Pairs
import Erdos23Certificate90H8CoreHost191Grams
import Erdos23Certificate90H8CoreHost192Pairs
import Erdos23Certificate90H8CoreHost192Grams
import Erdos23Certificate90H8CoreHost193Pairs
import Erdos23Certificate90H8CoreHost193Grams
import Erdos23Certificate90H8CoreHost194Pairs
import Erdos23Certificate90H8CoreHost194Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked190 : score (matrix 8 0x109b13) < 0 := by
  have padded : Erdos23Certificate90H8Core.host190 = matrix 8 0x109b13 :=
    Erdos23Certificate90H8.padded_eq 0x109b13 Erdos23Certificate90H8Core.padding190 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host190 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host190 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags190_2, Erdos23Certificate90H8Core.tagOK190_2, Erdos23Certificate90H8Core.tagLabel190_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host190 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags190_3, Erdos23Certificate90H8Core.tagOK190_3, Erdos23Certificate90H8Core.tagLabel190_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host190 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags190_4, Erdos23Certificate90H8Core.tagOK190_4, Erdos23Certificate90H8Core.tagLabel190_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host190 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags190_5, Erdos23Certificate90H8Core.tagOK190_5, Erdos23Certificate90H8Core.tagLabel190_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host190 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags190_6, Erdos23Certificate90H8Core.tagOK190_6, Erdos23Certificate90H8Core.tagLabel190_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host190 = 418078663136019265830912000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host190 tags4 tags5).trans Erdos23Certificate90H8Core.number190_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host190 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host190 Erdos23Certificate90H8Core.tags190_5 Erdos23Certificate90H8Core.tagOK190_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host190 tags5).trans (hs.trans Erdos23Certificate90H8Core.number190_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host190 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host190 tags6).trans Erdos23Certificate90H8Core.number190_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host190 = -131806263731516404208640000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host190 tags6).trans Erdos23Certificate90H8Core.number190_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host190 = -1049489549395565008903524393237504000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host190 tags6).trans Erdos23Certificate90H8Core.number190_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host190 = 542637105355493818993765460164608000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host190 tags6).trans Erdos23Certificate90H8Core.number190_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host190 = -654162278676119093422080000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host190 tags6).trans Erdos23Certificate90H8Core.number190_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host190 = -31072040315301537699840000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host190 tags6).trans Erdos23Certificate90H8Core.number190_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host190 = -203143490112903617249280000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host190 tags6).trans Erdos23Certificate90H8Core.number190_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host190 = 335395015795679455670763264719708160 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host190 Erdos23Certificate90H8Core.tags190_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host190 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number190_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host190 = -514311369938583558432257673778360320 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host190 Erdos23Certificate90H8Core.tags190_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host190 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number190_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host190 = 6719022066081514098323167720243200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host190 Erdos23Certificate90H8Core.tags190_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host190 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number190_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host190 = -267770834834361215732054679336099840 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host190 Erdos23Certificate90H8Core.tags190_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host190 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number190_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host190 = -287512902594272340431053520114442240 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host190 Erdos23Certificate90H8Core.tags190_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host190 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number190_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host190 = 29139687695807725146325183406592000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host190 Erdos23Certificate90H8Core.tags190_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host190 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number190_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host190 = 17831410101411329610278886981795840 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host190 Erdos23Certificate90H8Core.tags190_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host190 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number190_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host190 = -190850356773124035900012773838950400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host190 Erdos23Certificate90H8Core.tags190_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host190 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number190_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host190 = 4957284697657346187698438587929600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host190 Erdos23Certificate90H8Core.tags190_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host190 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number190_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host190 = -148975533523708717161270624560640000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host190 Erdos23Certificate90H8Core.tags190_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host190 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number190_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host190 = 448560254280640484915426938326220800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host190 Erdos23Certificate90H8Core.tags190_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host190 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number190_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host190 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host190 = 1675513638299062858843394816123232000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost190
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host190 = -262538467601729843125508835667200 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host190).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked191 : score (matrix 8 0x309b13) < 0 := by
  have padded : Erdos23Certificate90H8Core.host191 = matrix 8 0x309b13 :=
    Erdos23Certificate90H8.padded_eq 0x309b13 Erdos23Certificate90H8Core.padding191 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host191 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host191 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags191_2, Erdos23Certificate90H8Core.tagOK191_2, Erdos23Certificate90H8Core.tagLabel191_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host191 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags191_3, Erdos23Certificate90H8Core.tagOK191_3, Erdos23Certificate90H8Core.tagLabel191_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host191 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags191_4, Erdos23Certificate90H8Core.tagOK191_4, Erdos23Certificate90H8Core.tagLabel191_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host191 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags191_5, Erdos23Certificate90H8Core.tagOK191_5, Erdos23Certificate90H8Core.tagLabel191_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host191 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags191_6, Erdos23Certificate90H8Core.tagOK191_6, Erdos23Certificate90H8Core.tagLabel191_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host191 = -834386688347420941996032000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host191 tags4 tags5).trans Erdos23Certificate90H8Core.number191_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host191 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host191 Erdos23Certificate90H8Core.tags191_5 Erdos23Certificate90H8Core.tagOK191_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host191 tags5).trans (hs.trans Erdos23Certificate90H8Core.number191_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host191 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host191 tags6).trans Erdos23Certificate90H8Core.number191_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host191 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host191 tags6).trans Erdos23Certificate90H8Core.number191_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host191 = -1033379849050540275271680000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host191 tags6).trans Erdos23Certificate90H8Core.number191_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host191 = 1212780356175571166269440000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host191 tags6).trans Erdos23Certificate90H8Core.number191_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host191 = -533440173728578089093120000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host191 tags6).trans Erdos23Certificate90H8Core.number191_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host191 = -389766630535951641477120000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host191 tags6).trans Erdos23Certificate90H8Core.number191_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host191 = -24684767749928627283019389548544000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host191 tags6).trans Erdos23Certificate90H8Core.number191_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host191 = 325577720339303592816571867072450560 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host191 Erdos23Certificate90H8Core.tags191_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host191 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number191_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host191 = -801688135636610661531458839994357760 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host191 Erdos23Certificate90H8Core.tags191_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host191 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number191_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host191 = -2767128937471397412186730065100800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host191 Erdos23Certificate90H8Core.tags191_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host191 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number191_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host191 = 565458392113588921213961503004528640 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host191 Erdos23Certificate90H8Core.tags191_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host191 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number191_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host191 = -169609533753380933669236068083773440 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host191 Erdos23Certificate90H8Core.tags191_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host191 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number191_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host191 = 74058064954993144844191376259379200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host191 Erdos23Certificate90H8Core.tags191_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host191 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number191_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host191 = -12724027663376267332474152588963840 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host191 Erdos23Certificate90H8Core.tags191_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host191 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number191_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host191 = 155279464314528207351127356416286720 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host191 Erdos23Certificate90H8Core.tags191_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host191 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number191_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host191 = -25669478249923721324386588611809280 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host191 Erdos23Certificate90H8Core.tags191_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host191 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number191_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host191 = -110512104847404540647488343192678400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host191 Erdos23Certificate90H8Core.tags191_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host191 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number191_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host191 = 345325454373228403427467766946201600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host191 Erdos23Certificate90H8Core.tags191_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host191 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number191_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host191 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host191 = 1259886577291329940101678852861753600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost191
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host191 = -262488938043721013763389524627200 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host191).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked192 : score (matrix 8 0x509b13) < 0 := by
  have padded : Erdos23Certificate90H8Core.host192 = matrix 8 0x509b13 :=
    Erdos23Certificate90H8.padded_eq 0x509b13 Erdos23Certificate90H8Core.padding192 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host192 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host192 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags192_2, Erdos23Certificate90H8Core.tagOK192_2, Erdos23Certificate90H8Core.tagLabel192_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host192 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags192_3, Erdos23Certificate90H8Core.tagOK192_3, Erdos23Certificate90H8Core.tagLabel192_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host192 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags192_4, Erdos23Certificate90H8Core.tagOK192_4, Erdos23Certificate90H8Core.tagLabel192_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host192 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags192_5, Erdos23Certificate90H8Core.tagOK192_5, Erdos23Certificate90H8Core.tagLabel192_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host192 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags192_6, Erdos23Certificate90H8Core.tagOK192_6, Erdos23Certificate90H8Core.tagLabel192_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host192 = -475247637035053917382656000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host192 tags4 tags5).trans Erdos23Certificate90H8Core.number192_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host192 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host192 Erdos23Certificate90H8Core.tags192_5 Erdos23Certificate90H8Core.tagOK192_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host192 tags5).trans (hs.trans Erdos23Certificate90H8Core.number192_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host192 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host192 tags6).trans Erdos23Certificate90H8Core.number192_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host192 = -172707385518960643169280000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host192 tags6).trans Erdos23Certificate90H8Core.number192_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host192 = -849097187254739752645153147656192000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host192 tags6).trans Erdos23Certificate90H8Core.number192_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host192 = -532859443341808054348800000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host192 tags6).trans Erdos23Certificate90H8Core.number192_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host192 = 2178490417896338024371200000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host192 tags6).trans Erdos23Certificate90H8Core.number192_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host192 = -2107639017805567596134400000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host192 tags6).trans Erdos23Certificate90H8Core.number192_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host192 = -21293332783572337044480000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host192 tags6).trans Erdos23Certificate90H8Core.number192_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host192 = -270000131750489805704341954186106880 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host192 Erdos23Certificate90H8Core.tags192_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host192 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number192_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host192 = -237185714823202205815910996687616000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host192 Erdos23Certificate90H8Core.tags192_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host192 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number192_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host192 = -2227896556413344563714842702643200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host192 Erdos23Certificate90H8Core.tags192_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host192 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number192_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host192 = 288134739441508213757952831276195840 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host192 Erdos23Certificate90H8Core.tags192_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host192 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number192_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host192 = -234951706207471091368371325745479680 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host192 Erdos23Certificate90H8Core.tags192_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host192 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number192_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host192 = -54960524182246015401098794070630400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host192 Erdos23Certificate90H8Core.tags192_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host192 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number192_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host192 = 49361965821268737635265611594342400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host192 Erdos23Certificate90H8Core.tags192_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host192 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number192_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host192 = 171701677625455393947830966215127040 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host192 Erdos23Certificate90H8Core.tags192_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host192 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number192_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host192 = 25436836357460649501434916238755840 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host192 Erdos23Certificate90H8Core.tags192_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host192 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number192_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host192 = -44433815674065833802462713701171200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host192 Erdos23Certificate90H8Core.tags192_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host192 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number192_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host192 = 168832480583097683318559837546086400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host192 Erdos23Certificate90H8Core.tags192_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host192 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number192_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host192 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host192 = 2120383040881199826324476539119340800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost192
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host192 = -262634327262068523949072759991040 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host192).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked193 : score (matrix 8 0x1109b13) < 0 := by
  have padded : Erdos23Certificate90H8Core.host193 = matrix 8 0x1109b13 :=
    Erdos23Certificate90H8.padded_eq 0x1109b13 Erdos23Certificate90H8Core.padding193 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host193 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host193 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags193_2, Erdos23Certificate90H8Core.tagOK193_2, Erdos23Certificate90H8Core.tagLabel193_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host193 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags193_3, Erdos23Certificate90H8Core.tagOK193_3, Erdos23Certificate90H8Core.tagLabel193_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host193 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags193_4, Erdos23Certificate90H8Core.tagOK193_4, Erdos23Certificate90H8Core.tagLabel193_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host193 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags193_5, Erdos23Certificate90H8Core.tagOK193_5, Erdos23Certificate90H8Core.tagLabel193_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host193 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags193_6, Erdos23Certificate90H8Core.tagOK193_6, Erdos23Certificate90H8Core.tagLabel193_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host193 = -1570133168481734157514752000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host193 tags4 tags5).trans Erdos23Certificate90H8Core.number193_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host193 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host193 Erdos23Certificate90H8Core.tags193_5 Erdos23Certificate90H8Core.tagOK193_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host193 tags5).trans (hs.trans Erdos23Certificate90H8Core.number193_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host193 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host193 tags6).trans Erdos23Certificate90H8Core.number193_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host193 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host193 tags6).trans Erdos23Certificate90H8Core.number193_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host193 = 111466091737016197650739004055552000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host193 tags6).trans Erdos23Certificate90H8Core.number193_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host193 = -740940672062391261353463744391680000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host193 tags6).trans Erdos23Certificate90H8Core.number193_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host193 = -963022383006103371521561348206080000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host193 tags6).trans Erdos23Certificate90H8Core.number193_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host193 = 57083637331358619125760000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host193 tags6).trans Erdos23Certificate90H8Core.number193_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host193 = -50031562719105940008960000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host193 tags6).trans Erdos23Certificate90H8Core.number193_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host193 = -106692878637164438399128494000476160 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host193 Erdos23Certificate90H8Core.tags193_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host193 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number193_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host193 = 1516236352692051047716406872429240320 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host193 Erdos23Certificate90H8Core.tags193_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host193 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number193_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host193 = 69063549415416165575572853479833600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host193 Erdos23Certificate90H8Core.tags193_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host193 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number193_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host193 = 107137374835046835604694069963243520 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host193 Erdos23Certificate90H8Core.tags193_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host193 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number193_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host193 = 121906911184683062442289664678154240 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host193 Erdos23Certificate90H8Core.tags193_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host193 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number193_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host193 = 68716672770003900147995931438796800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host193 Erdos23Certificate90H8Core.tags193_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host193 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number193_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host193 = 77765100418116447129429603770880000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host193 Erdos23Certificate90H8Core.tags193_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host193 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number193_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host193 = 101061521824135666766491612224552960 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host193 Erdos23Certificate90H8Core.tags193_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host193 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number193_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host193 = 31224812860990585421282760339594240 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host193 Erdos23Certificate90H8Core.tags193_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host193 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number193_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host193 = -63325699983510866131209038464204800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host193 Erdos23Certificate90H8Core.tags193_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host193 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number193_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host193 = 92196057090818226858261366148300800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host193 Erdos23Certificate90H8Core.tags193_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host193 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number193_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host193 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host193 = 1140025434161213515135705148668435200 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost193
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host193 = -262848569159765354445737865857280 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host193).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked194 : score (matrix 8 0x4309b13) < 0 := by
  have padded : Erdos23Certificate90H8Core.host194 = matrix 8 0x4309b13 :=
    Erdos23Certificate90H8.padded_eq 0x4309b13 Erdos23Certificate90H8Core.padding194 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host194 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host194 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags194_2, Erdos23Certificate90H8Core.tagOK194_2, Erdos23Certificate90H8Core.tagLabel194_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host194 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags194_3, Erdos23Certificate90H8Core.tagOK194_3, Erdos23Certificate90H8Core.tagLabel194_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host194 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags194_4, Erdos23Certificate90H8Core.tagOK194_4, Erdos23Certificate90H8Core.tagLabel194_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host194 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags194_5, Erdos23Certificate90H8Core.tagOK194_5, Erdos23Certificate90H8Core.tagLabel194_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host194 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags194_6, Erdos23Certificate90H8Core.tagOK194_6, Erdos23Certificate90H8Core.tagLabel194_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host194 = -2129700274420882010867712000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host194 tags4 tags5).trans Erdos23Certificate90H8Core.number194_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host194 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host194 Erdos23Certificate90H8Core.tags194_5 Erdos23Certificate90H8Core.tagOK194_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host194 tags5).trans (hs.trans Erdos23Certificate90H8Core.number194_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host194 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host194 tags6).trans Erdos23Certificate90H8Core.number194_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host194 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host194 tags6).trans Erdos23Certificate90H8Core.number194_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host194 = -148988987748778844620800000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host194 tags6).trans Erdos23Certificate90H8Core.number194_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host194 = 1697607617666053736087370808565760000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host194 tags6).trans Erdos23Certificate90H8Core.number194_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host194 = 256437517919536119178395000059904000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host194 tags6).trans Erdos23Certificate90H8Core.number194_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host194 = -888718969427819866132739657121792000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host194 tags6).trans Erdos23Certificate90H8Core.number194_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host194 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host194 tags6).trans Erdos23Certificate90H8Core.number194_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host194 = 1469424363247284110828267657375784960 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host194 Erdos23Certificate90H8Core.tags194_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host194 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number194_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host194 = -1402431486412792560393101933442539520 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host194 Erdos23Certificate90H8Core.tags194_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host194 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number194_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host194 = -31008363424377864200951898960691200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host194 Erdos23Certificate90H8Core.tags194_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host194 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number194_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host194 = 1507160198331985055715208604474449920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host194 Erdos23Certificate90H8Core.tags194_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host194 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number194_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host194 = -501996101596812799054696234987560960 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host194 Erdos23Certificate90H8Core.tags194_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host194 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number194_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host194 = 57612142816161819763226144037580800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host194 Erdos23Certificate90H8Core.tags194_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host194 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number194_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host194 = -1013175528134193198330720899972751360 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host194 Erdos23Certificate90H8Core.tags194_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host194 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number194_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host194 = -511580124641759752271308917188321280 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host194 Erdos23Certificate90H8Core.tags194_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host194 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number194_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host194 = 75997963746501185893883527962992640 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host194 Erdos23Certificate90H8Core.tags194_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host194 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number194_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host194 = -182660454256914188377989976780185600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host194 Erdos23Certificate90H8Core.tags194_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host194 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number194_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host194 = 610853176594891201879248946878873600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host194 Erdos23Certificate90H8Core.tags194_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host194 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number194_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host194 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host194 = 1134904348431599698214103261264768000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost194
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host194 = -262961310318156690317567833728000 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host194).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
