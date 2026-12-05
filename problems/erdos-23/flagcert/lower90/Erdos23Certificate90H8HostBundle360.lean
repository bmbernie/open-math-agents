import Erdos23Certificate90H8BlockAssembly
import Erdos23Certificate90H8HostPadding
import Erdos23Certificate90H8CoreHost360Pairs
import Erdos23Certificate90H8CoreHost360Grams
import Erdos23Certificate90H8WideWindow360
import Erdos23Certificate90H8CoreHost361Pairs
import Erdos23Certificate90H8CoreHost361Grams
import Erdos23Certificate90H8CoreHost362Pairs
import Erdos23Certificate90H8CoreHost362Grams
import Erdos23Certificate90H8CoreHost363Pairs
import Erdos23Certificate90H8CoreHost363Grams
import Erdos23Certificate90H8CoreHost364Pairs
import Erdos23Certificate90H8CoreHost364Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked360 : score (matrix 8 0x800a5b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host360 = matrix 8 0x800a5b3 :=
    Erdos23Certificate90H8.padded_eq 0x800a5b3 Erdos23Certificate90H8Core.padding360 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host360 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host360 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags360_2, Erdos23Certificate90H8Core.tagOK360_2, Erdos23Certificate90H8Core.tagLabel360_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host360 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags360_3, Erdos23Certificate90H8Core.tagOK360_3, Erdos23Certificate90H8Core.tagLabel360_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host360 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags360_4, Erdos23Certificate90H8Core.tagOK360_4, Erdos23Certificate90H8Core.tagLabel360_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host360 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags360_5, Erdos23Certificate90H8Core.tagOK360_5, Erdos23Certificate90H8Core.tagLabel360_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host360 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags360_6, Erdos23Certificate90H8Core.tagOK360_6, Erdos23Certificate90H8Core.tagLabel360_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host360 = -588164605518774275582976000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host360 tags4 tags5).trans Erdos23Certificate90H8Core.number360_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host360 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host360 Erdos23Certificate90H8Core.tags360_5 Erdos23Certificate90H8Core.tagOK360_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host360 tags5).trans (hs.trans Erdos23Certificate90H8Core.number360_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host360 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host360 tags6).trans Erdos23Certificate90H8Core.number360_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host360 = -391996713825186682514430516208128000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host360 tags6).trans Erdos23Certificate90H8Core.number360_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host360 = 278653637520142026024960000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host360 tags6).trans Erdos23Certificate90H8Core.number360_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host360 = -223566545632120367216775029093376000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host360 tags6).trans Erdos23Certificate90H8Core.number360_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host360 = 751174430400948359464960892355072000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host360 tags6).trans Erdos23Certificate90H8Core.number360_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host360 = 179757017199130944545280000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host360 tags6).trans Erdos23Certificate90H8Core.number360_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host360 = 4534615018901055810925846444032000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host360 tags6).trans Erdos23Certificate90H8Core.number360_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host360 = -261387389955692257912211361753231360 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host360 Erdos23Certificate90H8Core.tags360_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host360 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number360_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host360 = 577265055833799361638303061059901440 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host360 Erdos23Certificate90H8Core.tags360_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host360 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number360_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host360 = 12139945149471920839510808341708800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host360 Erdos23Certificate90H8Core.tags360_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host360 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number360_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host360 = 872944352195229045158773237939998720 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host360 Erdos23Certificate90H8Core.tags360_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host360 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number360_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host360 = 149742108837736201128628327050240000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host360 Erdos23Certificate90H8Core.tags360_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host360 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number360_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host360 = -105058929435436323019448708841216000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host360 Erdos23Certificate90H8Core.tags360_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host360 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number360_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host360 = 376318965896743340566923269389516800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host360 Erdos23Certificate90H8Core.tags360_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host360 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number360_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host360 = 309560036923249019540975159743242240 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host360 Erdos23Certificate90H8Core.tags360_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host360 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number360_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host360 = -3111799032876546915063511743697920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host360 Erdos23Certificate90H8Core.tags360_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host360 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number360_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host360 = 7069569974005930639489337706086400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host360 Erdos23Certificate90H8Core.tags360_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host360 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number360_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host360 = -460300632193847122165937119091097600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host360 Erdos23Certificate90H8Core.tags360_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host360 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number360_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host360 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host360 = -1485836038266661728091741694743699200 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost360
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host360 = -262918911238098059854001444647680 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host360).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked361 : score (matrix 8 0x825b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host361 = matrix 8 0x825b3 :=
    Erdos23Certificate90H8.padded_eq 0x825b3 Erdos23Certificate90H8Core.padding361 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host361 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host361 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags361_2, Erdos23Certificate90H8Core.tagOK361_2, Erdos23Certificate90H8Core.tagLabel361_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host361 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags361_3, Erdos23Certificate90H8Core.tagOK361_3, Erdos23Certificate90H8Core.tagLabel361_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host361 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags361_4, Erdos23Certificate90H8Core.tagOK361_4, Erdos23Certificate90H8Core.tagLabel361_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host361 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags361_5, Erdos23Certificate90H8Core.tagOK361_5, Erdos23Certificate90H8Core.tagLabel361_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host361 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags361_6, Erdos23Certificate90H8Core.tagOK361_6, Erdos23Certificate90H8Core.tagLabel361_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host361 = 994078966969286724556800000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host361 tags4 tags5).trans Erdos23Certificate90H8Core.number361_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host361 = 38849311466302740480000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host361 Erdos23Certificate90H8Core.tags361_5 Erdos23Certificate90H8Core.tagOK361_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host361 tags5).trans (hs.trans Erdos23Certificate90H8Core.number361_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host361 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host361 tags6).trans Erdos23Certificate90H8Core.number361_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host361 = 293167788461719505832960000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host361 tags6).trans Erdos23Certificate90H8Core.number361_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host361 = -214527997256737400784765955229184000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host361 tags6).trans Erdos23Certificate90H8Core.number361_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host361 = 321490160265542850458808524651520000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host361 tags6).trans Erdos23Certificate90H8Core.number361_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host361 = -18597774993235189678080000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host361 tags6).trans Erdos23Certificate90H8Core.number361_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host361 = -131385889707521141468160000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host361 tags6).trans Erdos23Certificate90H8Core.number361_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host361 = -50259293293915626117120000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host361 tags6).trans Erdos23Certificate90H8Core.number361_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host361 = -417373369360740358863004340614840320 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host361 Erdos23Certificate90H8Core.tags361_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host361 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number361_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host361 = -155304789826349218280798567199744000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host361 Erdos23Certificate90H8Core.tags361_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host361 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number361_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host361 = 87014723181293166493293398074982400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host361 Erdos23Certificate90H8Core.tags361_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host361 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number361_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host361 = -158394061036838768280469928957399040 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host361 Erdos23Certificate90H8Core.tags361_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host361 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number361_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host361 = 164767067320219950575118818696663040 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host361 Erdos23Certificate90H8Core.tags361_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host361 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number361_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host361 = 186443982633351740436126252486144000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host361 Erdos23Certificate90H8Core.tags361_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host361 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number361_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host361 = 718054785937814143555006425581690880 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host361 Erdos23Certificate90H8Core.tags361_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host361 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number361_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host361 = -399156212143106759254178594761850880 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host361 Erdos23Certificate90H8Core.tags361_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host361 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number361_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host361 = 243277590727845566908411552576358400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host361 Erdos23Certificate90H8Core.tags361_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host361 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number361_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host361 = -152850700649125822762481521074739200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host361 Erdos23Certificate90H8Core.tags361_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host361 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number361_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host361 = 456907028592301088816380080114892800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host361 Erdos23Certificate90H8Core.tags361_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host361 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number361_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host361 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host361 = -1806463802204948041203579454504627200 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost361
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host361 = -262484916840848579733310160133120 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host361).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked362 : score (matrix 8 0x20825b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host362 = matrix 8 0x20825b3 :=
    Erdos23Certificate90H8.padded_eq 0x20825b3 Erdos23Certificate90H8Core.padding362 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host362 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host362 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags362_2, Erdos23Certificate90H8Core.tagOK362_2, Erdos23Certificate90H8Core.tagLabel362_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host362 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags362_3, Erdos23Certificate90H8Core.tagOK362_3, Erdos23Certificate90H8Core.tagLabel362_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host362 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags362_4, Erdos23Certificate90H8Core.tagOK362_4, Erdos23Certificate90H8Core.tagLabel362_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host362 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags362_5, Erdos23Certificate90H8Core.tagOK362_5, Erdos23Certificate90H8Core.tagLabel362_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host362 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags362_6, Erdos23Certificate90H8Core.tagOK362_6, Erdos23Certificate90H8Core.tagLabel362_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host362 = -499901485097371582697472000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host362 tags4 tags5).trans Erdos23Certificate90H8Core.number362_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host362 = 30216131140457687040000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host362 Erdos23Certificate90H8Core.tags362_5 Erdos23Certificate90H8Core.tagOK362_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host362 tags5).trans (hs.trans Erdos23Certificate90H8Core.number362_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host362 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host362 tags6).trans Erdos23Certificate90H8Core.number362_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host362 = 186398413210775366092800000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host362 tags6).trans Erdos23Certificate90H8Core.number362_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host362 = 379928000821472044004618619660288000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host362 tags6).trans Erdos23Certificate90H8Core.number362_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host362 = 232505273819491625465408976740352000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host362 tags6).trans Erdos23Certificate90H8Core.number362_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host362 = -157523269669080278261760000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host362 tags6).trans Erdos23Certificate90H8Core.number362_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host362 = -405981224208126579640320000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host362 tags6).trans Erdos23Certificate90H8Core.number362_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host362 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host362 tags6).trans Erdos23Certificate90H8Core.number362_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host362 = -193411865338465529957883867724492800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host362 Erdos23Certificate90H8Core.tags362_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host362 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number362_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host362 = 304201226555483503392483646412759040 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host362 Erdos23Certificate90H8Core.tags362_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host362 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number362_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host362 = 58761648076393448307495326298931200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host362 Erdos23Certificate90H8Core.tags362_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host362 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number362_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host362 = -223257943169455666261179391228846080 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host362 Erdos23Certificate90H8Core.tags362_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host362 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number362_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host362 = -343980436742170513790992658604195840 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host362 Erdos23Certificate90H8Core.tags362_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host362 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number362_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host362 = 86479422274401176540352570277478400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host362 Erdos23Certificate90H8Core.tags362_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host362 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number362_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host362 = 633605611305319840275199625684459520 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host362 Erdos23Certificate90H8Core.tags362_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host362 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number362_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host362 = 1290019995956365820209071998936432640 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host362 Erdos23Certificate90H8Core.tags362_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host362 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number362_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host362 = 80681780256377164492201959269068800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host362 Erdos23Certificate90H8Core.tags362_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host362 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number362_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host362 = -520194514903293977435610143618457600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host362 Erdos23Certificate90H8Core.tags362_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host362 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number362_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host362 = -96004686971212598765752371412992000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host362 Erdos23Certificate90H8Core.tags362_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host362 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number362_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host362 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host362 = -842805069847906176289729584453196800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost362
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host362 = -262992530545227281067293762411520 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host362).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked363 : score (matrix 8 0x40825b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host363 = matrix 8 0x40825b3 :=
    Erdos23Certificate90H8.padded_eq 0x40825b3 Erdos23Certificate90H8Core.padding363 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host363 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host363 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags363_2, Erdos23Certificate90H8Core.tagOK363_2, Erdos23Certificate90H8Core.tagLabel363_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host363 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags363_3, Erdos23Certificate90H8Core.tagOK363_3, Erdos23Certificate90H8Core.tagLabel363_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host363 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags363_4, Erdos23Certificate90H8Core.tagOK363_4, Erdos23Certificate90H8Core.tagLabel363_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host363 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags363_5, Erdos23Certificate90H8Core.tagOK363_5, Erdos23Certificate90H8Core.tagLabel363_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host363 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags363_6, Erdos23Certificate90H8Core.tagOK363_6, Erdos23Certificate90H8Core.tagLabel363_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host363 = -355821897870690980585472000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host363 tags4 tags5).trans Erdos23Certificate90H8Core.number363_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host363 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host363 Erdos23Certificate90H8Core.tags363_5 Erdos23Certificate90H8Core.tagOK363_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host363 tags5).trans (hs.trans Erdos23Certificate90H8Core.number363_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host363 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host363 tags6).trans Erdos23Certificate90H8Core.number363_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host363 = 509689462240534626230547092318208000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host363 tags6).trans Erdos23Certificate90H8Core.number363_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host363 = -172115638543683288085011562828800000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host363 tags6).trans Erdos23Certificate90H8Core.number363_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host363 = 246982075329197833134073238771712000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host363 tags6).trans Erdos23Certificate90H8Core.number363_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host363 = 1009364020249297423011840000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host363 tags6).trans Erdos23Certificate90H8Core.number363_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host363 = 5275337010462701772226560000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host363 tags6).trans Erdos23Certificate90H8Core.number363_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host363 = -66708750292141253345280000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host363 tags6).trans Erdos23Certificate90H8Core.number363_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host363 = -1973393117768520770569869719084359680 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host363 Erdos23Certificate90H8Core.tags363_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host363 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number363_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host363 = 1212948495461736803922471913499136000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host363 Erdos23Certificate90H8Core.tags363_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host363 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number363_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host363 = 142369035796638712794936081973248000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host363 Erdos23Certificate90H8Core.tags363_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host363 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number363_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host363 = -374499947586474841165843102476779520 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host363 Erdos23Certificate90H8Core.tags363_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host363 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number363_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host363 = 112914264116074952898844854766878720 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host363 Erdos23Certificate90H8Core.tags363_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host363 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number363_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host363 = 237100221190204807845157905849753600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host363 Erdos23Certificate90H8Core.tags363_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host363 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number363_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host363 = 136722348851287128507704764560384000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host363 Erdos23Certificate90H8Core.tags363_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host363 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number363_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host363 = -1908258992799143856814684570950696960 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host363 Erdos23Certificate90H8Core.tags363_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host363 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number363_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host363 = -292169315134551655524610458107289600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host363 Erdos23Certificate90H8Core.tags363_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host363 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number363_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host363 = -266583758678367747581666508729753600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host363 Erdos23Certificate90H8Core.tags363_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host363 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number363_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host363 = -106836652476253197142036435736985600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host363 Erdos23Certificate90H8Core.tags363_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host363 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number363_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host363 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host363 = -3367302258741183848718174790472716800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost363
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host363 = -263396193337378960513296648061440 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host363).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked364 : score (matrix 8 0x80825b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host364 = matrix 8 0x80825b3 :=
    Erdos23Certificate90H8.padded_eq 0x80825b3 Erdos23Certificate90H8Core.padding364 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host364 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host364 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags364_2, Erdos23Certificate90H8Core.tagOK364_2, Erdos23Certificate90H8Core.tagLabel364_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host364 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags364_3, Erdos23Certificate90H8Core.tagOK364_3, Erdos23Certificate90H8Core.tagLabel364_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host364 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags364_4, Erdos23Certificate90H8Core.tagOK364_4, Erdos23Certificate90H8Core.tagLabel364_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host364 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags364_5, Erdos23Certificate90H8Core.tagOK364_5, Erdos23Certificate90H8Core.tagLabel364_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host364 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags364_6, Erdos23Certificate90H8Core.tagOK364_6, Erdos23Certificate90H8Core.tagLabel364_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host364 = -1776388394654531599721472000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host364 tags4 tags5).trans Erdos23Certificate90H8Core.number364_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host364 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host364 Erdos23Certificate90H8Core.tags364_5 Erdos23Certificate90H8Core.tagOK364_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host364 tags5).trans (hs.trans Erdos23Certificate90H8Core.number364_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host364 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host364 tags6).trans Erdos23Certificate90H8Core.number364_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host364 = 4875040776479569072677401536512000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host364 tags6).trans Erdos23Certificate90H8Core.number364_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host364 = -12573372399683332382628069565440000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host364 tags6).trans Erdos23Certificate90H8Core.number364_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host364 = 560870197205016736235216131610112000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host364 tags6).trans Erdos23Certificate90H8Core.number364_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host364 = 549098892415635656667952074651648000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host364 tags6).trans Erdos23Certificate90H8Core.number364_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host364 = 3338578310093430041594880000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host364 tags6).trans Erdos23Certificate90H8Core.number364_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host364 = -16677187573035313336320000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host364 tags6).trans Erdos23Certificate90H8Core.number364_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host364 = -577025427215244353646802834751569920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host364 Erdos23Certificate90H8Core.tags364_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host364 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number364_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host364 = 432572244171958612062871172545351680 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host364 Erdos23Certificate90H8Core.tags364_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host364 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number364_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host364 = 59333841744158049573880861374873600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host364 Erdos23Certificate90H8Core.tags364_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host364 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number364_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host364 = 37960255969684997203320188586946560 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host364 Erdos23Certificate90H8Core.tags364_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host364 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number364_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host364 = -24145428020279239842124599332659200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host364 Erdos23Certificate90H8Core.tags364_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host364 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number364_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host364 = 82285697068644117252673393431091200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host364 Erdos23Certificate90H8Core.tags364_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host364 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number364_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host364 = -261306949716649093410361424112906240 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host364 Erdos23Certificate90H8Core.tags364_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host364 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number364_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host364 = -284793971729612172782710522044579840 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host364 Erdos23Certificate90H8Core.tags364_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host364 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number364_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host364 = -40818055785259921293679032240706560 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host364 Erdos23Certificate90H8Core.tags364_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host364 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number364_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host364 = -90437887356816260034063616215859200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host364 Erdos23Certificate90H8Core.tags364_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host364 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number364_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host364 = 61945048101025446824077392170188800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host364 Erdos23Certificate90H8Core.tags364_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host364 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number364_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host364 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host364 = -2043616157666324298975074654758060800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost364
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host364 = -263304571402358937688137115057920 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host364).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
