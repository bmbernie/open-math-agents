import TriangleFreeTenCoverageLayer9
import DegreeFourStarHostWindow0
import DegreeFourStarHostWindow1
import DegreeFourStarHostWindow2
import DegreeFourStarHostWindow3
import DegreeFourStarHostWindow4
import DegreeFourStarHostWindow5
import DegreeFourStarHostWindow6
import DegreeFourStarHostWindow7
import DegreeFourStarHostWindow8
import DegreeFourStarHostWindow9
import DegreeFourStarHostWindow10
import DegreeFourStarHostWindow11
import DegreeFourStarHostWindow12
import DegreeFourStarHostWindow13
import DegreeFourStarHostWindow14
import DegreeFourStarHostWindow15
import DegreeFourStarHostWindow16
import DegreeFourStarHostWindow17
import DegreeFourStarHostWindow18
import DegreeFourStarHostWindow19
import DegreeFourStarHostWindow20
import DegreeFourStarHostWindow21
import DegreeFourStarHostWindow22
import DegreeFourStarHostWindow23
import DegreeFourStarHostWindow24
import DegreeFourStarHostWindow25
import DegreeFourStarHostWindow26
import DegreeFourStarHostWindow27
import DegreeFourStarHostWindow28
import DegreeFourStarHostWindow29
import DegreeFourStarHostWindow30
import DegreeFourStarHostWindow31
import DegreeFourStarHostWindow32
import DegreeFourStarHostWindow33
import DegreeFourStarHostWindow34
import DegreeFourStarHostWindow35
import DegreeFourStarHostWindow36
import DegreeFourStarHostWindow37
import DegreeFourStarHostWindow38
import DegreeFourStarHostWindow39
import DegreeFourStarHostWindow40
import DegreeFourStarHostWindow41
import DegreeFourStarHostWindow42
import DegreeFourStarHostWindow43
import DegreeFourStarHostWindow44
import DegreeFourStarHostWindow45
import DegreeFourStarHostWindow46
import DegreeFourStarHostWindow47
import DegreeFourStarHostWindow48
import DegreeFourStarHostWindow49
import DegreeFourStarHostWindow50
import DegreeFourStarHostWindow51
import DegreeFourStarHostWindow52
import DegreeFourStarHostWindow53
import DegreeFourStarHostWindow54
import DegreeFourStarHostWindow55
import DegreeFourStarHostWindow56
import DegreeFourStarHostWindow57
import DegreeFourStarHostWindow58
import DegreeFourStarHostWindow59
import DegreeFourStarHostWindow60
import DegreeFourStarHostWindow61
import DegreeFourStarHostWindow62
import DegreeFourStarHostWindow63
import DegreeFourStarHostWindow64
import DegreeFourStarHostWindow65
import DegreeFourStarHostWindow66
import DegreeFourStarHostWindow67

namespace DegreeFourStarHostCoverage
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage TriangleFreeTenCoverage

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem coveredDegreeFourStars9 : CoversEligible 9 (by decide) degreeFourStars9.maskArray.toList := by
  apply coversEligible_of_relabel (by decide) covered9
  intro w hw root hr
  obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.1 hw)
  let i : Fin masks9.maskArray.size := ⟨j, hj⟩
  have top : i.val < 1897 := by simpa only [i, GraphWordTable.size_maskArray, show masks9.count = 1897 from rfl] using hj
  by_cases h34 : i.val < 952
  · by_cases h17 : i.val < 476
    · by_cases h8 : i.val < 224
      · by_cases h4 : i.val < 112
        · by_cases h2 : i.val < 56
          · by_cases h1 : i.val < 28
            · exact window0 i (by omega) root hr
            · exact window1 i (by omega) root hr
          · by_cases h3 : i.val < 84
            · exact window2 i (by omega) root hr
            · exact window3 i (by omega) root hr
        · by_cases h6 : i.val < 168
          · by_cases h5 : i.val < 140
            · exact window4 i (by omega) root hr
            · exact window5 i (by omega) root hr
          · by_cases h7 : i.val < 196
            · exact window6 i (by omega) root hr
            · exact window7 i (by omega) root hr
      · by_cases h12 : i.val < 336
        · by_cases h10 : i.val < 280
          · by_cases h9 : i.val < 252
            · exact window8 i (by omega) root hr
            · exact window9 i (by omega) root hr
          · by_cases h11 : i.val < 308
            · exact window10 i (by omega) root hr
            · exact window11 i (by omega) root hr
        · by_cases h14 : i.val < 392
          · by_cases h13 : i.val < 364
            · exact window12 i (by omega) root hr
            · exact window13 i (by omega) root hr
          · by_cases h15 : i.val < 420
            · exact window14 i (by omega) root hr
            · by_cases h16 : i.val < 448
              · exact window15 i (by omega) root hr
              · exact window16 i (by omega) root hr
    · by_cases h25 : i.val < 700
      · by_cases h21 : i.val < 588
        · by_cases h19 : i.val < 532
          · by_cases h18 : i.val < 504
            · exact window17 i (by omega) root hr
            · exact window18 i (by omega) root hr
          · by_cases h20 : i.val < 560
            · exact window19 i (by omega) root hr
            · exact window20 i (by omega) root hr
        · by_cases h23 : i.val < 644
          · by_cases h22 : i.val < 616
            · exact window21 i (by omega) root hr
            · exact window22 i (by omega) root hr
          · by_cases h24 : i.val < 672
            · exact window23 i (by omega) root hr
            · exact window24 i (by omega) root hr
      · by_cases h29 : i.val < 812
        · by_cases h27 : i.val < 756
          · by_cases h26 : i.val < 728
            · exact window25 i (by omega) root hr
            · exact window26 i (by omega) root hr
          · by_cases h28 : i.val < 784
            · exact window27 i (by omega) root hr
            · exact window28 i (by omega) root hr
        · by_cases h31 : i.val < 868
          · by_cases h30 : i.val < 840
            · exact window29 i (by omega) root hr
            · exact window30 i (by omega) root hr
          · by_cases h32 : i.val < 896
            · exact window31 i (by omega) root hr
            · by_cases h33 : i.val < 924
              · exact window32 i (by omega) root hr
              · exact window33 i (by omega) root hr
  · by_cases h51 : i.val < 1428
    · by_cases h42 : i.val < 1176
      · by_cases h38 : i.val < 1064
        · by_cases h36 : i.val < 1008
          · by_cases h35 : i.val < 980
            · exact window34 i (by omega) root hr
            · exact window35 i (by omega) root hr
          · by_cases h37 : i.val < 1036
            · exact window36 i (by omega) root hr
            · exact window37 i (by omega) root hr
        · by_cases h40 : i.val < 1120
          · by_cases h39 : i.val < 1092
            · exact window38 i (by omega) root hr
            · exact window39 i (by omega) root hr
          · by_cases h41 : i.val < 1148
            · exact window40 i (by omega) root hr
            · exact window41 i (by omega) root hr
      · by_cases h46 : i.val < 1288
        · by_cases h44 : i.val < 1232
          · by_cases h43 : i.val < 1204
            · exact window42 i (by omega) root hr
            · exact window43 i (by omega) root hr
          · by_cases h45 : i.val < 1260
            · exact window44 i (by omega) root hr
            · exact window45 i (by omega) root hr
        · by_cases h48 : i.val < 1344
          · by_cases h47 : i.val < 1316
            · exact window46 i (by omega) root hr
            · exact window47 i (by omega) root hr
          · by_cases h49 : i.val < 1372
            · exact window48 i (by omega) root hr
            · by_cases h50 : i.val < 1400
              · exact window49 i (by omega) root hr
              · exact window50 i (by omega) root hr
    · by_cases h59 : i.val < 1652
      · by_cases h55 : i.val < 1540
        · by_cases h53 : i.val < 1484
          · by_cases h52 : i.val < 1456
            · exact window51 i (by omega) root hr
            · exact window52 i (by omega) root hr
          · by_cases h54 : i.val < 1512
            · exact window53 i (by omega) root hr
            · exact window54 i (by omega) root hr
        · by_cases h57 : i.val < 1596
          · by_cases h56 : i.val < 1568
            · exact window55 i (by omega) root hr
            · exact window56 i (by omega) root hr
          · by_cases h58 : i.val < 1624
            · exact window57 i (by omega) root hr
            · exact window58 i (by omega) root hr
      · by_cases h63 : i.val < 1764
        · by_cases h61 : i.val < 1708
          · by_cases h60 : i.val < 1680
            · exact window59 i (by omega) root hr
            · exact window60 i (by omega) root hr
          · by_cases h62 : i.val < 1736
            · exact window61 i (by omega) root hr
            · exact window62 i (by omega) root hr
        · by_cases h65 : i.val < 1820
          · by_cases h64 : i.val < 1792
            · exact window63 i (by omega) root hr
            · exact window64 i (by omega) root hr
          · by_cases h66 : i.val < 1848
            · exact window65 i (by omega) root hr
            · by_cases h67 : i.val < 1876
              · exact window66 i (by omega) root hr
              · exact window67 i (by omega) root hr

end DegreeFourStarHostCoverage
