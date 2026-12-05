import DegreeFourStarShape11Selected0
import DegreeFourStarShape11Selected1
import DegreeFourStarShape11Selected2
import DegreeFourStarShape11Selected3
import DegreeFourStarShape11Selected4
import DegreeFourStarShape11Selected5
import DegreeFourStarShape11Selected6
import DegreeFourStarShape11Selected7
import DegreeFourStarShape11Selected8
import DegreeFourStarShape11Selected9
import DegreeFourStarShape11Selected10
import DegreeFourStarShape11Selected11
import DegreeFourStarShape11Selected12
import DegreeFourStarShape11Selected13
import DegreeFourStarShape11Selected14
import DegreeFourStarShape11Selected15
import DegreeFourStarShape11Selected16
import DegreeFourStarShape11Selected17
import DegreeFourStarShape11Selected18
import DegreeFourStarShape11Selected19
import DegreeFourStarShape11Selected20
import DegreeFourStarShape11Selected21
import DegreeFourStarShape11Selected22
import DegreeFourStarShape11Selected23
import DegreeFourStarShape11Selected24
import DegreeFourStarShape11Selected25
import DegreeFourStarShape11Selected26
import DegreeFourStarShape11Selected27
import DegreeFourStarShape11Selected28
import DegreeFourStarShape11Selected29
import DegreeFourStarShape11Selected30

namespace DegreeFourStarShape11
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem impossible {A : AdjMatrix 25} {v : Fin 25} (facts : StarFacts interval A v) : False := by
  apply impossible_of_allScores facts
  intro i hi
  have top : i < 61 := hi
  by_cases h30 : i < 30
  · by_cases h15 : i < 15
    · by_cases h7 : i < 7
      · by_cases h3 : i < 3
        · by_cases h1 : i < 1
          · have hindex : i = 0 := by omega
            subst i
            exact selected0
          · by_cases h2 : i < 2
            · have hindex : i = 1 := by omega
              subst i
              exact selected1
            · have hindex : i = 2 := by omega
              subst i
              exact selected2
        · by_cases h5 : i < 5
          · by_cases h4 : i < 4
            · have hindex : i = 3 := by omega
              subst i
              exact selected3
            · have hindex : i = 4 := by omega
              subst i
              exact selected4
          · by_cases h6 : i < 6
            · have hindex : i = 5 := by omega
              subst i
              exact selected5
            · have hindex : i = 6 := by omega
              subst i
              exact selected6
      · by_cases h11 : i < 11
        · by_cases h9 : i < 9
          · by_cases h8 : i < 8
            · have hindex : i = 7 := by omega
              subst i
              exact selected7
            · have hindex : i = 8 := by omega
              subst i
              exact selected8
          · by_cases h10 : i < 10
            · have hindex : i = 9 := by omega
              subst i
              exact selected9
            · have hindex : i = 10 := by omega
              subst i
              exact selected10
        · by_cases h13 : i < 13
          · by_cases h12 : i < 12
            · have hindex : i = 11 := by omega
              subst i
              exact selected11
            · have hindex : i = 12 := by omega
              subst i
              exact selected12
          · by_cases h14 : i < 14
            · have hindex : i = 13 := by omega
              subst i
              exact selected13
            · have hindex : i = 14 := by omega
              subst i
              exact selected14
    · by_cases h22 : i < 22
      · by_cases h18 : i < 18
        · by_cases h16 : i < 16
          · have hindex : i = 15 := by omega
            subst i
            exact selected15
          · by_cases h17 : i < 17
            · have hindex : i = 16 := by omega
              subst i
              exact selected16
            · have hindex : i = 17 := by omega
              subst i
              exact selected17
        · by_cases h20 : i < 20
          · by_cases h19 : i < 19
            · have hindex : i = 18 := by omega
              subst i
              exact selected18
            · have hindex : i = 19 := by omega
              subst i
              exact selected19
          · by_cases h21 : i < 21
            · have hindex : i = 20 := by omega
              subst i
              exact selected20
            · have hindex : i = 21 := by omega
              subst i
              exact selected21
      · by_cases h26 : i < 26
        · by_cases h24 : i < 24
          · by_cases h23 : i < 23
            · have hindex : i = 22 := by omega
              subst i
              exact selected22
            · have hindex : i = 23 := by omega
              subst i
              exact selected23
          · by_cases h25 : i < 25
            · have hindex : i = 24 := by omega
              subst i
              exact selected24
            · have hindex : i = 25 := by omega
              subst i
              exact selected25
        · by_cases h28 : i < 28
          · by_cases h27 : i < 27
            · have hindex : i = 26 := by omega
              subst i
              exact selected26
            · have hindex : i = 27 := by omega
              subst i
              exact selected27
          · by_cases h29 : i < 29
            · have hindex : i = 28 := by omega
              subst i
              exact selected28
            · have hindex : i = 29 := by omega
              subst i
              exact selected29
  · by_cases h45 : i < 45
    · by_cases h37 : i < 37
      · by_cases h33 : i < 33
        · by_cases h31 : i < 31
          · have hindex : i = 30 := by omega
            subst i
            exact selected30
          · by_cases h32 : i < 32
            · have hindex : i = 31 := by omega
              subst i
              exact selected31
            · have hindex : i = 32 := by omega
              subst i
              exact selected32
        · by_cases h35 : i < 35
          · by_cases h34 : i < 34
            · have hindex : i = 33 := by omega
              subst i
              exact selected33
            · have hindex : i = 34 := by omega
              subst i
              exact selected34
          · by_cases h36 : i < 36
            · have hindex : i = 35 := by omega
              subst i
              exact selected35
            · have hindex : i = 36 := by omega
              subst i
              exact selected36
      · by_cases h41 : i < 41
        · by_cases h39 : i < 39
          · by_cases h38 : i < 38
            · have hindex : i = 37 := by omega
              subst i
              exact selected37
            · have hindex : i = 38 := by omega
              subst i
              exact selected38
          · by_cases h40 : i < 40
            · have hindex : i = 39 := by omega
              subst i
              exact selected39
            · have hindex : i = 40 := by omega
              subst i
              exact selected40
        · by_cases h43 : i < 43
          · by_cases h42 : i < 42
            · have hindex : i = 41 := by omega
              subst i
              exact selected41
            · have hindex : i = 42 := by omega
              subst i
              exact selected42
          · by_cases h44 : i < 44
            · have hindex : i = 43 := by omega
              subst i
              exact selected43
            · have hindex : i = 44 := by omega
              subst i
              exact selected44
    · by_cases h53 : i < 53
      · by_cases h49 : i < 49
        · by_cases h47 : i < 47
          · by_cases h46 : i < 46
            · have hindex : i = 45 := by omega
              subst i
              exact selected45
            · have hindex : i = 46 := by omega
              subst i
              exact selected46
          · by_cases h48 : i < 48
            · have hindex : i = 47 := by omega
              subst i
              exact selected47
            · have hindex : i = 48 := by omega
              subst i
              exact selected48
        · by_cases h51 : i < 51
          · by_cases h50 : i < 50
            · have hindex : i = 49 := by omega
              subst i
              exact selected49
            · have hindex : i = 50 := by omega
              subst i
              exact selected50
          · by_cases h52 : i < 52
            · have hindex : i = 51 := by omega
              subst i
              exact selected51
            · have hindex : i = 52 := by omega
              subst i
              exact selected52
      · by_cases h57 : i < 57
        · by_cases h55 : i < 55
          · by_cases h54 : i < 54
            · have hindex : i = 53 := by omega
              subst i
              exact selected53
            · have hindex : i = 54 := by omega
              subst i
              exact selected54
          · by_cases h56 : i < 56
            · have hindex : i = 55 := by omega
              subst i
              exact selected55
            · have hindex : i = 56 := by omega
              subst i
              exact selected56
        · by_cases h59 : i < 59
          · by_cases h58 : i < 58
            · have hindex : i = 57 := by omega
              subst i
              exact selected57
            · have hindex : i = 58 := by omega
              subst i
              exact selected58
          · by_cases h60 : i < 60
            · have hindex : i = 59 := by omega
              subst i
              exact selected59
            · have hindex : i = 60 := by omega
              subst i
              exact selected60

#print axioms impossible

end DegreeFourStarShape11
