import Erdos23Certificate112To116Data

namespace Erdos23Certificate112To116
open Erdos23Enumeration
set_option maxRecDepth 10000

private def table7 : Array (Array ℤ) := #[
  #[151390806610977083220, -589898199992194483278, 142183405370243898612, -169404685337995428510, 142183405370243898612, -169404685337995428510, -35144332198316687808, -72725377068887753994, 0, 0, -258601105594429207260, 0, 1162144904201446157622, -328655648076703849230, 136564456109659677414, 0, 0, 0, 0, 0, -258601105594429207260, 0, 136564456109659677414, 0, 0, 0, 0, 0, 0, 0, 356324264094785702982, 0],
  #[-589898199992194483278, 2648172668398611587961, -632050031394132385314, 709682536872010836582, -632050031394132385314, 709682536872010836582, 106341978692041648710, 171478491043769911764, 0, 0, 1031727246958240187397, 0, -5077024317002568967176, 1567548704187345177228, -548723756983266194568, 0, 0, 0, 0, 0, 1031727246958240187397, 0, -548723756983266194568, 0, 0, 0, 0, 0, 0, 0, -1388864773850344663887, 0],
  #[142183405370243898612, -632050031394132385314, 947973293601798725604, -474194071789707566976, -583689227341350502092, 172585204662343648224, -56682627980422056816, -41525771449106976906, 0, 0, 87574471745222638302, 0, 1208712299412817463796, -356693643578886615120, 292506862899020594580, 0, 0, 0, 0, 0, -716541303062420190978, 0, -96393229159159350180, 0, 0, 0, 0, 0, 0, 0, 375810478819843195716, 0],
  #[-169404685337995428510, 709682536872010836582, -474194071789707566976, 393893360272376333859, 172585204662343648224, 63889365775797152409, 21713572224632606010, 29631583188697266588, 0, 0, -8990343859563637851, 0, -1403909042649037056972, 460815997608947784762, -279199884828575546556, 0, 0, 0, 0, 0, 431066710246936226379, 0, -75961704340500967716, 0, 0, 0, 0, 0, 0, 0, -318369369013282759284, 0],
  #[142183405370243898612, -632050031394132385314, -583689227341350502092, 172585204662343648224, 947973293601798725604, -474194071789707566976, -56682627980422056816, -41525771449106976906, 0, 0, -716541303062420190978, 0, 1208712299412817463796, -356693643578886615120, -96393229159159350180, 0, 0, 0, 0, 0, 87574471745222638302, 0, 292506862899020594580, 0, 0, 0, 0, 0, 0, 0, 375810478819843195716, 0],
  #[-169404685337995428510, 709682536872010836582, 172585204662343648224, 63889365775797152409, -474194071789707566976, 393893360272376333859, 21713572224632606010, 29631583188697266588, 0, 0, 431066710246936226379, 0, -1403909042649037056972, 460815997608947784762, -75961704340500967716, 0, 0, 0, 0, 0, -8990343859563637851, 0, -279199884828575546556, 0, 0, 0, 0, 0, 0, 0, -318369369013282759284, 0],
  #[-35144332198316687808, 106341978692041648710, -56682627980422056816, 21713572224632606010, -56682627980422056816, 21713572224632606010, 46723168299911004720, 9551196660024978798, 0, 0, 112988793548279773908, 0, -232278508127113610694, 46093666865755678470, 6049531861403047458, 0, 0, 0, 0, 0, 112988793548279773908, 0, 6049531861403047458, 0, 0, 0, 0, 0, 0, 0, -105722289354307160178, 0],
  #[-72725377068887753994, 171478491043769911764, -41525771449106976906, 29631583188697266588, -41525771449106976906, 29631583188697266588, 9551196660024978798, 152697678197034458250, 0, 0, 179731237253221601346, 0, -324404775633784254108, -6298674658837632162, -66981497945172235656, 0, 0, 0, 0, 0, 179731237253221601346, 0, -66981497945172235656, 0, 0, 0, 0, 0, 0, 0, -286340295581237820594, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[-258601105594429207260, 1031727246958240187397, 87574471745222638302, -8990343859563637851, -716541303062420190978, 431066710246936226379, 112988793548279773908, 179731237253221601346, 0, 0, 976878125721884994426, 0, -1974707180311115876892, 460066853348868164406, -26178901116169375014, 0, 0, 0, 0, 0, 361616674659042928524, 0, -286668115989755495730, 0, 0, 0, 0, 0, 0, 0, -795956673012107986239, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[1162144904201446157622, -5077024317002568967176, 1208712299412817463796, -1403909042649037056972, 1208712299412817463796, -1403909042649037056972, -232278508127113610694, -324404775633784254108, 0, 0, -1974707180311115876892, 0, 9833375919370135043058, -3017899049388596500932, 1071502727489492356674, 0, 0, 0, 0, 0, -1974707180311115876892, 0, 1071502727489492356674, 0, 0, 0, 0, 0, 0, 0, 2651996022413219147232, 0],
  #[-328655648076703849230, 1567548704187345177228, -356693643578886615120, 460815997608947784762, -356693643578886615120, 460815997608947784762, 46093666865755678470, -6298674658837632162, 0, 0, 460066853348868164406, 0, -3017899049388596500932, 1047120962482692029394, -332364280979034214932, 0, 0, 0, 0, 0, 460066853348868164406, 0, -332364280979034214932, 0, 0, 0, 0, 0, 0, 0, -643204265102954350320, 0],
  #[136564456109659677414, -548723756983266194568, 292506862899020594580, -279199884828575546556, -96393229159159350180, -75961704340500967716, 6049531861403047458, -66981497945172235656, 0, 0, -26178901116169375014, 0, 1071502727489492356674, -332364280979034214932, 232788241470803873610, 0, 0, 0, 0, 0, -286668115989755495730, 0, 97057297746933523482, 0, 0, 0, 0, 0, 0, 0, 280316941398885532848, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[-258601105594429207260, 1031727246958240187397, -716541303062420190978, 431066710246936226379, 87574471745222638302, -8990343859563637851, 112988793548279773908, 179731237253221601346, 0, 0, 361616674659042928524, 0, -1974707180311115876892, 460066853348868164406, -286668115989755495730, 0, 0, 0, 0, 0, 976878125721884994426, 0, -26178901116169375014, 0, 0, 0, 0, 0, 0, 0, -795956673012107986239, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[136564456109659677414, -548723756983266194568, -96393229159159350180, -75961704340500967716, 292506862899020594580, -279199884828575546556, 6049531861403047458, -66981497945172235656, 0, 0, -286668115989755495730, 0, 1071502727489492356674, -332364280979034214932, 97057297746933523482, 0, 0, 0, 0, 0, -26178901116169375014, 0, 232788241470803873610, 0, 0, 0, 0, 0, 0, 0, 280316941398885532848, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[356324264094785702982, -1388864773850344663887, 375810478819843195716, -318369369013282759284, 375810478819843195716, -318369369013282759284, -105722289354307160178, -286340295581237820594, 0, 0, -795956673012107986239, 0, 2651996022413219147232, -643204265102954350320, 280316941398885532848, 0, 0, 0, 0, 0, -795956673012107986239, 0, 280316941398885532848, 0, 0, 0, 0, 0, 0, 0, 1069766062148012692617, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
]

def coeff7 (a b : Fin 32) : ℤ := (table7[a.val]?.getD #[])[b.val]?.getD 0

set_option maxHeartbeats 0 in
private theorem row7_0 : ∀ b : Fin 32, coeff7 0 b = gramCoefficient tables7 0 b := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem row7_1 : ∀ b : Fin 32, coeff7 1 b = gramCoefficient tables7 1 b := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem row7_2 : ∀ b : Fin 32, coeff7 2 b = gramCoefficient tables7 2 b := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem row7_3 : ∀ b : Fin 32, coeff7 3 b = gramCoefficient tables7 3 b := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem row7_4 : ∀ b : Fin 32, coeff7 4 b = gramCoefficient tables7 4 b := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem row7_5 : ∀ b : Fin 32, coeff7 5 b = gramCoefficient tables7 5 b := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem row7_6 : ∀ b : Fin 32, coeff7 6 b = gramCoefficient tables7 6 b := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem row7_7 : ∀ b : Fin 32, coeff7 7 b = gramCoefficient tables7 7 b := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem row7_8 : ∀ b : Fin 32, coeff7 8 b = gramCoefficient tables7 8 b := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem row7_9 : ∀ b : Fin 32, coeff7 9 b = gramCoefficient tables7 9 b := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem row7_10 : ∀ b : Fin 32, coeff7 10 b = gramCoefficient tables7 10 b := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem row7_11 : ∀ b : Fin 32, coeff7 11 b = gramCoefficient tables7 11 b := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem row7_12 : ∀ b : Fin 32, coeff7 12 b = gramCoefficient tables7 12 b := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem row7_13 : ∀ b : Fin 32, coeff7 13 b = gramCoefficient tables7 13 b := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem row7_14 : ∀ b : Fin 32, coeff7 14 b = gramCoefficient tables7 14 b := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem row7_15 : ∀ b : Fin 32, coeff7 15 b = gramCoefficient tables7 15 b := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem row7_16 : ∀ b : Fin 32, coeff7 16 b = gramCoefficient tables7 16 b := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem row7_17 : ∀ b : Fin 32, coeff7 17 b = gramCoefficient tables7 17 b := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem row7_18 : ∀ b : Fin 32, coeff7 18 b = gramCoefficient tables7 18 b := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem row7_19 : ∀ b : Fin 32, coeff7 19 b = gramCoefficient tables7 19 b := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem row7_20 : ∀ b : Fin 32, coeff7 20 b = gramCoefficient tables7 20 b := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem row7_21 : ∀ b : Fin 32, coeff7 21 b = gramCoefficient tables7 21 b := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem row7_22 : ∀ b : Fin 32, coeff7 22 b = gramCoefficient tables7 22 b := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem row7_23 : ∀ b : Fin 32, coeff7 23 b = gramCoefficient tables7 23 b := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem row7_24 : ∀ b : Fin 32, coeff7 24 b = gramCoefficient tables7 24 b := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem row7_25 : ∀ b : Fin 32, coeff7 25 b = gramCoefficient tables7 25 b := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem row7_26 : ∀ b : Fin 32, coeff7 26 b = gramCoefficient tables7 26 b := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem row7_27 : ∀ b : Fin 32, coeff7 27 b = gramCoefficient tables7 27 b := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem row7_28 : ∀ b : Fin 32, coeff7 28 b = gramCoefficient tables7 28 b := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem row7_29 : ∀ b : Fin 32, coeff7 29 b = gramCoefficient tables7 29 b := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem row7_30 : ∀ b : Fin 32, coeff7 30 b = gramCoefficient tables7 30 b := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem row7_31 : ∀ b : Fin 32, coeff7 31 b = gramCoefficient tables7 31 b := by
  decide +kernel

theorem coeff7_eq : coeff7 = gramCoefficient tables7 := by
  funext a b
  fin_cases a
  · exact row7_0 b
  · exact row7_1 b
  · exact row7_2 b
  · exact row7_3 b
  · exact row7_4 b
  · exact row7_5 b
  · exact row7_6 b
  · exact row7_7 b
  · exact row7_8 b
  · exact row7_9 b
  · exact row7_10 b
  · exact row7_11 b
  · exact row7_12 b
  · exact row7_13 b
  · exact row7_14 b
  · exact row7_15 b
  · exact row7_16 b
  · exact row7_17 b
  · exact row7_18 b
  · exact row7_19 b
  · exact row7_20 b
  · exact row7_21 b
  · exact row7_22 b
  · exact row7_23 b
  · exact row7_24 b
  · exact row7_25 b
  · exact row7_26 b
  · exact row7_27 b
  · exact row7_28 b
  · exact row7_29 b
  · exact row7_30 b
  · exact row7_31 b

private def table8 : Array (Array ℤ) := #[
  #[982672133200347011730, -443260576070966442306, -291755370680833471881, -124267718075615906379, -291755370680833471881, -124267718075615906379, 0, 0, 0, 0, -38230690700060227656, 0, -86007562805047865793, 301192937891858013624, 0, 0, 0, 0, 0, 0, -38230690700060227656, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[-443260576070966442306, 290738418202058530641, 118239791234059948929, 2070581488448384016, 118239791234059948929, 2070581488448384016, 0, 0, 0, 0, -128071210169520571380, 0, 279465714757986494871, -121897537487421822, 0, 0, 0, 0, 0, 0, -128071210169520571380, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[-291755370680833471881, 118239791234059948929, 545667697975747599693, 263899611690732212475, -350915209716594122691, -165438800700795443493, 0, 0, 0, 0, -63825396233663466990, 0, -47368242726581846244, -103275689135351888274, 0, 0, 0, 0, 0, 0, 131005839130049759610, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[-124267718075615906379, 2070581488448384016, 263899611690732212475, 154762501735199565837, -165438800700795443493, -54259723658040716949, 0, 0, 0, 0, 43714014631301993643, 0, -152112269600679778446, -116192770664405803032, 0, 0, 0, 0, 0, 0, 140863793272788926193, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[-291755370680833471881, 118239791234059948929, -350915209716594122691, -165438800700795443493, 545667697975747599693, 263899611690732212475, 0, 0, 0, 0, 131005839130049759610, 0, -47368242726581846244, -103275689135351888274, 0, 0, 0, 0, 0, 0, -63825396233663466990, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[-124267718075615906379, 2070581488448384016, -165438800700795443493, -54259723658040716949, 263899611690732212475, 154762501735199565837, 0, 0, 0, 0, 140863793272788926193, 0, -152112269600679778446, -116192770664405803032, 0, 0, 0, 0, 0, 0, 43714014631301993643, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[-38230690700060227656, -128071210169520571380, -63825396233663466990, 43714014631301993643, 131005839130049759610, 140863793272788926193, 0, 0, 0, 0, 259082985601369729779, 0, -388455259533497891910, -229544214036261341280, 0, 0, 0, 0, 0, 0, 212416361382628247229, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[-86007562805047865793, 279465714757986494871, -47368242726581846244, -152112269600679778446, -47368242726581846244, -152112269600679778446, 0, 0, 0, 0, -388455259533497891910, 0, 810894132163150366065, 309482131384649349630, 0, 0, 0, 0, 0, 0, -388455259533497891910, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[301192937891858013624, -121897537487421822, -103275689135351888274, -116192770664405803032, -103275689135351888274, -116192770664405803032, 0, 0, 0, 0, -229544214036261341280, 0, 309482131384649349630, 300376598437135922436, 0, 0, 0, 0, 0, 0, -229544214036261341280, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[-38230690700060227656, -128071210169520571380, 131005839130049759610, 140863793272788926193, -63825396233663466990, 43714014631301993643, 0, 0, 0, 0, 212416361382628247229, 0, -388455259533497891910, -229544214036261341280, 0, 0, 0, 0, 0, 0, 259082985601369729779, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
]

def coeff8 (a b : Fin 32) : ℤ := (table8[a.val]?.getD #[])[b.val]?.getD 0

set_option maxHeartbeats 0 in
private theorem row8_0 : ∀ b : Fin 32, coeff8 0 b = gramCoefficient tables8 0 b := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem row8_1 : ∀ b : Fin 32, coeff8 1 b = gramCoefficient tables8 1 b := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem row8_2 : ∀ b : Fin 32, coeff8 2 b = gramCoefficient tables8 2 b := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem row8_3 : ∀ b : Fin 32, coeff8 3 b = gramCoefficient tables8 3 b := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem row8_4 : ∀ b : Fin 32, coeff8 4 b = gramCoefficient tables8 4 b := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem row8_5 : ∀ b : Fin 32, coeff8 5 b = gramCoefficient tables8 5 b := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem row8_6 : ∀ b : Fin 32, coeff8 6 b = gramCoefficient tables8 6 b := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem row8_7 : ∀ b : Fin 32, coeff8 7 b = gramCoefficient tables8 7 b := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem row8_8 : ∀ b : Fin 32, coeff8 8 b = gramCoefficient tables8 8 b := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem row8_9 : ∀ b : Fin 32, coeff8 9 b = gramCoefficient tables8 9 b := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem row8_10 : ∀ b : Fin 32, coeff8 10 b = gramCoefficient tables8 10 b := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem row8_11 : ∀ b : Fin 32, coeff8 11 b = gramCoefficient tables8 11 b := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem row8_12 : ∀ b : Fin 32, coeff8 12 b = gramCoefficient tables8 12 b := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem row8_13 : ∀ b : Fin 32, coeff8 13 b = gramCoefficient tables8 13 b := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem row8_14 : ∀ b : Fin 32, coeff8 14 b = gramCoefficient tables8 14 b := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem row8_15 : ∀ b : Fin 32, coeff8 15 b = gramCoefficient tables8 15 b := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem row8_16 : ∀ b : Fin 32, coeff8 16 b = gramCoefficient tables8 16 b := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem row8_17 : ∀ b : Fin 32, coeff8 17 b = gramCoefficient tables8 17 b := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem row8_18 : ∀ b : Fin 32, coeff8 18 b = gramCoefficient tables8 18 b := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem row8_19 : ∀ b : Fin 32, coeff8 19 b = gramCoefficient tables8 19 b := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem row8_20 : ∀ b : Fin 32, coeff8 20 b = gramCoefficient tables8 20 b := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem row8_21 : ∀ b : Fin 32, coeff8 21 b = gramCoefficient tables8 21 b := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem row8_22 : ∀ b : Fin 32, coeff8 22 b = gramCoefficient tables8 22 b := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem row8_23 : ∀ b : Fin 32, coeff8 23 b = gramCoefficient tables8 23 b := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem row8_24 : ∀ b : Fin 32, coeff8 24 b = gramCoefficient tables8 24 b := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem row8_25 : ∀ b : Fin 32, coeff8 25 b = gramCoefficient tables8 25 b := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem row8_26 : ∀ b : Fin 32, coeff8 26 b = gramCoefficient tables8 26 b := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem row8_27 : ∀ b : Fin 32, coeff8 27 b = gramCoefficient tables8 27 b := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem row8_28 : ∀ b : Fin 32, coeff8 28 b = gramCoefficient tables8 28 b := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem row8_29 : ∀ b : Fin 32, coeff8 29 b = gramCoefficient tables8 29 b := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem row8_30 : ∀ b : Fin 32, coeff8 30 b = gramCoefficient tables8 30 b := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem row8_31 : ∀ b : Fin 32, coeff8 31 b = gramCoefficient tables8 31 b := by
  decide +kernel

theorem coeff8_eq : coeff8 = gramCoefficient tables8 := by
  funext a b
  fin_cases a
  · exact row8_0 b
  · exact row8_1 b
  · exact row8_2 b
  · exact row8_3 b
  · exact row8_4 b
  · exact row8_5 b
  · exact row8_6 b
  · exact row8_7 b
  · exact row8_8 b
  · exact row8_9 b
  · exact row8_10 b
  · exact row8_11 b
  · exact row8_12 b
  · exact row8_13 b
  · exact row8_14 b
  · exact row8_15 b
  · exact row8_16 b
  · exact row8_17 b
  · exact row8_18 b
  · exact row8_19 b
  · exact row8_20 b
  · exact row8_21 b
  · exact row8_22 b
  · exact row8_23 b
  · exact row8_24 b
  · exact row8_25 b
  · exact row8_26 b
  · exact row8_27 b
  · exact row8_28 b
  · exact row8_29 b
  · exact row8_30 b
  · exact row8_31 b

def roots1 (B : AdjMatrix 6) : RootSource B 1 0 :=
  RootSource.extend (RootSource.empty B 0) (by decide +kernel)

def roots2Zero (B : AdjMatrix 6) : RootSource B 2 0 :=
  RootSource.extend (roots1 B) (by decide +kernel)

def roots2Edge (B : AdjMatrix 6) : RootSource B 2 1 :=
  RootSource.extend (roots1 B) (by decide +kernel)

def refined6 (word : ℕ) : ℤ :=
  let B := matrix 6 word
  cachedGroupedScoreExec B (((cachedGroups B).drop 6).take 1)

def refined7 (word : ℕ) : ℤ :=
  let B := matrix 6 word
  gramBlockExec 25 0 B (roots2Zero B) coeff7

def refined8 (word : ℕ) : ℤ :=
  let B := matrix 6 word
  gramBlockExec 25 1 B (roots2Edge B) coeff8

theorem refined_eq (word : ℕ) : scoreChunk word 2 = refined6 word + refined7 word + refined8 word := by
  let B := matrix 6 word
  have hchunk : chunk B 2 = ((cachedGroups B).drop 6).take 1 ++
      [⟨g7, roots2Zero B⟩] ++ [⟨g8, roots2Edge B⟩] := rfl
  change cachedGroupedScoreExec B (chunk B 2) = _
  rw [hchunk]
  unfold refined6 refined7 refined8
  rw [coeff7_eq, coeff8_eq, gramBlockExec_eq (lo := 112) (hi := 116),
    gramBlockExec_eq (lo := 112) (hi := 116)]
  simp only [cachedGroupedScoreExec, List.map_append, List.sum_append]
  rfl

end Erdos23Certificate112To116
