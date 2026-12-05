import IndependentCore28Enum61Final

namespace N5Reduction.Core28Histograms.Data61

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def profiles : List ProfileStat := [
  profileLiteral 22016 280 [-1530,-1320,-80,-730],
  profileLiteral 79616 282 [-1350,-1320,-68,-670],
  profileLiteral 137216 284 [-1140,-1320,-54,-600],
  profileLiteral 25616 282 [-1680,-1320,-90,-780],
  profileLiteral 83216 284 [-1530,-1320,-80,-730],
  profileLiteral 140816 286 [-1350,-1320,-68,-670],
  profileLiteral 198416 288 [-1140,-1320,-54,-600],
  profileLiteral 29216 284 [-1752,-1268,-98,-772],
  profileLiteral 86816 286 [-1632,-1268,-90,-732],
  profileLiteral 144416 288 [-1482,-1268,-80,-682],
  profileLiteral 202016 290 [-1302,-1268,-68,-622],
  profileLiteral 32816 286 [-1746,-1164,-104,-706],
  profileLiteral 90416 288 [-1656,-1164,-98,-676],
  profileLiteral 148016 290 [-1536,-1164,-90,-636],
  profileLiteral 205616 292 [-1386,-1164,-80,-586],
  profileLiteral 263216 294 [-1206,-1164,-68,-526],
  profileLiteral 151616 292 [-1512,-1008,-98,-532],
  profileLiteral 209216 294 [-1392,-1008,-90,-492],
  profileLiteral 266816 296 [-1242,-1008,-80,-442],
  profileLiteral 270416 298 [-1200,-800,-90,-300],
  profileLiteral 328016 300 [-1050,-800,-80,-250],
  profileLiteral 29441 286 [-1740,-1308,-98,-760],
  profileLiteral 87041 288 [-1626,-1304,-90,-726],
  profileLiteral 144641 290 [-1482,-1300,-80,-682],
  profileLiteral 202241 292 [-1308,-1296,-68,-628],
  profileLiteral 33041 288 [-1800,-1286,-102,-766],
  profileLiteral 90641 290 [-1716,-1282,-96,-742],
  profileLiteral 148241 292 [-1602,-1278,-88,-708],
  profileLiteral 205841 294 [-1458,-1274,-78,-664],
  profileLiteral 263441 296 [-1284,-1270,-66,-610],
  profileLiteral 94241 292 [-1728,-1208,-100,-700],
  profileLiteral 151841 294 [-1644,-1204,-94,-676],
  profileLiteral 209441 296 [-1530,-1200,-86,-642],
  profileLiteral 267041 298 [-1386,-1196,-76,-598],
  profileLiteral 213041 298 [-1524,-1074,-92,-562],
  profileLiteral 270641 300 [-1410,-1070,-84,-528],
  profileLiteral 328241 302 [-1266,-1066,-74,-484],
  profileLiteral 331841 304 [-1242,-888,-82,-366],
  profileLiteral 36866 292 [-1652,-1200,-100,-652],
  profileLiteral 94466 294 [-1604,-1192,-96,-644],
  profileLiteral 152066 296 [-1526,-1184,-90,-626],
  profileLiteral 209666 298 [-1418,-1176,-82,-598],
  profileLiteral 267266 300 [-1280,-1168,-72,-560],
  profileLiteral 155666 298 [-1556,-1140,-92,-608],
  profileLiteral 213266 300 [-1478,-1132,-86,-590],
  profileLiteral 270866 302 [-1370,-1124,-78,-562],
  profileLiteral 328466 304 [-1232,-1116,-68,-524],
  profileLiteral 274466 304 [-1382,-1028,-82,-506],
  profileLiteral 332066 306 [-1274,-1020,-74,-478],
  profileLiteral 393266 310 [-1130,-864,-70,-346],
  profileLiteral 217091 304 [-1230,-960,-80,-430],
  profileLiteral 274691 306 [-1158,-948,-74,-418],
  profileLiteral 332291 308 [-1056,-936,-66,-396],
  profileLiteral 335891 310 [-1086,-870,-68,-364],
  profileLiteral 393491 312 [-984,-858,-60,-342],
  profileLiteral 397316 316 [-636,-600,-50,-136]]

def chunk0 : List CoreStat := [
  coreLiteral 10555904 111 244,
  coreLiteral 11535104 113 244,
  coreLiteral 27328784 113 247,
  coreLiteral 1099521069584 111 243,
  coreLiteral 17592195482384 114 242,
  coreLiteral 1099537842464 113 246,
  coreLiteral 2199030661664 110 242,
  coreLiteral 35184379429664 115 240]

def kept0 : List Case := [
  (unpack 24 35184379429664, unpack 5 137216)]

theorem check0 : screenCases chunk0 profiles = kept0 := by decide +kernel

def chunk1 : List CoreStat := [
  coreLiteral 18691721789744 114 244,
  coreLiteral 3298541175344 110 241,
  coreLiteral 27332609 112 246,
  coreLiteral 28311809 114 246,
  coreLiteral 1099521073409 110 242,
  coreLiteral 68729963009 111 243,
  coreLiteral 1099521131009 111 242,
  coreLiteral 17592195486209 113 241]

def kept1 : List Case := []

theorem check1 : screenCases chunk1 profiles = kept1 := by decide +kernel

def chunk2 : List CoreStat := [
  coreLiteral 1099537846289 112 245,
  coreLiteral 1099789500689 111 244,
  coreLiteral 17592212259089 115 244,
  coreLiteral 2199031644689 111 241,
  coreLiteral 18691705078289 112 240,
  coreLiteral 2199047438369 111 244,
  coreLiteral 35184396206369 116 242,
  coreLiteral 3298541179169 109 240]

def kept2 : List Case := [
  (unpack 24 35184396206369, unpack 5 79616),
  (unpack 24 35184396206369, unpack 5 137216)]

theorem check2 : screenCases chunk2 profiles = kept2 := by decide +kernel

def chunk3 : List CoreStat := [
  coreLiteral 19791215591969 112 239,
  coreLiteral 3298557952049 111 243,
  coreLiteral 5497561284929 108 238,
  coreLiteral 68746739714 112 245,
  coreLiteral 1099537907714 112 244,
  coreLiteral 17592212262914 114 243,
  coreLiteral 1103816032514 110 242,
  coreLiteral 17592463917314 113 242]

def kept3 : List Case := []

theorem check3 : screenCases chunk3 profiles = kept3 := by decide +kernel

def chunk4 : List CoreStat := [
  coreLiteral 2199030726914 109 240,
  coreLiteral 2199031648514 110 240,
  coreLiteral 18691706061314 113 239,
  coreLiteral 35184379494914 114 238,
  coreLiteral 2199048421394 112 243,
  coreLiteral 18691721854994 113 242,
  coreLiteral 2267750072594 109 240,
  coreLiteral 3298541240594 109 239]

def kept4 : List Case := [
  (unpack 24 35184379494914, unpack 5 137216)]

theorem check4 : screenCases chunk4 profiles = kept4 := by decide +kernel

def chunk5 : List CoreStat := [
  coreLiteral 19791215595794 111 238,
  coreLiteral 36283890008594 114 237,
  coreLiteral 19791232368674 113 241,
  coreLiteral 4398051754274 109 238,
  coreLiteral 21990235701554 110 236,
  coreLiteral 2199300079619 110 241,
  coreLiteral 18691722838019 114 241,
  coreLiteral 35184396271619 115 240]

def kept5 : List Case := [
  (unpack 24 36283890008594, unpack 5 137216),
  (unpack 24 35184396271619, unpack 5 137216)]

theorem check5 : screenCases chunk5 profiles = kept5 := by decide +kernel

def chunk6 : List CoreStat := [
  coreLiteral 3298541244419 108 238,
  coreLiteral 3298542223619 110 238,
  coreLiteral 18760424489219 111 238,
  coreLiteral 19791215657219 111 237,
  coreLiteral 36283890012419 113 236,
  coreLiteral 52776564425219 116 235,
  coreLiteral 36283906785299 115 239,
  coreLiteral 4398051758099 108 237]

def kept6 : List Case := [
  (unpack 24 52776564425219, unpack 5 22016),
  (unpack 24 52776564425219, unpack 5 79616),
  (unpack 24 52776564425219, unpack 5 137216),
  (unpack 24 52776564425219, unpack 5 140816),
  (unpack 24 52776564425219, unpack 5 198416),
  (unpack 24 52776564425219, unpack 5 202016),
  (unpack 24 36283906785299, unpack 5 137216)]

theorem check6 : screenCases chunk6 profiles = kept6 := by decide +kernel

def chunk7 : List CoreStat := [
  coreLiteral 20890726170899 111 236,
  coreLiteral 5497561350179 107 236,
  coreLiteral 38482910118179 112 234,
  coreLiteral 3367260651524 108 237,
  coreLiteral 52776581201924 117 237,
  coreLiteral 72059793068523524 108 238,
  coreLiteral 4398051819524 108 236,
  coreLiteral 20890726174724 110 235]

def kept7 : List Case := [
  (unpack 24 52776581201924, unpack 5 22016),
  (unpack 24 52776581201924, unpack 5 79616),
  (unpack 24 52776581201924, unpack 5 137216),
  (unpack 24 52776581201924, unpack 5 83216),
  (unpack 24 52776581201924, unpack 5 140816),
  (unpack 24 52776581201924, unpack 5 198416),
  (unpack 24 52776581201924, unpack 5 202016)]

theorem check7 : screenCases chunk7 profiles = kept7 := by decide +kernel

def chunk8 : List CoreStat := [
  coreLiteral 37383400587524 113 234,
  coreLiteral 5497562333204 108 235,
  coreLiteral 21990235766804 109 234,
  coreLiteral 54975584534804 114 232,
  coreLiteral 21990236749829 110 233,
  coreLiteral 38482910183429 111 232,
  coreLiteral 71468258951429 116 230]

def kept8 : List Case := [
  (unpack 24 37383400587524, unpack 5 137216),
  (unpack 24 54975584534804, unpack 5 22016),
  (unpack 24 54975584534804, unpack 5 79616),
  (unpack 24 54975584534804, unpack 5 137216),
  (unpack 24 54975584534804, unpack 5 198416),
  (unpack 24 71468258951429, unpack 5 22016),
  (unpack 24 71468258951429, unpack 5 79616),
  (unpack 24 71468258951429, unpack 5 137216),
  (unpack 24 71468258951429, unpack 5 25616),
  (unpack 24 71468258951429, unpack 5 83216),
  (unpack 24 71468258951429, unpack 5 140816),
  (unpack 24 71468258951429, unpack 5 198416),
  (unpack 24 71468258951429, unpack 5 144416),
  (unpack 24 71468258951429, unpack 5 202016),
  (unpack 24 71468258951429, unpack 5 263216),
  (unpack 24 71468258951429, unpack 5 202241)]

theorem check8 : screenCases chunk8 profiles = kept8 := by decide +kernel

def cores : List CoreStat := [chunk0, chunk1, chunk2, chunk3, chunk4, chunk5, chunk6, chunk7, chunk8].flatten
def cases : List Case := [kept0, kept1, kept2, kept3, kept4, kept5, kept6, kept7, kept8].flatten

theorem coreExact : (coreCandidates 61).map coreStat = cores := by
  rw [Enum61.checked]
  decide +kernel
theorem profileExact : (profileCandidates 61).map profileStat = profiles := by decide +kernel

theorem checked : screenCases cores profiles = cases := by
  simp only [cores,cases,List.flatten_cons,List.flatten_nil,screenCases_append,screenCases_nil,check0, check1, check2, check3, check4, check5, check6, check7, check8]

end N5Reduction.Core28Histograms.Data61
