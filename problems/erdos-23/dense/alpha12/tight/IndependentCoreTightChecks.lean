import IndependentCoreTightChecks00
import IndependentCoreTightChecks10
import IndependentCoreTightChecks20
import IndependentCoreTightChecks30
import IndependentCoreTightChecks40
import IndependentCoreTightChecks50
import IndependentCoreTightChecks60

namespace IndependentCoreTight
open N5Reduction
set_option maxRecDepth 20000
set_option maxHeartbeats 0

def words : List ℕ := [
  0xb83a0d4d4d8440004b, 0xb83c0e8cac6600004b, 0xb83c0f0c6c6600004b, 0xb86916934c2114004b, 0xb86a3315824451004b,
  0xb8c344d8850a14404b, 0xb8c91713448891004b, 0xb90b0cd8870e04004b, 0x2d0961a54a90112084b, 0x8d2160a44ad84d0004b,
  0x91a4c04c38b4854004b, 0x9b2c94181268c88084b, 0xc9a6c04c58584d0004b, 0x13938c00607613292920, 0x13938c00685451456940,
  0x13938c0068646124e940, 0x1551551151428a11104b, 0x165334006152a54a84a0, 0x1aa3a800606258c4ca60, 0x1b2398006030b69a2206,
  0x1d83c80060309c463382, 0x1d83c800c0309c4632c2, 0x1e43b00180303942b780, 0x1e43b00180303942bb40, 0x1e43b00180303981b780,
  0x1e83e0006031828cd832, 0x1e83e00180c12256484b, 0x1e83e0018120522d700d, 0x1e83e00240a050ad704c, 0x1e83e003006060ad7049,
  0x1e83e003018060d6484b, 0x1f039800a030369a221c, 0x1f03d000c061822e680b, 0x1f03d001411060ae7089, 0x1f03e000c092861805b3,
  0x1f03e002421301861a53, 0x1f03e0030142849104de, 0x1f03e0030182449104de, 0x1f03e00421224306294d, 0x20984c3295822852204b,
  0x21e3c00321a62c408526, 0x23c38402651a11453106, 0x23c38402661a41250b06, 0x23c38402662a11449306, 0x23c384026a2621249306,
  0x26c32400e13451d12700, 0x26c32402a23468c0b288, 0x26c32404a15461d08a88, 0x26c32404a15468c0aa88, 0x27231800e0b232cab200,
  0x2723180160b2369a0206, 0x27830c00e071316e7000, 0x27830c10a850d04d6844, 0x29c2c400e0754c40b288, 0x29c2c400e0762a40b308,
  0x2ac2a40260b3194a3006, 0x2b229801615434aa2a04, 0x2b229801a13434aa2a04, 0x2c627000e262632c8510, 0x2ca26801643924265206,
  0x2ca26801645854455244, 0x2ca26804643851465244, 0x2ca26804685451455244, 0x2ca26805252525208926, 0x2e223800e16258662a40,
  0x2e22380162331a461206, 0x2e223801643326261206, 0x35415401613a18465206,
]

theorem checked {word : ℕ} (mem : word ∈ words) : CheckedCore word := by
  have here : word = 0xb83a0d4d4d8440004b ∨ word = 0xb83c0e8cac6600004b ∨ word = 0xb83c0f0c6c6600004b ∨ word = 0xb86916934c2114004b ∨ word = 0xb86a3315824451004b ∨ word = 0xb8c344d8850a14404b ∨ word = 0xb8c91713448891004b ∨ word = 0xb90b0cd8870e04004b ∨ word = 0x2d0961a54a90112084b ∨ word = 0x8d2160a44ad84d0004b ∨ word = 0x91a4c04c38b4854004b ∨ word = 0x9b2c94181268c88084b ∨ word = 0xc9a6c04c58584d0004b ∨ word = 0x13938c00607613292920 ∨ word = 0x13938c00685451456940 ∨ word = 0x13938c0068646124e940 ∨ word = 0x1551551151428a11104b ∨ word = 0x165334006152a54a84a0 ∨ word = 0x1aa3a800606258c4ca60 ∨ word = 0x1b2398006030b69a2206 ∨ word = 0x1d83c80060309c463382 ∨ word = 0x1d83c800c0309c4632c2 ∨ word = 0x1e43b00180303942b780 ∨ word = 0x1e43b00180303942bb40 ∨ word = 0x1e43b00180303981b780 ∨ word = 0x1e83e0006031828cd832 ∨ word = 0x1e83e00180c12256484b ∨ word = 0x1e83e0018120522d700d ∨ word = 0x1e83e00240a050ad704c ∨ word = 0x1e83e003006060ad7049 ∨ word = 0x1e83e003018060d6484b ∨ word = 0x1f039800a030369a221c ∨ word = 0x1f03d000c061822e680b ∨ word = 0x1f03d001411060ae7089 ∨ word = 0x1f03e000c092861805b3 ∨ word = 0x1f03e002421301861a53 ∨ word = 0x1f03e0030142849104de ∨ word = 0x1f03e0030182449104de ∨ word = 0x1f03e00421224306294d ∨ word = 0x20984c3295822852204b ∨ word = 0x21e3c00321a62c408526 ∨ word = 0x23c38402651a11453106 ∨ word = 0x23c38402661a41250b06 ∨ word = 0x23c38402662a11449306 ∨ word = 0x23c384026a2621249306 ∨ word = 0x26c32400e13451d12700 ∨ word = 0x26c32402a23468c0b288 ∨ word = 0x26c32404a15461d08a88 ∨ word = 0x26c32404a15468c0aa88 ∨ word = 0x27231800e0b232cab200 ∨ word = 0x2723180160b2369a0206 ∨ word = 0x27830c00e071316e7000 ∨ word = 0x27830c10a850d04d6844 ∨ word = 0x29c2c400e0754c40b288 ∨ word = 0x29c2c400e0762a40b308 ∨ word = 0x2ac2a40260b3194a3006 ∨ word = 0x2b229801615434aa2a04 ∨ word = 0x2b229801a13434aa2a04 ∨ word = 0x2c627000e262632c8510 ∨ word = 0x2ca26801643924265206 ∨ word = 0x2ca26801645854455244 ∨ word = 0x2ca26804643851465244 ∨ word = 0x2ca26804685451455244 ∨ word = 0x2ca26805252525208926 ∨ word = 0x2e223800e16258662a40 ∨ word = 0x2e22380162331a461206 ∨ word = 0x2e223801643326261206 ∨ word = 0x35415401613a18465206 := by
    simpa [words] using mem
  rcases here with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked0
  · exact checked1
  · exact checked2
  · exact checked3
  · exact checked4
  · exact checked5
  · exact checked6
  · exact checked7
  · exact checked8
  · exact checked9
  · exact checked10
  · exact checked11
  · exact checked12
  · exact checked13
  · exact checked14
  · exact checked15
  · exact checked16
  · exact checked17
  · exact checked18
  · exact checked19
  · exact checked20
  · exact checked21
  · exact checked22
  · exact checked23
  · exact checked24
  · exact checked25
  · exact checked26
  · exact checked27
  · exact checked28
  · exact checked29
  · exact checked30
  · exact checked31
  · exact checked32
  · exact checked33
  · exact checked34
  · exact checked35
  · exact checked36
  · exact checked37
  · exact checked38
  · exact checked39
  · exact checked40
  · exact checked41
  · exact checked42
  · exact checked43
  · exact checked44
  · exact checked45
  · exact checked46
  · exact checked47
  · exact checked48
  · exact checked49
  · exact checked50
  · exact checked51
  · exact checked52
  · exact checked53
  · exact checked54
  · exact checked55
  · exact checked56
  · exact checked57
  · exact checked58
  · exact checked59
  · exact checked60
  · exact checked61
  · exact checked62
  · exact checked63
  · exact checked64
  · exact checked65
  · exact checked66
  · exact checked67

end IndependentCoreTight

#print axioms IndependentCoreTight.checked
