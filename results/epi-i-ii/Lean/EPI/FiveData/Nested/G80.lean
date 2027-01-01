import EPI.StripCertificate

/-! Nested exponents for m in [80, 86, 92, 98, 104]. -/
namespace EPI.Roster.Five.G80
open EPI.Packed EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace K0
private def fmt : Layout := ⟨24,10,16383⟩
private def rs := cells 6 12 0x5004003002001000
private def ts := labels 6 0x2800024020080101c010140001002

private theorem independent : Independent 2 0 2 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 6 60 0xdd374908e4a0280605817d6715d5759c671e75f2bf2fc9e5840000014bab1e479b1812db76dc10f90000018b9b)
      (by decide +kernel) (by decide +kernel))

theorem m80 : Minor 2 2 0 2 1 2 2 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m86 : Minor 2 5 0 2 2 4 3 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m92 : Minor 2 8 0 2 3 1 6 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m98 : Minor 2 11 0 2 4 3 6 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m104 : Minor 2 14 0 2 5 0 6 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K0

namespace K1
private def fmt : Layout := ⟨24,10,16383⟩
private def rs := cells 6 12 0x5004003002001000
private def ts := labels 6 0x2801008020200001c0200c0001401

private theorem independent : Independent 2 0 2 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 6 60 0xbad431c87250e2e4612c421084b04f0cf59d0b42d641b002eb04fea4480065b8f6d5b5e3ed1002c0446ec4f400)
      (by decide +kernel) (by decide +kernel))

theorem m80 : Minor 2 2 0 2 1 3 1 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m86 : Minor 2 5 0 2 2 0 4 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m92 : Minor 2 8 0 2 3 2 6 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m98 : Minor 2 11 0 2 4 4 6 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m104 : Minor 2 14 0 2 5 1 6 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K1

namespace K2
private def fmt : Layout := ⟨24,10,16383⟩
private def rs := cells 6 12 0x5004003002001000
private def ts := labels 6 0x400028020200100c010180001402

private theorem independent : Independent 2 0 2 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 6 60 0x3de17cc094cfb746d764707628ee4cd10f00be793cf818d57d6f1dfb1a34d742a955ae75c7e8b354fe5acc7b45)
      (by decide +kernel) (by decide +kernel))

theorem m80 : Minor 2 2 0 2 1 4 2 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m86 : Minor 2 5 0 2 2 1 4 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m92 : Minor 2 8 0 2 3 3 5 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m98 : Minor 2 11 0 2 4 0 6 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m104 : Minor 2 14 0 2 5 2 6 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K2

namespace K3
private def fmt : Layout := ⟨24,10,16383⟩
private def rs := cells 6 12 0x5004003002001000
private def ts := labels 6 0x401024000200200c020180101000

private theorem independent : Independent 2 0 2 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 6 60 0xb2cee3ba6e97e6e0a40000342d03420023b8edeffc1ef0035d28205001f8000fa3ea74e0a74002b651c41003bc)
      (by decide +kernel) (by decide +kernel))

theorem m80 : Minor 2 2 0 2 1 0 2 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m86 : Minor 2 5 0 2 2 2 4 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m92 : Minor 2 8 0 2 3 4 5 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m98 : Minor 2 11 0 2 4 1 6 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m104 : Minor 2 14 0 2 5 3 6 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K3

namespace K4
private def fmt : Layout := ⟨24,10,16383⟩
private def rs := cells 6 12 0x5004003002001000
private def ts := labels 6 0x402024010080001c000180201001

private theorem independent : Independent 2 0 2 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 6 60 0x5e7395e5a16873a9bd3f9bea8aa14a0a21f0a0d83619db20004d7472d800ac9b1ac9d475161ad000527d30a800)
      (by decide +kernel) (by decide +kernel))

theorem m80 : Minor 2 2 0 2 1 1 2 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m86 : Minor 2 5 0 2 2 3 3 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m92 : Minor 2 8 0 2 3 0 5 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m98 : Minor 2 11 0 2 4 2 6 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m104 : Minor 2 14 0 2 5 4 6 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K4

theorem pass80 : CheckedAt 80 :=
  pass 80 253 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K3.m80 K4.m80 K0.m80 K1.m80 K2.m80

theorem pass86 : CheckedAt 86 :=
  pass 86 272 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K1.m86 K2.m86 K3.m86 K4.m86 K0.m86

theorem pass92 : CheckedAt 92 :=
  pass 92 291 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K4.m92 K0.m92 K1.m92 K2.m92 K3.m92

theorem pass98 : CheckedAt 98 :=
  pass 98 310 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m98 K3.m98 K4.m98 K0.m98 K1.m98

theorem pass104 : CheckedAt 104 :=
  pass 104 329 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m104 K1.m104 K2.m104 K3.m104 K4.m104

theorem verified : Checked [80, 86, 92, 98, 104] :=
  (Checked.cons pass80 (Checked.cons pass86 (Checked.cons pass92 (Checked.cons pass98 (Checked.cons pass104 Checked.nil)))))

end
end EPI.Roster.Five.G80
