import EPI.StripCertificate

/-! Nested exponents for m in [55, 61, 67, 73]. -/
namespace EPI.Roster.Five.G55
open EPI.Packed EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace K0
private def fmt : Layout := ⟨24,10,16383⟩
private def rs := cells 8 12 0x7006005004003002001000
private def ts := labels 8 0x80103001028000240201c010140001002

private theorem independent : Independent 2 1 1 3 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 8 80 0x52c81d8feceb13cf743cefc37fc8e3a9546333c1000000014cac40040efa00000003ed04000fcc0a8d83ea96728e4dd51ad7f546ceb1aadc42c35f852a25c43cff6093b6370f0d27dd900cee28ed6f10)
      (by decide +kernel) (by decide +kernel))

theorem m55 : Minor 2 9 1 1 0 4 6 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m61 : Minor 2 12 1 1 1 1 7 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m67 : Minor 2 15 1 1 2 3 7 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m73 : Minor 2 18 1 1 3 0 8 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K0

namespace K1
private def fmt : Layout := ⟨24,10,16383⟩
private def rs := cells 8 12 0x7006005004003002001000
private def ts := labels 8 0x103c0103002028010200001c020140100c00

private theorem independent : Independent 2 1 1 3 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 8 80 0x944a439ea5512e1a1fac577abe757a2a4b7b14990000007906ce7272318400000b92a5428ab0cad238923eb8cea157cc345ef3e37aa4566075ccd49f7dad49a2235a8661eb2542ce85c2fe32f3e74bb1)
      (by decide +kernel) (by decide +kernel))

theorem m55 : Minor 2 9 1 1 0 0 6 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m61 : Minor 2 12 1 1 1 2 6 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m67 : Minor 2 15 1 1 2 4 7 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m73 : Minor 2 18 1 1 3 1 8 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K1

namespace K2
private def fmt : Layout := ⟨24,10,16383⟩
private def rs := cells 8 12 0x7006005004003002001000
private def ts := labels 8 0x4000340102c000280202001018000140200c01

private theorem independent : Independent 2 1 1 3 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 8 80 0x2fda7f204ff8cf2ba83c1c8b2caeb4f73ac4b2d300000c50e9003f0034000000053aaf001d38a80043cec1e5dac4f64146c9c9dfb8de99088aea04d4ba9a55200fee1eec422cf2a84d4d54f92c83dac1)
      (by decide +kernel) (by decide +kernel))

theorem m55 : Minor 2 9 1 1 0 1 6 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m61 : Minor 2 12 1 1 1 3 7 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m67 : Minor 2 15 1 1 2 0 8 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m73 : Minor 2 18 1 1 3 2 8 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K2

namespace K3
private def fmt : Layout := ⟨24,10,16383⟩
private def rs := cells 8 12 0x7006005004003002001000
private def ts := labels 8 0x4010340202c010240002002018010100000c02

private theorem independent : Independent 2 1 1 3 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 8 80 0x4adafe48beb68d532bc60476e9e3adc6d63b3205000000034d2c0001df860000000174a2400c98d7bc958aaadfe6a2b585e9db4c94ddd27edbbf779ea271c057559845c551b9396e869d4c7cf5ffeb5d)
      (by decide +kernel) (by decide +kernel))

theorem m55 : Minor 2 9 1 1 0 2 6 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m61 : Minor 2 12 1 1 1 4 7 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m67 : Minor 2 15 1 1 2 1 8 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m73 : Minor 2 18 1 1 3 3 8 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K3

namespace K4
private def fmt : Layout := ⟨24,10,16383⟩
private def rs := cells 7 12 0x6005004003002001000
private def ts := labels 7 0x8000300002c020240101c000180201001

private theorem independent : Independent 2 1 1 3 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 7 70 0x108ed3b244661b77f3002eb448003cf0a00000093d9003ab148004d2a1fccba9dc5f223c055ec36162f715f83d98bb3853dd90353d2fd6942e7508ce326)
      (by decide +kernel) (by decide +kernel))

theorem m55 : Minor 2 9 1 1 0 3 6 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m61 : Minor 2 12 1 1 1 0 7 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m67 : Minor 2 15 1 1 2 2 7 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m73 : Minor 2 18 1 1 3 4 7 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K4

theorem pass55 : CheckedAt 55 :=
  pass 55 174 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K1.m55 K2.m55 K3.m55 K4.m55 K0.m55

theorem pass61 : CheckedAt 61 :=
  pass 61 193 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K4.m61 K0.m61 K1.m61 K2.m61 K3.m61

theorem pass67 : CheckedAt 67 :=
  pass 67 212 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m67 K3.m67 K4.m67 K0.m67 K1.m67

theorem pass73 : CheckedAt 73 :=
  pass 73 231 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m73 K1.m73 K2.m73 K3.m73 K4.m73

theorem verified : Checked [55, 61, 67, 73] :=
  (Checked.cons pass55 (Checked.cons pass61 (Checked.cons pass67 (Checked.cons pass73 Checked.nil))))

end
end EPI.Roster.Five.G55
