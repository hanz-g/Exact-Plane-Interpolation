import EPI.StripCertificate

/-! Nested exponents for m in [345]. -/
namespace EPI.Roster.Five.G345
open EPI.Packed EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace K0
private def fmt : Layout := ⟨23,10,8191⟩
private def rs := cells 4 12 0x3002001000
private def ts := labels 4 0x408004030000500000

private theorem independent : Independent 8 (-1) 8 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 4 40 0x49137db147138b204df4000ab2ac00c36e2fd1a9)
      (by decide +kernel) (by decide +kernel))

theorem m345 : Minor 8 1 (-1) 8 5 0 4 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K0

namespace K1
private def fmt : Layout := ⟨23,10,8191⟩
private def rs := cells 3 12 0x2001000
private def ts := labels 3 0x4040000600001

private theorem independent : Independent 8 (-1) 8 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 3 30 0x204e5f8bfa40000084c3c82)
      (by decide +kernel) (by decide +kernel))

theorem m345 : Minor 8 1 (-1) 8 5 1 3 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K1

namespace K2
private def fmt : Layout := ⟨23,10,8191⟩
private def rs := cells 4 12 0x3002001000
private def ts := labels 4 0x405004000000700002

private theorem independent : Independent 8 (-1) 8 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 4 40 0x753aafc441d693a9a89c94fcd62aad67e6cb0100)
      (by decide +kernel) (by decide +kernel))

theorem m345 : Minor 8 1 (-1) 8 5 2 4 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K2

namespace K3
private def fmt : Layout := ⟨23,10,8191⟩
private def rs := cells 4 12 0x3002001000
private def ts := labels 4 0x406004010000800003

private theorem independent : Independent 8 (-1) 8 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 4 40 0xfdfae3fc5e67d7e57fc67065134bebd8c26f9fd5)
      (by decide +kernel) (by decide +kernel))

theorem m345 : Minor 8 1 (-1) 8 5 3 4 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K3

namespace K4
private def fmt : Layout := ⟨23,10,8191⟩
private def rs := cells 3 12 0x2001000
private def ts := labels 3 0x4070040200004

private theorem independent : Independent 8 (-1) 8 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 3 30 0x3f3501d900000ed284fae1f)
      (by decide +kernel) (by decide +kernel))

theorem m345 : Minor 8 1 (-1) 8 5 4 3 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K4

theorem pass345 : CheckedAt 345 :=
  pass 345 1091 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m345 K1.m345 K2.m345 K3.m345 K4.m345

theorem verified : Checked [345] :=
  (Checked.cons pass345 Checked.nil)

end
end EPI.Roster.Five.G345
