import EPI.StripCertificate

/-! Nested exponents for m in [419]. -/
namespace EPI.Roster.Five.G419
open EPI.Packed EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace K0
private def fmt : Layout := ⟨23,10,8191⟩
private def rs := cells 3 12 0x2001000
private def ts := labels 3 0xa0000500000

private theorem independent : Independent 10 (-1) 10 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 3 30 0x176db08600155002f6684fa)
      (by decide +kernel) (by decide +kernel))

theorem m419 : Minor 10 0 (-1) 10 5 0 3 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K0

namespace K1
private def fmt : Layout := ⟨22,10,4095⟩
private def rs := cells 2 12 0x1000
private def ts := labels 2 0x600001

private theorem independent : Independent 10 (-1) 10 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 2 20 0x1bbc27e9b2)
      (by decide +kernel) (by decide +kernel))

theorem m419 : Minor 10 0 (-1) 10 5 1 2 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K1

namespace K2
private def fmt : Layout := ⟨22,10,4095⟩
private def rs := cells 2 12 0x1000
private def ts := labels 2 0x700002

private theorem independent : Independent 10 (-1) 10 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 2 20 0x49b1dd45b6)
      (by decide +kernel) (by decide +kernel))

theorem m419 : Minor 10 0 (-1) 10 5 2 2 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K2

namespace K3
private def fmt : Layout := ⟨22,10,4095⟩
private def rs := cells 2 12 0x1000
private def ts := labels 2 0x800003

private theorem independent : Independent 10 (-1) 10 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 2 20 0x4c5b64c875)
      (by decide +kernel) (by decide +kernel))

theorem m419 : Minor 10 0 (-1) 10 5 3 2 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K3

namespace K4
private def fmt : Layout := ⟨22,10,4095⟩
private def rs := cells 2 12 0x1000
private def ts := labels 2 0x900004

private theorem independent : Independent 10 (-1) 10 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 2 20 0xd132c22631)
      (by decide +kernel) (by decide +kernel))

theorem m419 : Minor 10 0 (-1) 10 5 4 2 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K4

theorem pass419 : CheckedAt 419 :=
  pass 419 1325 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m419 K1.m419 K2.m419 K3.m419 K4.m419

theorem verified : Checked [419] :=
  (Checked.cons pass419 Checked.nil)

end
end EPI.Roster.Five.G419
