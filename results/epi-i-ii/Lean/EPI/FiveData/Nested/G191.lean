import EPI.StripCertificate

/-! Nested exponents for m in [191, 197]. -/
namespace EPI.Roster.Five.G191
open EPI.Packed EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace K0
private def fmt : Layout := ⟨23,10,8191⟩
private def rs := cells 4 12 0x3002001000
private def ts := labels 4 0xc04008010000000403

private theorem independent : Independent 4 (-1) 4 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 4 40 0x2e4002e48a26b5099a4d07eaec39c06a5da84a)
      (by decide +kernel) (by decide +kernel))

theorem m191 : Minor 4 0 (-1) 4 4 3 1 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m197 : Minor 4 3 (-1) 4 5 0 4 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K0

namespace K1
private def fmt : Layout := ⟨23,10,8191⟩
private def rs := cells 4 12 0x3002001000
private def ts := labels 4 0xc00008020000100404

private theorem independent : Independent 4 (-1) 4 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 4 40 0x233480008c725579b952017f3000058ae708daa2)
      (by decide +kernel) (by decide +kernel))

theorem m191 : Minor 4 0 (-1) 4 4 4 1 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m197 : Minor 4 3 (-1) 4 5 1 4 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K1

namespace K2
private def fmt : Layout := ⟨23,10,8191⟩
private def rs := cells 4 12 0x3002001000
private def ts := labels 4 0xc01008030000200400

private theorem independent : Independent 4 (-1) 4 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 4 40 0x3c4f10000046b955cb24e779d9f800c66a467f33)
      (by decide +kernel) (by decide +kernel))

theorem m191 : Minor 4 0 (-1) 4 4 0 1 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m197 : Minor 4 3 (-1) 4 5 2 4 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K2

namespace K3
private def fmt : Layout := ⟨23,10,8191⟩
private def rs := cells 4 12 0x3002001000
private def ts := labels 4 0xc02008040000300401

private theorem independent : Independent 4 (-1) 4 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 4 40 0x71dc7489b5d7d0bd94004c932990cc13b3c)
      (by decide +kernel) (by decide +kernel))

theorem m191 : Minor 4 0 (-1) 4 4 1 1 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m197 : Minor 4 3 (-1) 4 5 3 4 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K3

namespace K4
private def fmt : Layout := ⟨23,10,8191⟩
private def rs := cells 4 12 0x3002001000
private def ts := labels 4 0xc03008000000400402

private theorem independent : Independent 4 (-1) 4 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 4 40 0x2318c52f7e39f2c4f900310c41da30b0247c6c)
      (by decide +kernel) (by decide +kernel))

theorem m191 : Minor 4 0 (-1) 4 4 2 1 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m197 : Minor 4 3 (-1) 4 5 4 4 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K4

theorem pass191 : CheckedAt 191 :=
  pass 191 604 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m191 K3.m191 K4.m191 K0.m191 K1.m191

theorem pass197 : CheckedAt 197 :=
  pass 197 623 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m197 K1.m197 K2.m197 K3.m197 K4.m197

theorem verified : Checked [191, 197] :=
  (Checked.cons pass191 (Checked.cons pass197 Checked.nil))

end
end EPI.Roster.Five.G191
