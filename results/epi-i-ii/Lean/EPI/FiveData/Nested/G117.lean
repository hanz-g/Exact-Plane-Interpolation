import EPI.StripCertificate

/-! Nested exponents for m in [117, 123]. -/
namespace EPI.Roster.Five.G117
open EPI.Packed EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace K0
private def fmt : Layout := ⟨23,10,8191⟩
private def rs := cells 3 12 0x2001000
private def ts := labels 3 0x10020000000801

private theorem independent : Independent 2 (-1) 2 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 3 30 0x27ccdc6400000ab2d90de56)
      (by decide +kernel) (by decide +kernel))

theorem m117 : Minor 2 1 (-1) 2 4 3 1 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m123 : Minor 2 4 (-1) 2 5 0 3 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K0

namespace K1
private def fmt : Layout := ⟨23,10,8191⟩
private def rs := cells 3 12 0x3001000
private def ts := labels 3 0xc000000100802

private theorem independent : Independent 2 (-1) 2 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 3 30 0x32ef572edb768db66f0018e)
      (by decide +kernel) (by decide +kernel))

theorem m117 : Minor 2 1 (-1) 2 4 4 1 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m123 : Minor 2 4 (-1) 2 5 1 3 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K1

namespace K2
private def fmt : Layout := ⟨23,10,8191⟩
private def rs := cells 3 12 0x3001000
private def ts := labels 3 0xc010000200400

private theorem independent : Independent 2 (-1) 2 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 3 30 0x986cdb3d275ed78001ef82)
      (by decide +kernel) (by decide +kernel))

theorem m117 : Minor 2 1 (-1) 2 4 0 1 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m123 : Minor 2 4 (-1) 2 5 2 3 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K2

namespace K3
private def fmt : Layout := ⟨23,10,8191⟩
private def rs := cells 3 12 0x3001000
private def ts := labels 3 0x100000c0200401

private theorem independent : Independent 2 (-1) 2 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 3 30 0x379de6e848120f95839e800)
      (by decide +kernel) (by decide +kernel))

theorem m117 : Minor 2 1 (-1) 2 4 1 1 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m123 : Minor 2 4 (-1) 2 5 3 3 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K3

namespace K4
private def fmt : Layout := ⟨23,10,8191⟩
private def rs := cells 3 12 0x3001000
private def ts := labels 3 0x10010080000402

private theorem independent : Independent 2 (-1) 2 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 3 30 0x379324c90cd725c8002ab53)
      (by decide +kernel) (by decide +kernel))

theorem m117 : Minor 2 1 (-1) 2 4 2 2 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m123 : Minor 2 4 (-1) 2 5 4 3 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K4

theorem pass117 : CheckedAt 117 :=
  pass 117 370 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m117 K3.m117 K4.m117 K0.m117 K1.m117

theorem pass123 : CheckedAt 123 :=
  pass 123 389 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m123 K1.m123 K2.m123 K3.m123 K4.m123

theorem verified : Checked [117, 123] :=
  (Checked.cons pass117 (Checked.cons pass123 Checked.nil))

end
end EPI.Roster.Five.G117
