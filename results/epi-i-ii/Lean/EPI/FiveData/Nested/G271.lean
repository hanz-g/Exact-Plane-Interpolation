import EPI.StripCertificate

/-! Nested exponents for m in [271]. -/
namespace EPI.Roster.Five.G271
open EPI.Packed EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace K0
private def fmt : Layout := ⟨24,10,16383⟩
private def rs := cells 5 12 0x5003002001000
private def ts := labels 5 0x80600801004030000500000

private theorem independent : Independent 6 (-1) 6 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 5 50 0x5f24a5f000188ac8092c42342ab63aa95151aa935f459f8800ef40010000)
      (by decide +kernel) (by decide +kernel))

theorem m271 : Minor 6 2 (-1) 6 5 0 5 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K0

namespace K1
private def fmt : Layout := ⟨23,10,8191⟩
private def rs := cells 4 12 0x3002001000
private def ts := labels 4 0x802004040000600001

private theorem independent : Independent 6 (-1) 6 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 4 40 0x1aa19e1e12f2bdba8c0061a426f86cfc3e398800)
      (by decide +kernel) (by decide +kernel))

theorem m271 : Minor 6 2 (-1) 6 5 1 4 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K1

namespace K2
private def fmt : Layout := ⟨23,10,8191⟩
private def rs := cells 4 12 0x3002001000
private def ts := labels 4 0x803004050040000002

private theorem independent : Independent 6 (-1) 6 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 4 40 0xe140fb56322f6d662b2558cdf39077b281400000)
      (by decide +kernel) (by decide +kernel))

theorem m271 : Minor 6 2 (-1) 6 5 2 4 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K2

namespace K3
private def fmt : Layout := ⟨23,10,8191⟩
private def rs := cells 4 12 0x3002001000
private def ts := labels 4 0x804004060040100003

private theorem independent : Independent 6 (-1) 6 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 4 40 0xabbba1cf54a053b8af9d42b667dcbf000002b7c9)
      (by decide +kernel) (by decide +kernel))

theorem m271 : Minor 6 2 (-1) 6 5 3 4 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K3

namespace K4
private def fmt : Layout := ⟨23,10,8191⟩
private def rs := cells 4 12 0x3002001000
private def ts := labels 4 0x805008000040200004

private theorem independent : Independent 6 (-1) 6 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 4 40 0xdcee0d38e50001d2b905efe9fa9982002296a6d3)
      (by decide +kernel) (by decide +kernel))

theorem m271 : Minor 6 2 (-1) 6 5 4 4 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K4

theorem pass271 : CheckedAt 271 :=
  pass 271 857 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m271 K1.m271 K2.m271 K3.m271 K4.m271

theorem verified : Checked [271] :=
  (Checked.cons pass271 Checked.nil)

end
end EPI.Roster.Five.G271
