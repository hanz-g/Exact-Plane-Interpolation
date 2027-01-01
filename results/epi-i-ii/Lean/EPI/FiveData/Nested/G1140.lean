import EPI.StripCertificate

/-! Nested exponents for m in [1140]. -/
namespace EPI.Roster.Five.G1140
open EPI.Packed EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace K0
private def fmt : Layout := ⟨24,10,16383⟩
private def rs := cells 7 12 0x6005004003002001000
private def ts := labels 7 0x1e00019000140000f0000a0000500000

private theorem independent : Independent 30 0 30 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 7 70 0x3da0dee567047ea8e011b05fcd83b42767b57fef6775d313f309d685d2b6707df31546b15296a6c27203e4462f176c7be4ae1f0c683c75f524591308ee5)
      (by decide +kernel) (by decide +kernel))

theorem m1140 : Minor 30 0 0 30 5 0 7 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K0

namespace K1
private def fmt : Layout := ⟨24,10,16383⟩
private def rs := cells 6 12 0x5004003002001000
private def ts := labels 6 0x1a00015000100000b0000600001

private theorem independent : Independent 30 0 30 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 6 60 0x73bd095f1d670c5105593c2f4dc9ca92b40944c416000442dd25bf29b8b7498c0b9ec7ccef39621749a5871090)
      (by decide +kernel) (by decide +kernel))

theorem m1140 : Minor 30 0 0 30 5 1 6 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K1

namespace K2
private def fmt : Layout := ⟨24,10,16383⟩
private def rs := cells 6 12 0x5004003002001000
private def ts := labels 6 0x1b00016000110000c0000700002

private theorem independent : Independent 30 0 30 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 6 60 0x9af19fc7a15254583ba9491184fb84b06883ac7c508c053a02a16ecacd57265848eb997fc446262bff397bb32)
      (by decide +kernel) (by decide +kernel))

theorem m1140 : Minor 30 0 0 30 5 2 6 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K2

namespace K3
private def fmt : Layout := ⟨24,10,16383⟩
private def rs := cells 6 12 0x5004003002001000
private def ts := labels 6 0x1c00017000120000d0000800003

private theorem independent : Independent 30 0 30 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 6 60 0x870a1691d63d9618f686d6434a75259385c1a58802a3cee69b2d5ca10fb6e462a611ceef9af6d92b9523b5544a)
      (by decide +kernel) (by decide +kernel))

theorem m1140 : Minor 30 0 0 30 5 3 6 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K3

namespace K4
private def fmt : Layout := ⟨24,10,16383⟩
private def rs := cells 6 12 0x5004003002001000
private def ts := labels 6 0x1d00018000130000e0000900004

private theorem independent : Independent 30 0 30 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 6 60 0xd096583e8b177770c13931ed9f18ca16919404ac5802f73f729ac757003a6ce69ec08e2bcd3ae00eb662448b9f)
      (by decide +kernel) (by decide +kernel))

theorem m1140 : Minor 30 0 0 30 5 4 6 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K4

theorem pass1140 : CheckedAt 1140 :=
  pass 1140 3605 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m1140 K1.m1140 K2.m1140 K3.m1140 K4.m1140

theorem verified : Checked [1140] :=
  (Checked.cons pass1140 Checked.nil)

end
end EPI.Roster.Five.G1140
