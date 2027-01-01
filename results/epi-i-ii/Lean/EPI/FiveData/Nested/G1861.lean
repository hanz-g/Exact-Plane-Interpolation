import EPI.StripCertificate

/-! Nested exponents for m in [1861]. -/
namespace EPI.Roster.Five.G1861
open EPI.Packed EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace K0
private def fmt : Layout := ⟨25,10,32767⟩
private def rs := cells 11 12 0xa009008007006005004003002001000
private def ts := labels 11 0x320002d00028000230001e00019000140000f0000a0000500000

private theorem independent : Independent 50 1 49 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 11 110 0x10d2eda0ebe85ba801b60a83a52404d18c06964362d10d3f4ea6e5eee0f1d3dc36384428fde817e3063c8af32f0e996d469722c11400a773eabf136089047c46e652f145a9b3f7c556e1a670ec57c3472e9eb94f83c3d8d8bf7f3bc6fd658aa765bc0b0701889c09860076b4af9d77659767988c2c280b2bcbef268d03bf5023ee706ed21774f188d0e3f3eba15f221443fbbdbe32583d1)
      (by decide +kernel) (by decide +kernel))

theorem m1861 : Minor 50 0 1 49 5 0 11 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K0

namespace K1
private def fmt : Layout := ⟨25,10,32767⟩
private def rs := cells 10 12 0x9008007006005004003002001000
private def ts := labels 10 0x2e00029000240001f0001a00015000100000b0000600001

private theorem independent : Independent 50 1 49 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 10 100 0x9e7be5357e006ff6f79590ab4adb2298708b7ceb8faf81cdf4a492cc1c61fa24dda721371d834acc9c3fc39143595b58ac6c35caea3e2e71468eb4fc56437d8c7964aa18eb8ae7d1a006e86160b2becf92c8fb0bd888d7211bc73ebc6960c9cc01c67c1f6c8e1b9813bc431c679bcb9df34fb7c9ace444a043b9f32825)
      (by decide +kernel) (by decide +kernel))

theorem m1861 : Minor 50 0 1 49 5 1 10 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K1

namespace K2
private def fmt : Layout := ⟨25,10,32767⟩
private def rs := cells 10 12 0x9008007006005004003002001000
private def ts := labels 10 0x2f0002a00025000200001b00016000110000c0000700002

private theorem independent : Independent 50 1 49 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 10 100 0xb5c0b1713a9978ae3051dbac28f453d7009805b9e73eff02bf4c3f61bdb9040b00f8d6124d16dc7437dee824ad880ff2f518761962496f1647edb2e76ceb642d2fd9545dc32a9df6f69a705b67372052500400258a932dceb9042332b25c92a8a80a27ceae43b3cbed86007c39df6e5b8d7cb0d4a0f1de749ffc07b58f)
      (by decide +kernel) (by decide +kernel))

theorem m1861 : Minor 50 0 1 49 5 2 10 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K2

namespace K3
private def fmt : Layout := ⟨25,10,32767⟩
private def rs := cells 10 12 0x9008007006005004003002001000
private def ts := labels 10 0x300002b00026000210001c00017000120000d0000800003

private theorem independent : Independent 50 1 49 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 10 100 0x4434d9031922972658bcd9b704a0d9791fffe7ac3c28716ad80201cc664119e6b64704c0562ec9a4cc1484dd9e0d53c410af014e7d88a4b38ac5b39647781f06013814f751e3f834113d291571415a0e6eedf2b9623240f78f0d40a032ebb35861cae7e8fea3eb06fc329a7721a820c6e084da55d9eba7d7f5f3ffc00a)
      (by decide +kernel) (by decide +kernel))

theorem m1861 : Minor 50 0 1 49 5 3 10 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K3

namespace K4
private def fmt : Layout := ⟨25,10,32767⟩
private def rs := cells 10 12 0x9008007006005004003002001000
private def ts := labels 10 0x310002c00027000220001d00018000130000e0000900004

private theorem independent : Independent 50 1 49 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 10 100 0xd533989dc516cb6b27034be7c56b27cf99b07fe31fcdc1c7f320af146f4afab455eb3fdc6efdbc14eb554e59ea48d2e3a4457020f8562ec1c0c6308eae93a53e9a86bbf1e62a728c9aa66db9bd4879abeb68257d72cc78e1d4b77c2bb71ba2d01d8675f7be623f74aef1cd77a7981a6b43cfe38e83f8de08e937e49883)
      (by decide +kernel) (by decide +kernel))

theorem m1861 : Minor 50 0 1 49 5 4 10 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K4

theorem pass1861 : CheckedAt 1861 :=
  pass 1861 5885 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m1861 K1.m1861 K2.m1861 K3.m1861 K4.m1861

theorem verified : Checked [1861] :=
  (Checked.cons pass1861 Checked.nil)

end
end EPI.Roster.Five.G1861
