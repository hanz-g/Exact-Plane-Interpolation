import EPI.StripCertificate

/-! Nested exponents for m in [129, 135, 141, 147]. -/
namespace EPI.Roster.Five.G129
open EPI.Packed EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace K0
private def fmt : Layout := ⟨25,10,32767⟩
private def rs := cells 12 12 0xb00a009008007006005004003002001000
private def ts := labels 12 0x30010080102c0302800024020200401c0101803014000100200c04

private theorem independent : Independent 4 1 3 3 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 12 120 0x52e092055a3678dccaa5a5308d61b6eff570dc9b078a7b0f178b37c52fc300141002bcae000514c8cd48500378000000000053d5f53c000022de822d00048003b57740088084de428003d500024003d9d14002e3911b3e9000140000000000f1c6cf1c00003445cb440024f001ae5bc00a3820f75ee0020f8da600f8450b8a8f549c10583a400af54e91b2c3ca630efd33bd8a5e4c242a344971c8c6d9872fd957dba2564d0d3ee9f773d6dabaee261a3db41d89)
      (by decide +kernel) (by decide +kernel))

theorem m129 : Minor 4 8 1 3 0 4 9 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m135 : Minor 4 11 1 3 1 1 11 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m141 : Minor 4 14 1 3 2 3 11 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m147 : Minor 4 17 1 3 3 0 12 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K0

namespace K1
private def fmt : Layout := ⟨25,10,32767⟩
private def rs := cells 12 12 0xb00a009008007006005004003002001000
private def ts := labels 12 0x1038030080202c0402801024030200001c0201804014010100300c00

private theorem independent : Independent 4 1 3 3 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 12 120 0x944a48b18e91838d71d8d4946be27e577ab4759086d67a1ce483a9da34e1000006c408a1e442a908ccac1034d700000d8633f6feb53d971207f1db4300000fab1fe1c1115f4a0ff771dd9f00000b95ea93d1dd93576b6081049700000f38064f55cabd0afbfb41961500000959e51d976076b2231728538e3892392a1dd83f52d5c76a3965dad0f3e37c385178de9fa979e5df3927267dad49b211dcae7b8a7c45c03b791d42ce8d43839e11730b08f3b121d0e2)
      (by decide +kernel) (by decide +kernel))

theorem m129 : Minor 4 8 1 3 0 0 9 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m135 : Minor 4 11 1 3 1 2 10 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m141 : Minor 4 14 1 3 2 4 11 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m147 : Minor 4 17 1 3 3 1 12 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K1

namespace K2
private def fmt : Layout := ⟨25,10,32767⟩
private def rs := cells 12 12 0xb00a009008007006005004003002001000
private def ts := labels 12 0x400030030080302c0002802024040200101c0301800014020100400c01

private theorem independent : Independent 4 1 3 3 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 12 120 0x2fda7f343a526941eb69f72ab5486c1c8b2caf5202684fb3ed2836a33ba50000004eec00111ba514df000207ea000000033e5fb3e000001037d1000000000b3ecb0013286de211c00ed92e000005b07600387b19377c0008369100000000baa24ba000005455b54400000006a89800365875e07f4008025343cecb78d14606a8c0e3ebff503be8c9dfb1d4cfe486f492fb3bd1a4985fba9a580301664ba1636081e592782cf2a84d598ed13d27cdf1769c009368)
      (by decide +kernel) (by decide +kernel))

theorem m129 : Minor 4 8 1 3 0 1 9 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m135 : Minor 4 11 1 3 1 3 11 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m141 : Minor 4 14 1 3 2 0 12 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m147 : Minor 4 17 1 3 3 2 12 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K2

namespace K3
private def fmt : Layout := ⟨25,10,32767⟩
private def rs := cells 12 12 0xb00a009008007006005004003002001000
private def ts := labels 12 0x401030040080402c0102803024000200201c0401801014030100000c02

private theorem independent : Independent 4 1 3 3 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 12 120 0x4adaf0c67148729fe872efd1382a550476eeb17f3e6e317b87b1a9a7d72d000002ef891d128002d5b5927d080000000adc00003644cb6400000ade8c00000d1f6a24e59001a40d3c92d8000000095de48641c003e109bd769800000003040000037e3c37000003067b00000dca955a29c00161a097b22c00bc958a7f0be72403735d3cd3886a8edb4c9eea1fc555f87451d16739ed46a271cfacccd1aa2bec193db63e6783396e84f35a92a027775de2fd133950)
      (by decide +kernel) (by decide +kernel))

theorem m129 : Minor 4 8 1 3 0 2 9 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m135 : Minor 4 11 1 3 1 4 11 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m141 : Minor 4 14 1 3 2 1 12 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m147 : Minor 4 17 1 3 3 3 12 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K3

namespace K4
private def fmt : Layout := ⟨25,10,32767⟩
private def rs := cells 11 12 0xa009008007006005004003002001000
private def ts := labels 11 0x30000080002c0202804024010200301c0001802014040100100c03

private theorem independent : Independent 4 1 3 3 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 11 110 0x20b420b42a955ee66b27636a0d7013800003af975a0b680048fc10f2eb00224bac00001a42d5a400000fa400000144a6d444000bb6037e94800000ad450eb5d10022cfe005eb00028bac000007007d700000019a0000098cd9c9323000da7d60892d3411c05bd5c2e4c95aaf3853568f019746cf224ebc2c088bc3051b8f6895c6f0c8d82cda650a829f1e4bd001fa8546251d06ab7c535)
      (by decide +kernel) (by decide +kernel))

theorem m129 : Minor 4 8 1 3 0 3 9 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m135 : Minor 4 11 1 3 1 0 11 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m141 : Minor 4 14 1 3 2 2 11 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m147 : Minor 4 17 1 3 3 4 11 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K4

theorem pass129 : CheckedAt 129 :=
  pass 129 408 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K1.m129 K2.m129 K3.m129 K4.m129 K0.m129

theorem pass135 : CheckedAt 135 :=
  pass 135 427 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K4.m135 K0.m135 K1.m135 K2.m135 K3.m135

theorem pass141 : CheckedAt 141 :=
  pass 141 446 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m141 K3.m141 K4.m141 K0.m141 K1.m141

theorem pass147 : CheckedAt 147 :=
  pass 147 465 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m147 K1.m147 K2.m147 K3.m147 K4.m147

theorem verified : Checked [129, 135, 141, 147] :=
  (Checked.cons pass129 (Checked.cons pass135 (Checked.cons pass141 (Checked.cons pass147 Checked.nil))))

end
end EPI.Roster.Five.G129
