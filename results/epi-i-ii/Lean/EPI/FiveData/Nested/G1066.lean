import EPI.StripCertificate

/-! Nested exponents for m in [1066]. -/
namespace EPI.Roster.Five.G1066
open EPI.Packed EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace K0
private def fmt : Layout := ⟨25,10,32767⟩
private def rs := cells 12 12 0xb00a009008007006005004003002001000
private def ts := labels 12 0x41c00417004120040d004080040300019000140000f0000a0000500000

private theorem independent : Independent 28 0 28 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 12 120 0xac5f8304918bdf67a98cbab295e6d339a7c74fd1d968f0aae9c209842eadb4d0a9f9148e02d8d308aedc7d71ce4bec0721782404954cb866b1228be308bb1fe72b66bf025d69e90a4d0da7fbf8a95cdc39f1696f89370c3650bfcd1957df7aa70b544c3d5ed0b8bff064a1c1ed7f8dfe3f91210700227b569c9a93d1b63c907670456958b3030c766ac8d572cdeda07f37c7b6852161df314aad975264548deafddbcdb6704b4fe6a329ca020e6a910ee1adecb4)
      (by decide +kernel) (by decide +kernel))

theorem m1066 : Minor 28 1 0 28 5 0 12 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K0

namespace K1
private def fmt : Layout := ⟨25,10,32767⟩
private def rs := cells 11 12 0xa009008007006005004003002001000
private def ts := labels 11 0x418004130040e00409004040001a00015000100000b0000600001

private theorem independent : Independent 28 0 28 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 11 110 0x2c49b8e5b779617710854bb20961a1c1f0b8150fa4b3180e3e89088548dc4b034d8ad39691ab53d4c60d6f394d29ebc84cdfe4eaa94e36814766312f928ba03ffc4c038dac9a6ee46b06b09f27762ea2fd4a429c304cdef6b3e6bda93a809eb99937bf30e878c8572c2293c96180d54410b21c387f33e3139b0eb99940979d4e8b48193e21b35d18392d9cf6528dc4d9b57ee8bb7255dd8)
      (by decide +kernel) (by decide +kernel))

theorem m1066 : Minor 28 1 0 28 5 1 11 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K1

namespace K2
private def fmt : Layout := ⟨25,10,32767⟩
private def rs := cells 12 12 0xb00a009008007006005004003002001000
private def ts := labels 12 0x419004140040f0040a00405004000001b00016000110000c0000700002

private theorem independent : Independent 28 0 28 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 12 120 0xfe1c833a589871079fee0415c0849d99380259668df68820c377bf3cde5e95a9fc51aad09891626285b157d96f3cd29fb207dabaae94bd2add1d2b66b11943cc120da3bafc808df9b703cd2e84b9aca926df8dc91fb8b6ac659b0704837d51da1ad022688103d4f0296d4dd303c6d015c8091ec4da026657bde5546a681b16f4155a4481a393872492a1d5f36d6b89078f959dd6963ff70fd0427fa234d00d7022cfe7ca4d2e6f8625a3244a254456f7510035cc)
      (by decide +kernel) (by decide +kernel))

theorem m1066 : Minor 28 1 0 28 5 2 12 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K2

namespace K3
private def fmt : Layout := ⟨25,10,32767⟩
private def rs := cells 12 12 0xb00a009008007006005004003002001000
private def ts := labels 12 0x41a00415004100040b00406004010001c00017000120000d0000800003

private theorem independent : Independent 28 0 28 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 12 120 0x8cb2005b086eb4e1258663858ea1885fb5fdad587e0dfc45dda85087390e0830a86bf90e9ff2b0b8498db3067e7527c893909519252d352a326e5aed28df3a8ce4d0b080516c3a5ba28692f8215373d1fedb2b44fff9f172b3c29fafa4b3485e603f6790d1132b34841d2b5f7bbe663a4ca78fcfc5721a0d4a366d36895e8d804effb69291fbcaddb780d28ad1b3bb15e4179b6a1390152112154d7052117df6a17e98db9ca0a3b4909153c12dc21bada02cd7f7)
      (by decide +kernel) (by decide +kernel))

theorem m1066 : Minor 28 1 0 28 5 3 12 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K3

namespace K4
private def fmt : Layout := ⟨25,10,32767⟩
private def rs := cells 11 12 0xa009008007006005004003002001000
private def ts := labels 11 0x41b00416004110040c004070040200018000130000e0000900004

private theorem independent : Independent 28 0 28 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 11 110 0x3e97ebaa2e3684af33f0330aa15f191f561670aa2f17f0cbdae440d9d9e18139971a3a984526bcda1859c6588d21a9eeb570f393f3a8b55b92a6c129716edf869ddc1e6ce555e90049c09c6a744e5b5beac3674b609753f0aa21ef25f520cb5a4f0d515728dfdf76cd9bc271546e15978b74ec7b1165ffaefba15e94c8d1e0ed4b34d9558a333b72e7ecd3dbb70d62808f1fb42e7996918)
      (by decide +kernel) (by decide +kernel))

theorem m1066 : Minor 28 1 0 28 5 4 11 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K4

theorem pass1066 : CheckedAt 1066 :=
  pass 1066 3371 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m1066 K1.m1066 K2.m1066 K3.m1066 K4.m1066

theorem verified : Checked [1066] :=
  (Checked.cons pass1066 Checked.nil)

end
end EPI.Roster.Five.G1066
