import EPI.StripCertificate

/-! Nested exponents for m in [203, 209, 215, 221]. -/
namespace EPI.Roster.Five.G203
open EPI.Packed EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace K0
private def fmt : Layout := ⟨25,10,32767⟩
private def rs := cells 16 12 0xf00e00d00c00b00a009008007006005004003002001000
private def ts := labels 16 0x300102c0300806008010280502800024020200401c0601c010180301405014000100200c04

private theorem independent : Independent 6 1 5 3 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 16 160 0x52df5c37532065e7cb330126f84ad015c3f31bbeefceb0bd3c0ded8559ea586e4ec58802890e8f1b0017c00273002819c039f118ddd0002258aed448003296a0bc003298b1d17462cc09f6c08bcd0741000000005d000006a3023ee5500000003a045ee6003c41c9fc003c43df06c18f7c49d6c49fc80601002dd00069001201be2b74b8e0d400f23947c20d00296002e700167323e805735b20004d5165c68c003425db1400342cbcce33b2f9236a923143a4e900000001e300000ca27f5f8d5000000021a6b25100014f56b70001436b23c8cdad017ad02b7519460035c0002e000a16e4a3d6a442a800d4fcfc5ce68dbdee466f0fb300bf665ef981e084f7b0c21a19f54e7ab0321b01911f7c9f2d9e238745e57883b02a3054f90f970c9b8a6afa14795809b6654ea58d0d34fa80719f57212945927e922e66e6bc29bbc7)
      (by decide +kernel) (by decide +kernel))

theorem m203 : Minor 6 7 1 5 0 4 11 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m209 : Minor 6 10 1 5 1 1 15 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m215 : Minor 6 13 1 5 2 3 15 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m221 : Minor 6 16 1 5 3 0 16 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K0

namespace K1
private def fmt : Layout := ⟨25,10,32767⟩
private def rs := cells 16 12 0xf00e00d00c00b00a009008007006005004003002001000
private def ts := labels 16 0x10340502c0400802028060280102403020050200001c020180401406014010100300c0500c00

private theorem independent : Independent 6 1 5 3 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 16 160 0x944a42cd255d619e6651f650527d76b736d86066577abe39622000aefe14b8146d013d0f9c45fb1000000e181c37d0be5dd7b54a7f8860c41031ece4000002db1cd79dec40608d941cb5709cd97c1c2e000006fae02ff8d5ec37c3b5df8a39cac885134000000177090ec79ad0268931258694411d5a5530000006401a4615a31677b65b2b358e8feef79bad0000073f54378303eceea004e18ac92f2de8f608000008869bb6b7f53ecca0729121c44addd115fc000009d10235a9f48f2aca4413d3dc9b1a97da2e000004669ccea46aa5b98caf5cd4581419d934ac00000af71cc741f71f35d9be5eb7735fcd89784038923aea41626271126800d7b9c96b4b836c3163f3e37a4dbe66a5ffa12e57ceb287d501049d55ff7dad458f506aaf66d719b77adf6290dcb6a2743142ce8b05dcee212d5c9cdf588589f080da01a6e0)
      (by decide +kernel) (by decide +kernel))

theorem m203 : Minor 6 7 1 5 0 0 12 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m209 : Minor 6 10 1 5 1 2 14 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m215 : Minor 6 13 1 5 2 4 15 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m221 : Minor 6 16 1 5 3 1 16 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K1

namespace K2
private def fmt : Layout := ⟨25,10,32767⟩
private def rs := cells 16 12 0xf00e00d00c00b00a009008007006005004003002001000
private def ts := labels 16 0x4000300302c0502c00008030280202404020060200101c030180501800014020100400c0600c01

private theorem independent : Independent 6 1 5 3 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 16 160 0x2fc9045c4d573f1ecc238af1aa6e31d5b10cfedd1cb12676b0a39e58ff080516199de1c96af48045003d709996760354d4fd04cc6c922dc6f9cc4e25003bc107dfb791adcf8b20139911ae73d50cb51f000000029c00026f5d6100000003bc30f3a104000022f738f637b565fa30fda7a62aad9b1e73eb1f00086dde98af0bd756d09a5e4eb4f38924fa5141002496d3099e6c444d1a5a98743311f3da8dbd84001f4825ebc6a2b2b7370023b70830af72e77ce3000000028300071e317a00000000b676e22d1c000027d6038227934551f030d6c738c4a2905e9f5f0030f3babdbc5020542920a893cbb1ae9560e50c43db6ccd97cf4b5000076573392281d11701f789c9f8f9a58f92b3029b6891b3ca6b1489bf77e287bab96833c711b1ff56934a18d40fecc791a35de6f29764386ba3eb7c0e7f36362e9caabf2fa46c32)
      (by decide +kernel) (by decide +kernel))

theorem m203 : Minor 6 7 1 5 0 1 11 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m209 : Minor 6 10 1 5 1 3 15 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m215 : Minor 6 13 1 5 2 0 16 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m221 : Minor 6 16 1 5 3 2 16 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K2

namespace K3
private def fmt : Layout := ⟨25,10,32767⟩
private def rs := cells 16 12 0xf00e00d00c00b00a009008007006005004003002001000
private def ts := labels 16 0x4010300402c0602c01008040280302405024000200201c04018060180101403010050100000c02

private theorem independent : Independent 6 1 5 3 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 16 160 0x4ad9e044fa48a261c87efe331fadb30aaf5ccc3b0453b8cdda2907a092208a2101c312678b0f784f00131b31dc38642f72283afa051c922aac131e55000bbd080e8cd2db0b3b61de554c5ed045e9237f001ec8478a4e525d2ef963036cfc2fe7c2fecf0e0020e7bd77d512d565a38c484e8815f4c155e32e00136b1fcc2462a8130ac508f535ed37d3136e9100157a9a809fb249590dbf7711ff27c25ca57c20000e1c717dfb5af3473308ce6ef96e4856e60a8b0030e3bcaa11bafe8453926bfa7e28eaa2810776000c9cd2ea145bdd4f41d2b2c90293b5293b58d6000eac4eef550662a0e3436cdcf62e079b1ea2febc8ae2a9863edb8da66bfe4ecc9b620d691fa663db67394e26bca7725f796058c5106e374704cb57a26692cdd95df1bc6d2fe30e20669bf15f6743c3395c04a1143d1a4bb003cac74e69900d19b48d43)
      (by decide +kernel) (by decide +kernel))

theorem m203 : Minor 6 7 1 5 0 2 11 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m209 : Minor 6 10 1 5 1 4 15 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m215 : Minor 6 13 1 5 2 1 16 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m221 : Minor 6 16 1 5 3 3 16 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K3

namespace K4
private def fmt : Layout := ⟨25,10,32767⟩
private def rs := cells 15 12 0xe00d00c00b00a009008007006005004003002001000
private def ts := labels 15 0x300002c0200805008000280402406024010200301c0501c000180201404010060100100c03

private theorem independent : Independent 6 1 5 3 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 15 150 0x148d10bc422e7fc3997e77955db67146c899114b1dff440087ad10d800f1ecc815f84c42c002616712c0019c9866ec7a6eb053c4f2c14b1a5450c100000cf2e9000000013b133b1b08000000dfc013003f0034b3a5cb333730cc0cd04fd72b7615780027350e20001d4add849cd429f0033f11c29003b62f9bd00240dad23b6892f50009ed8249c0060a7b7087970bb512048ed5276bf6472c00002322640000000f8c4eebc1a0000031b3709c00cdcc6654d3654d5ca32835427ebd8aed536000489cd37002c6eda9a58c47b1c00fdfa3785344e1bf3f1908ae4095067762331c5b467bf9f03ec366d4421a61d715194057741fb3212070f6ba48fb5a62c55e62f53f25f0f885e1113714be9df5e2f35c974ec640927de182c)
      (by decide +kernel) (by decide +kernel))

theorem m203 : Minor 6 7 1 5 0 3 11 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m209 : Minor 6 10 1 5 1 0 15 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m215 : Minor 6 13 1 5 2 2 15 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m221 : Minor 6 16 1 5 3 4 15 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K4

theorem pass203 : CheckedAt 203 :=
  pass 203 642 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K1.m203 K2.m203 K3.m203 K4.m203 K0.m203

theorem pass209 : CheckedAt 209 :=
  pass 209 661 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K4.m209 K0.m209 K1.m209 K2.m209 K3.m209

theorem pass215 : CheckedAt 215 :=
  pass 215 680 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m215 K3.m215 K4.m215 K0.m215 K1.m215

theorem pass221 : CheckedAt 221 :=
  pass 221 699 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m221 K1.m221 K2.m221 K3.m221 K4.m221

theorem verified : Checked [203, 209, 215, 221] :=
  (Checked.cons pass203 (Checked.cons pass209 (Checked.cons pass215 (Checked.cons pass221 Checked.nil))))

end
end EPI.Roster.Five.G203
