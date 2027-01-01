import EPI.StripCertificate

/-! Nested exponents for m in [154, 160, 166, 172, 178]. -/
namespace EPI.Roster.Five.G154
open EPI.Packed EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace K0
private def fmt : Layout := ⟨25,10,32767⟩
private def rs := cells 10 12 0x9008007006005004003002001000
private def ts := labels 10 0x28000040302402020040080101c010180300c040140001002

private theorem independent : Independent 4 0 4 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 10 100 0x320ba2ccc82e84a128340d1384c5ccca5317309725e4c931d121a30c90868c09e279f07c3a6b9240001196f5f1831a1970004740070d1d00000000511475b2223000375737712319a98c00bc2a26b2f0a89cc7311946699785400021caf6ff3fbc20ec00fec00013fb00000002e2b8a365cd730028aa2965a615ca8400)
      (by decide +kernel) (by decide +kernel))

theorem m154 : Minor 4 1 0 4 1 2 2 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m160 : Minor 4 4 0 4 2 4 5 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m166 : Minor 4 7 0 4 3 1 8 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m172 : Minor 4 10 0 4 4 3 10 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m178 : Minor 4 13 0 4 5 0 10 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K0

namespace K1
private def fmt : Layout := ⟨25,10,32767⟩
private def rs := cells 10 12 0x9008007006005004003002001000
private def ts := labels 10 0x28010040402403020000080201c020180400c000140101003

private theorem independent : Independent 4 0 4 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 10 100 0x9a8809aa73c02bb9cc80495255f9ba5fa6298a55989ba0300c896fe8940d8004e036fec8320ac80252c4f00000ebbfb71a370019b0025c31f429719b00000c57803a257000006987da3d6e30d8730de54c364795873b4edc0da03ebb60000011e5d79a1700358001785290d5e358000001e50ce126900000652f166e62)
      (by decide +kernel) (by decide +kernel))

theorem m154 : Minor 4 1 0 4 1 3 2 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m160 : Minor 4 4 0 4 2 0 5 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m166 : Minor 4 7 0 4 3 2 8 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m172 : Minor 4 10 0 4 4 4 10 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m178 : Minor 4 13 0 4 5 1 10 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K1

namespace K2
private def fmt : Layout := ⟨25,10,32767⟩
private def rs := cells 10 12 0x9008007006005004003002001000
private def ts := labels 10 0x28020040002404020010080301c030180000c010140201004

private theorem independent : Independent 4 0 4 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 10 100 0x63f8600dfe57b0a2b86f696b2736432773a43cd99b6b861c3ab28027a59d790c2add459f43ce492f60059f7185305404c9bb928718f14b712d088c93cab93240de5599cd6fab282711c4d71d58b17661f8eedd3add0e5fa178e6f74443f6e711a937978260ae4354e1e5b6b3651d9e0619a8bbafb3b9014e0cb5a0469a)
      (by decide +kernel) (by decide +kernel))

theorem m154 : Minor 4 1 0 4 1 4 2 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m160 : Minor 4 4 0 4 2 1 5 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m166 : Minor 4 7 0 4 3 3 8 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m172 : Minor 4 10 0 4 4 0 10 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m178 : Minor 4 13 0 4 5 2 10 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K2

namespace K3
private def fmt : Layout := ⟨25,10,32767⟩
private def rs := cells 10 12 0x9008007006005004003002001000
private def ts := labels 10 0x28030040102400020020080401c040180100c020140301000

private theorem independent : Independent 4 0 4 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 10 100 0xd5e1e3e1433e8c8a833417ec0720dd76a0984c28729b9e0e7d00000925bfb3a49f48e0f4ace04e06ec4c0aac8cf4bc11f93e00000c2de4e2b0b000e60038a76eba5c6cc794d27be1e8bc2400000972310a65c6d0f66d0295c0c7ed25a6ca662d9c2b5ee100000c4dd454f130015700153fb299b62b0598b6cab2614cfb)
      (by decide +kernel) (by decide +kernel))

theorem m154 : Minor 4 1 0 4 1 0 2 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m160 : Minor 4 4 0 4 2 2 5 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m166 : Minor 4 7 0 4 3 4 8 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m172 : Minor 4 10 0 4 4 1 10 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m178 : Minor 4 13 0 4 5 3 10 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K3

namespace K4
private def fmt : Layout := ⟨25,10,32767⟩
private def rs := cells 10 12 0x9008007006005004003002001000
private def ts := labels 10 0x28040040202401020030080001c000180200c030140401001

private theorem independent : Independent 4 0 4 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 10 100 0x8a07019cbcb5619ce8f15f2498a07071219b56acabdc583f1d9b47e32cabac2d823769a9cefc9a3d70bf9cce143875c44b3b335af7885a4105107cc8bd45b2421015b064de420fe2892f0ab62c6e560ebb721e65914a8f8f43580edb6d704b6ac6be1672be737921673cc854dd58f242232189c0d36cf7d495b153c5eb)
      (by decide +kernel) (by decide +kernel))

theorem m154 : Minor 4 1 0 4 1 1 2 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m160 : Minor 4 4 0 4 2 3 5 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m166 : Minor 4 7 0 4 3 0 8 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m172 : Minor 4 10 0 4 4 2 10 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m178 : Minor 4 13 0 4 5 4 10 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K4

theorem pass154 : CheckedAt 154 :=
  pass 154 487 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K3.m154 K4.m154 K0.m154 K1.m154 K2.m154

theorem pass160 : CheckedAt 160 :=
  pass 160 506 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K1.m160 K2.m160 K3.m160 K4.m160 K0.m160

theorem pass166 : CheckedAt 166 :=
  pass 166 525 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K4.m166 K0.m166 K1.m166 K2.m166 K3.m166

theorem pass172 : CheckedAt 172 :=
  pass 172 544 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m172 K3.m172 K4.m172 K0.m172 K1.m172

theorem pass178 : CheckedAt 178 :=
  pass 178 563 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m178 K1.m178 K2.m178 K3.m178 K4.m178

theorem verified : Checked [154, 160, 166, 172, 178] :=
  (Checked.cons pass154 (Checked.cons pass160 (Checked.cons pass166 (Checked.cons pass172 (Checked.cons pass178 Checked.nil)))))

end
end EPI.Roster.Five.G154
