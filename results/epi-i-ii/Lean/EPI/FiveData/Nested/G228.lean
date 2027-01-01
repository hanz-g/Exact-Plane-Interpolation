import EPI.StripCertificate

/-! Nested exponents for m in [228, 234, 240, 246, 252]. -/
namespace EPI.Roster.Five.G228
open EPI.Packed EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace K0
private def fmt : Layout := ⟨25,10,32767⟩
private def rs := cells 14 12 0xd00c00b00a009008007006005004003002001000
private def ts := labels 14 0x28050280002402004030200401c0601c01008060080101803014050140000c0401002

private theorem independent : Independent 6 0 6 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 14 140 0x8735dd867a6aa398573208dbede7b1603fb543cc6164099f2d04eff935c50ede3c1977887ee8d4cd67fd0838e7992252052508958c7f40a01cf6e9801e24058a7dc6ca7a4e90bd54fbf41d0118376c7ec25c6019ef5e4b40036b6d80091c920011300000002ea313399e78f06667754b785f21586cbf3ee451414e382878ae60ee38558fe2c73d9ca74a79f267b49a39a2e01e12e9a5315ce83c90dba02306ab3e0108be1d4d958e9a0f8d14aebb686b306d3ac7a8217eb92d2cf549735feb6b00038758800a6c760004c00000003b1c64e49e026b72dfe4aaf3c3c6a1ac336b964c441550f46df3b5c4e6e1d56a8077fbfa2a9a2b)
      (by decide +kernel) (by decide +kernel))

theorem m228 : Minor 6 0 0 6 1 2 1 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m234 : Minor 6 3 0 6 2 4 5 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m240 : Minor 6 6 0 6 3 1 10 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m246 : Minor 6 9 0 6 4 3 14 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m252 : Minor 6 12 0 6 5 0 14 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K0

namespace K1
private def fmt : Layout := ⟨25,10,32767⟩
private def rs := cells 14 12 0xd00c00b00a009008007006005004003002001000
private def ts := labels 14 0x2806028010240300404020050200001c020080201804014060140100c0500c0001003

private theorem independent : Independent 6 0 6 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 14 140 0x1e34610160ace5d622fdca49a92575aba6cf5e3bc0d6d0e3989740d830e5198210564f43c1b7635f2d3849fa435278fb98194ceea5414df9af277a537fb5e36984873eef435f539c819ff4320cc8fa650c903d614e80a5b93f7c6134da3605fb189c4d5ad179465243f24f66a9649a35a9288f18e6347601f921f375c9261580afb1c17c2e07e1ab86a3f78f9ac141642e0d648050f5998cefb5ead8c9468b01f0b0c3d9633d902fa0a9fcc19b60539081acc91c619542d7c397e157aa7200d131c1baa85a57f7d0869ca0b6c9bf5affba74cec40893f6a4fe7d58175364cf3e39f1fd92954951b8333a0e461de93039367e6c0e55)
      (by decide +kernel) (by decide +kernel))

theorem m228 : Minor 6 0 0 6 1 3 1 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m234 : Minor 6 3 0 6 2 0 6 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m240 : Minor 6 6 0 6 3 2 10 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m246 : Minor 6 9 0 6 4 4 14 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m252 : Minor 6 12 0 6 5 1 14 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K1

namespace K2
private def fmt : Layout := ⟨25,10,32767⟩
private def rs := cells 14 12 0xd00c00b00a009008007006005004003002001000
private def ts := labels 14 0x2802024040040500400020060200101c030080301805018000140200c0600c0101004

private theorem independent : Independent 6 0 6 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 14 140 0xd06880c329b6ad5ede4f5b87e78bea2af2b078b327c63b14bd73bb691e6d16a8feea2445fb6a70cec1a481c15bf5684ee6f4652d07fd93a0cb43e0a89bf7819ca055453b19260cd35673d4bb049b3a57a869bf27b8f525c500524d677ce05882876811c27de2b537f630af39633973e447e495732a337e6a13928621cf170de6eb8362b7b36b84f36d7d7a95993e5d0582908f0a01c681af3c5744b2ee3638c278d5458c2db4d3c3c14ac3c815cd2fce940d098d32ee1d93ab9771165da0740b54d51559c669a66d4fd2bf916f4ec4db28d7e4e6bb277624fe010141ce954a606c1770ec14e468a388578c58e7075504412c74e10d)
      (by decide +kernel) (by decide +kernel))

theorem m228 : Minor 6 0 0 6 1 4 1 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m234 : Minor 6 3 0 6 2 1 6 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m240 : Minor 6 6 0 6 3 3 10 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m246 : Minor 6 9 0 6 4 0 14 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m252 : Minor 6 12 0 6 5 2 14 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K2

namespace K3
private def fmt : Layout := ⟨25,10,32767⟩
private def rs := cells 14 12 0xd00c00b00a009008007006005004003002001000
private def ts := labels 14 0x2803024050240000406004010200201c040080401806018010140300c020100501000

private theorem independent : Independent 6 0 6 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 14 140 0xf6bb3c6f2b0da95a2c95c675cf2c5c838bba59b599ab83a668eddecaa7a00ff66dd89f000005f0310025394edf5f163d2edf58c3133c767f883c8112867e5f2fa5e7682bac3cf513146957f104b31eed7fee2a567f2dd41000003e8870010fbba68c0c00001950037609fbb015efdb20fe934015b040ee4c014f28bfb6c3797b6a8e4bcece4e8483793de4ee000007f108001d9767817f16a83b815a9083105c6efb5d8881798611a9db6ad19b6ca94e8fe6b2f40ff8188526bfb095fee20bc1c00000de09d0018f9ba2621400001d700360e736778e7a67506e232432d88e3be09583b160d0311cf7b5e1109761c472e660d99d21)
      (by decide +kernel) (by decide +kernel))

theorem m228 : Minor 6 0 0 6 1 0 2 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m234 : Minor 6 3 0 6 2 2 6 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m240 : Minor 6 6 0 6 3 4 9 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m246 : Minor 6 9 0 6 4 1 14 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m252 : Minor 6 12 0 6 5 3 14 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K3

namespace K4
private def fmt : Layout := ⟨25,10,32767⟩
private def rs := cells 14 12 0xd00c00b00a009008007006005004003002001000
private def ts := labels 14 0x28040240602401004020200301c0501c000080500800018020140400c030100601001

private theorem independent : Independent 6 0 6 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 14 140 0x86ad5beb4f587bb365fbbf3af21ade3d45ceb58d67e5757c8494cef8c8f345187c6036898cea925c089c4bedc0f6bac12d9b4b93c888904eca155f909e6f334353c7b22818e8c0380beb4aac1356d84809de33b168cc07300a5b4800768e80c409b07346b02b77cf20ef307c152573f9f9c92c8fff71809bea68649bfcbe2cbcb611c34b01c2696b2ea4d9b251f953090e2fd3d4d7e36c87da072a8031ab657f8b32406bae72eb1fbe98588a24a9ff2ded4975a0b060500c431b574058121d4a1672a51b9a589883c3117a5d53c8ce6191a3b6c022df44f4ec9cd192bde63e365915e144feb28b72e911598c8174f33af836124aee)
      (by decide +kernel) (by decide +kernel))

theorem m228 : Minor 6 0 0 6 1 1 2 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m234 : Minor 6 3 0 6 2 3 5 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m240 : Minor 6 6 0 6 3 0 10 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m246 : Minor 6 9 0 6 4 2 14 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m252 : Minor 6 12 0 6 5 4 14 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K4

theorem pass228 : CheckedAt 228 :=
  pass 228 721 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K3.m228 K4.m228 K0.m228 K1.m228 K2.m228

theorem pass234 : CheckedAt 234 :=
  pass 234 740 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K1.m234 K2.m234 K3.m234 K4.m234 K0.m234

theorem pass240 : CheckedAt 240 :=
  pass 240 759 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K4.m240 K0.m240 K1.m240 K2.m240 K3.m240

theorem pass246 : CheckedAt 246 :=
  pass 246 778 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m246 K3.m246 K4.m246 K0.m246 K1.m246

theorem pass252 : CheckedAt 252 :=
  pass 252 797 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m252 K1.m252 K2.m252 K3.m252 K4.m252

theorem verified : Checked [228, 234, 240, 246, 252] :=
  (Checked.cons pass228 (Checked.cons pass234 (Checked.cons pass240 (Checked.cons pass246 (Checked.cons pass252 Checked.nil)))))

end
end EPI.Roster.Five.G228
