import EPI.StripCertificate

/-! Nested exponents for m in [308, 314, 320, 326]. -/
namespace EPI.Roster.Five.G308
open EPI.Packed EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace K0
private def fmt : Layout := ⟨26,10,65535⟩
private def rs := cells 18 12 0x1101000f00e00d00c00b00a009008007006005004003002001000
private def ts := labels 18 0x500000024070240202004004080040301c0601c01018080180300806008010140501400010070100200c04

private theorem independent : Independent 8 0 8 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 18 180 0xf3ee84bae89f5aeefadbf2bee4570019f1451590e3bc92b51cce9d3f2431dbf47ee3b4c401baa71923a1f28e457a7217c909057df7632b1262f9ba80557a0d57f1066f2066e19cf66f761331154ea6a1e76d5b5a0801411284dafd8b2984f0cf30b1a239727e290fc1ddfd9b5e2a4846ae054ceeee7938cd889d82d4865a151c08de28709f1007e058381231b33c85b57f76b8145fe6ce5cfda6949ec89edeab3e0a7943d4c2bf0bb79dfac970a57ad671ef86184d7484e8e38724256b0c345857dc928a00a3f3a3024bf910fcd73f3840659ab88f2f66c7b7b4cf9c0cd435c6b5982b14cb60f94ec0b0f07d2107218be6d8e19ae7ee115d6e4b2842308ecb296fde6ab274c3af7d6f87a2ec51aba29bd0792c01d822151abfe9696222c4446b3293919b6a8e84a061ea30c11da9c58bb9810bd68414e9f51de9f7cf38bd9740cc8027b91359f3c2ce7faae974cc8a735b069006913ca3680d7407fbade614cedc6fcba64f5847265e4e524c1f76687727f824946fed814f556ee8eb7b5602a2ad7a8f169256761d72605fe07a3dc9b2754c89ed51)
      (by decide +kernel) (by decide +kernel))

theorem m308 : Minor 8 2 0 8 2 4 5 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m314 : Minor 8 5 0 8 3 1 11 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m320 : Minor 8 8 0 8 4 3 16 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m326 : Minor 8 11 0 8 5 0 18 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K0

namespace K1
private def fmt : Layout := ⟨26,10,65535⟩
private def rs := cells 18 12 0x1101000f00e00d00c00b00a009008007006005004003002001000
private def ts := labels 18 0x600001024080240302005020000040401c0701c020180400807008020140601401010080100300c0500c00

private theorem independent : Independent 8 0 8 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 18 180 0xd975c621c7129f3bbcbf692ee71e65acede724287d52f7a6b9f59cc9fdbbfca3981e476b4a1a776f49516eeb0edb3af2cbc207530f592e40da0213d4b62f9c06ddccb9a934ea7506112c7d55d6226860c695cf0e193d4319c6adc3d26c35888e8699ee921a2cb9976ad090ffa317b81d4a7f322e2d92eea6a1408aa18291075b3fd3f0d8b356fa5a6282adf7e04079847d60370ac071bf7d52130d1be665883986f8a0e25e13ecbe4af7889e562441276fbd4e8844b6bc269e2f3869dd153a527104f7166a51a43578c3a2e504a5c3944f6c2012fa2d77b7d701fed22fd9d29b567cdf367f19d413a03c0101be2b7f8c069df8ef11dc82eaef6745fb25048477202342062a75a43d365d4ad943be957519cec5cb096a93eec1c7b2148d3ca3c1726e613e18160d812b23b242f2c528a03fd4b619760f16a0714c191824cefe2e6f5dc38f8ee93b810fda8c7a65b5f34fb6c8f4543a29314c010fdf0ebf8d1659c5328057a93935cef9e1428f9c8c3636d9dd8583d89fbed79c079cdaa15f9520b782eba0484bc627dff193750eb8e1299e764dfcc5)
      (by decide +kernel) (by decide +kernel))

theorem m308 : Minor 8 2 0 8 2 0 6 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m314 : Minor 8 5 0 8 3 2 11 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m320 : Minor 8 8 0 8 4 4 16 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m326 : Minor 8 11 0 8 5 1 18 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K1

namespace K2
private def fmt : Layout := ⟨26,10,65535⟩
private def rs := cells 18 12 0x1101000f00e00d00c00b00a009008007006005004003002001000
private def ts := labels 18 0x700002024040200602001004050040001c0801c030180501800008080080301407014020100400c0600c01

private theorem independent : Independent 8 0 8 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 18 180 0x7c1b7bb6e32d3ed353525e582e173cbf3e6c1dbbfbe18695ebd59e0a7945f688b728b6c5932e35ad2238bd4780c05ec0ceb3e07a4b5ade7fbbbd81af052687f3b0f3cfb30e6a12d6b2e0a9cf629e2def6106655a6a803c531d1e2fb8e9ce5ac0ace003d3b4fbd3a4d91247d02d5aab6e9e6e0b0ce725df517343bbb0e9cb113ea8b7f5c8afd24c23369ac4919f78c59c8104d3e7271ffc09c37216883fbe8ae9607c25daa74f42d6f4ea2886072d9fa9905ca6c3e78e9091e48a543003949ccbff3fa73c9d810803b6b0ed76045a139401b0b20ccb212c17cd72dfab2c2245ea77fe57e8ffc4476a7b8a74e4e9b63de2f1d40e588ddb9e22e053aed6969a61e292634701fe2b4f20456b409f2ac1aaaea69aaa5bd2100281a1b63be607d9fb5f5ebfb200fe8a92c99bc28eb886decc4312d84765ef8cd54c738b00b4072e59c63552618050cec1f4636813c49c9c61b4ecf7d6a22c62786cf39fdbd5ed43014a4e4b1d0761bed6572b2cb201d9647d3003dcd37738bbd7acc71d50a9ec2a991ab702a95229b392d5a5af91036dd8182588dd5c156f)
      (by decide +kernel) (by decide +kernel))

theorem m308 : Minor 8 2 0 8 2 1 5 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m314 : Minor 8 5 0 8 3 3 11 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m320 : Minor 8 8 0 8 4 0 16 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m326 : Minor 8 11 0 8 5 2 18 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K2

namespace K3
private def fmt : Layout := ⟨26,10,65535⟩
private def rs := cells 18 12 0x1101000f00e00d00c00b00a009008007006005004003002001000
private def ts := labels 18 0x80000302405024000200702002004060040101c040180601801008040140801403010050100000c0700c02

private theorem independent : Independent 8 0 8 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 18 180 0xe3b6210181c8c87f92881b19140e2ccd1bf344f921ac892a56e5cbf2700b69ef2ce121dc7f569f6eaaf0a76aecdbc0000163002ef1b00056aeff990e58f5cd736ff986c66156f863013cd4956d645f2f7d790c51be894ae8def56e41305d388e0b12d376b435a7459beb434cd54392eceae0467e2777c9d46f9b116b183a7a5d5ad5b6cee296da9e80000140002fa83c00e0efa002e5500000027a0020f42854ca7abfb8c60a3a01b1255f9fbd2effc20267e0928b5e88653cd008d2d485f983c6a88c9ae2382e8361487877ca0a3b908786b775b09e24aff7577091098e81a46840c00000150024c1a4007064c4cb0505464191034c86995f2d05cb78ae026f43c18e3f7907e732fba137c6150a23a96422a1a5208eba9e2fe916e924dbeba3de8c8adf79acf31d0bb108591f4cdbb8c938274ef53040aba5c9e6ee8000027a0020f43000b960f0026b9e800003ba0010c747753d99d4f3046b6def8360ca95aa02b858e26fd49140da88dccee2e388ce1670299ed212799b19967bb2f8cf92f947351ed4892f44b5efc942e9c34850e44668e7bb)
      (by decide +kernel) (by decide +kernel))

theorem m308 : Minor 8 2 0 8 2 2 6 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m314 : Minor 8 5 0 8 3 4 10 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m320 : Minor 8 8 0 8 4 1 16 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m326 : Minor 8 11 0 8 5 3 18 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K3

namespace K4
private def fmt : Layout := ⟨26,10,65535⟩
private def rs := cells 18 12 0x1101000f00e00d00c00b00a009008007006005004003002001000
private def ts := labels 18 0x402406024010200802003004070040201c0501c000180701802008050080001404010060100100c0800c03

private theorem independent : Independent 8 0 8 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 18 180 0x85acb7fe37de68278518a6bf2ebba21d98cea6297be4753687a119dd8b08ea90b287f5c92925fb86ee2b40ec331412f34f7dc680877264dd00de6863e6d2e9eb94f8f71b176c0f8cf1b84c5a65241219fef79f123a28971efee33f922917f215071591c8fdfc63a8bd42235a79cfce587e68fec10102fd443d3c009cf899733ca1bfa5482e0fb71ce0690e69d3845e6cdb7a9e1da0a559a0c963e47e8d76e0301221989b9cd526c98a7d4a89875a0f8470a86a25fe5e810f5a3c1317e0d2838061e4be46ca5abb723ead43c0c55ad8640f56773e478eec920d573682af8c1205e3f982532f79d0aa4057df43b85168c8fe012c41f5325ceac849375db92c072e1ad8aae65f15bf5931b2ec027935c17925dc65e45cece14bbf6cf611d963c257dd9b736b99f3cee4de4b3dff467ab4f86461e37efdedc6bfd43cc9bd23689d8e2e5c4e2bb438842d1b01adb0f8d2b8e5d6b4d37104022250204bc65360a1c7c8d72683244673e6a8fd0e00f45cdb930306b96433831786ae4fdafa8feb9308d6f9748ff54f3741871b5c94ead86c5cf25edbc82f9)
      (by decide +kernel) (by decide +kernel))

theorem m308 : Minor 8 2 0 8 2 3 5 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m314 : Minor 8 5 0 8 3 0 11 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m320 : Minor 8 8 0 8 4 2 17 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m326 : Minor 8 11 0 8 5 4 18 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K4

theorem pass308 : CheckedAt 308 :=
  pass 308 974 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K1.m308 K2.m308 K3.m308 K4.m308 K0.m308

theorem pass314 : CheckedAt 314 :=
  pass 314 993 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K4.m314 K0.m314 K1.m314 K2.m314 K3.m314

theorem pass320 : CheckedAt 320 :=
  pass 320 1012 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m320 K3.m320 K4.m320 K0.m320 K1.m320

theorem pass326 : CheckedAt 326 :=
  pass 326 1031 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m326 K1.m326 K2.m326 K3.m326 K4.m326

theorem verified : Checked [308, 314, 320, 326] :=
  (Checked.cons pass308 (Checked.cons pass314 (Checked.cons pass320 (Checked.cons pass326 Checked.nil))))

end
end EPI.Roster.Five.G308
