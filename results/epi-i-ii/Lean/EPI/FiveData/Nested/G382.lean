import EPI.StripCertificate

/-! Nested exponents for m in [382, 388, 394, 400]. -/
namespace EPI.Roster.Five.G382
open EPI.Packed EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace K0
private def fmt : Layout := ⟨26,10,65535⟩
private def rs := cells 22 12 0x1501401301201101000f00e00d00c00b00a009008007006005004003002001000
private def ts := labels 22 0x2407024020000a0000500000020090200401c0601c01004080040301808018030140a01405014000080600801010070100200c0900c04

private theorem independent : Independent 10 0 10 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 22 220 0xc64f31d99198842a2a069c517ad950969b078ca2f07bea0d6ff0223c17610d836a9b262269e737328ef888efbceb693c1b9f75355a1531159c919b7e96b823bdf1dd44b3f820392b667d636fd40feb8e1609d8160bbe134b1f583a00fd40669b5df817b1af2cd4e42e049bcb3a6770e6fc7af0b47dab186f5d1efaf7155328d2c2dc4ed1745691a3317c0fe958403c7ff60a31998f9ae5a9c79bcc74ead2d6c5d2358b77ed58983dd050c68140d7de1152f75428843f7333a0f13c9e8121c539dfc3e13f9a9974d27ab212782c9aa2120ef2cd6280c860452e08faca252c05be05c66169a2a8ac768cb18c1a61ca8e4def63aec196773d5cc48062c8673dc4cb9c64aac100be8631f3d048a6a9b7eb3a95ea8730fc6eaf9fd26bc49b302d5f437b204f213dcbefe3e1466052e9fa62863b11ed41715fec4fc5da7b6c1d0e80570dc6c95084e39a97a09242cc452bcbd428b45c3ba7942191f722a7b7b5fe347b23c38c1afb3ececbcfad154e71cd1641ef32fc8d02aaeab36fd64076c310ca3e5b5ed5a3d8d2bbee97ff694ed9dd629fdf9317b5044caaa0d6a63b964ab44aeaa44c928437e48f93190e9fdeef2ca227bc0338b29b4a360849b86f71843c680e6c9d8cea19e2b255c31f6df6395ed09feccc8a7513f4c20f627a42a70ddd57dfd5f64a5a5fa66417578accbf2add6813c32fddc027b25f86c4f53b0b59f0033e2c998d1bc2db558c1b89b179cea231e5751590ff17e07ce8836e8e70c1e424c35c4357424e1f11f1eec1fadbac812493c57fa857ce2abb7bb0167722642e2f87881aaad12dbba869148eaed956f9e171b75b5183ebd249c8b3ceb63696)
      (by decide +kernel) (by decide +kernel))

theorem m382 : Minor 10 1 0 10 2 4 4 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m388 : Minor 10 4 0 10 3 1 11 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m394 : Minor 10 7 0 10 4 3 17 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m400 : Minor 10 10 0 10 5 0 22 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K0

namespace K1
private def fmt : Layout := ⟨26,10,65535⟩
private def rs := cells 22 12 0x1501401301201101000f00e00d00c00b00a009008007006005004003002001000
private def ts := labels 22 0x24080240300006000010200a020050200001c0701c020040900404018090180401406014010080700802010080100300c0a00c0500c00

private theorem independent : Independent 10 0 10 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 22 220 0xaeaa09a3e816fac3ab57f152713e38b5b218468bef3c024a523a17b8c28edf3b82a93c1532253025a64b7e182b22424df04709c45e3e1c4a5a26702669e4ed882d064eacfb1685003d4065dcc6fa39745d450fdf96c5b6dd0195b7795287aef92c19aedfe9b5b12091472d070b9508a3b9099688805c93d92e81b8ec7fc97170dfaa9a9a62a6662d57e951d4bf646d4632d28871584586473651b3ddf9b8c1fee9701dbb44d2b6417d1e6ff9ddf96a9ec7821e7f8b9ea4b230f1d95be2351d2709dac5a40263dd5d5bb3e2689bc03f9cf30204e6535b2388c4f9e8b00535b6047bd7dca2cce44ded1c27edb3ecd16ce367eea3d92a38f0d2f99717ca88619a53a63409620e6f3a7726324390b9326d38c38aed6101ac77b371e46cb634512a948ded13531f7cca1769c7155975992cf0a2d727f10965377f51150f928e4d19075e869ed694de931fbe5542d41d77a07c049f91bcfaceda0689b175316a621047ece4f589760164b2d8189cb2ac81a160b597fb1832a453178d882cf4ce6d9f73326708a0110ca851d15ed6c164c65cff522e0a76741d9f4c4fa95c8a035a23f80543b7ca63788b8c734f923c671984e8c5f831ef6126ae5548c139147e9cd34c334d111308176870a1b5137b8c9fc58d41f204687a553b468a92439ae28dd107a2ccc85e9c0d1844f552acca9548d56b2a42017b3bb5bc810254f15e3bdff5430bbf2511d27090f8f1c8f9206308fe8f49f5afaab2ea75555539e7e84404380ff78bae66f6ef9798d7f2aeb005fde2e39f1504a5e5cbdf7bb35708f79419a1bb9b903d16ea77d28f4798cd09dd7c1bcd43aa552932a40cf10043aed404)
      (by decide +kernel) (by decide +kernel))

theorem m382 : Minor 10 1 0 10 2 0 5 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m388 : Minor 10 4 0 10 3 2 11 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m394 : Minor 10 7 0 10 4 4 18 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m400 : Minor 10 10 0 10 5 1 22 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K1

namespace K2
private def fmt : Layout := ⟨26,10,65535⟩
private def rs := cells 22 12 0x1501401301201101000f00e00d00c00b00a009008007006005004003002001000
private def ts := labels 22 0x2409024040000700002020060200101c0801c030040a00405004000180a018050180001407014020080800803010090100400c0600c01

private theorem independent : Independent 10 0 10 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 22 220 0x2fee00dcdfce3c844b55416ef299a7e62a70e9fab1ce50673e409986e159315b94fc2c5caada3da72388af2211f0343938cee11ddcff485eb6e13744944eb23a8006336a04d8d5f2b75b489fe6084c3db705cde108a85196881c4ebbeefe88454efa36fc635bb6031f093360c12d5e4162230993480413382a4ee6251d23f26974875eba5ef6e6e88a3caff748745ebbcd9a66bda7addaf0dd8179cc9a5ee18f59948c66e87b7b4f1c671b67e9f37d371bceaa5170b3c1603da46d73db38672df0275fc36841b10f86be9401335f3f6f686a6f018ef5cd219e773d344f5bcd48c1efe2a17236f258d2ba14facb092eaa61781b37b427bee32ddc93cfe53438e6846969787f61a57306669b39b1a922e9cedfe00f5a539127e6091e4343c622a7ae7025ab7b1ee282a62822ba303e699232d7a32fad8a58f5155d9e09db086aa1b81679992cb3b80db576a436a968cce6b20496bab44d9f4252f515fed574a0a7646d9c707d82d3ddebb70aa237bc30481b0f716feee4193e4a9a185f5a1a2c8c763ee3782846092e695edc9c80b27b70ca8836fbc693ac70363d38d49a3eea2c1d84873e0e42e44f2054e1bc3c4b31f0201f477405af1d914489ae4276bb52590560c6262ee7740947ed0746def25ba46bb8df6063ac5f5644802abc91f77c8aa86963dc9228d9729f79047b936de15c93c118d5230fbf455607ac184ebd8a197204060c3a5196c0ce19d3f9996bf03fa4aeb3111d1e158b34d35eb855e9588ec98c47475c8b2460370f15a92fe16724fcbeb12c66000f6b15acc76516514c85d1e8d9a0ef3b53a284e182c91c1269b8df36cad0a99a636ca56b64aa9e)
      (by decide +kernel) (by decide +kernel))

theorem m382 : Minor 10 1 0 10 2 1 4 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m388 : Minor 10 4 0 10 3 3 11 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m394 : Minor 10 7 0 10 4 0 18 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m400 : Minor 10 10 0 10 5 2 22 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K2

namespace K3
private def fmt : Layout := ⟨26,10,65535⟩
private def rs := cells 22 12 0x1501401301201101000f00e00d00c00b00a009008007006005004003002001000
private def ts := labels 22 0x240a02405024000000800003020070200201c0901c0400406004010180601801014080140300809008040100a010050100000c0700c02

private theorem independent : Independent 10 0 10 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 22 220 0x350878e4d7e54e118e44544ec7595a8f961ceda70ac6ea2260abfcbb76e9bf82c7df53df8ec881358ba964e8ea9c35544e821ca596b23513a955ddc7f16d1e00f1d77c4a79c26b63633641762a476798a9904f632c3f0c93efeac7aebf005d17fc15f9812c3226fea4aaa3053366951d8dc4b39bea5165efbd0b15a59baf105bc82a287d030380e5ff186c423b00db4730eaa2f1360475a136993931f2c7c31274934e9da02b423a41331569282d8f75aa33669f492ccf20cb787c24171ed5d9e2473770309c4b58d225013d87dbc00b9c64b7da0395d628f60d289cf6b06e3b68ee11a7b70efcbefa1ed72bd2601c712f0fa431196d651b8663af07262cd47a9d835c522e73200a7db153a88e0b2aa24886c78954479054425f8f7b77d5ca4925b2a77a6bb625736ae08681de85c7c485abc5c0278e2860e66f1c036aeaf0bd764b25a949830b1d1cf56d77958d518338fdf6df5838292b9485304e893a1a45b583faa57083262f0c0c50a03bf8d346dcbd4970d0b6a7a2f55fde8df13e8cebe3beffc582c547a8c2205a4a4d3f2dc2997d1175cc8dbc3f1b939afa44872db8b8e9bca1f62885c3e0b3adf3495edb57da2fc125b3e287f5ce2512886b657ed5151af6f7d0f6eb975adfa8f5a93847b340870cfc272c8568a257f9cb58e2b964134c1d2679eca9a2e5b4c73906cdf9330c64c7f7edcd15b31188777600ff6b8cfc9a54e670fab54eb7afe613ca004348d7a3b11dcc2654a5c401565dd0309b07d98b94f84f5beefa03c7dc57de892e9f9c64de549cff3f291bba8e7515b7d4506bf06e8364b0cda65719c69ce859e9b9c4d8a2e9df604718cc34226ebb)
      (by decide +kernel) (by decide +kernel))

theorem m382 : Minor 10 1 0 10 2 2 5 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m388 : Minor 10 4 0 10 3 4 11 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m394 : Minor 10 7 0 10 4 1 17 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m400 : Minor 10 10 0 10 5 3 22 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K3

namespace K4
private def fmt : Layout := ⟨26,10,65535⟩
private def rs := cells 22 12 0x1501401301201101000f00e00d00c00b00a009008007006005004003002001000
private def ts := labels 22 0x2406024010000900004020080200301c0a01c0501c000040700402018070180201409014040080a0080500800010060100100c0800c03

private theorem independent : Independent 10 0 10 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 22 220 0xa1671fc6d2c844d55ed6ab96c769c206cfddfed54180fc0d4ef0444a48c88a50c60749a92be69e82afbba42353a3262c78e5d95ca2848bfd5e18060340165a4ceca75f17a2050e7b7c3adf51d0540bfc5f75c7938d94419dcfd017390b87c4d9e5537b7b5b58d06c575daa7a322e812da7d41c42247c8a0eb4866ec49c3f6f7e6c9f8cd4f2e2ddaaf80e8f53e3037c0798285d7f5af97d05fc1a44ecd2beca07ac25bc3522977d688315ac8af0dca0350dcc7da9c79aee32cd074d3aa4b3d2db44d89482ccf9494565bda15cf9b1237a7b11155ca3f6afca1938f9bdb72fe48bbe544d3566970fd3e5cf532b85818e1b316453f7111545f895ad1ccaf4e2c523524c7c50036f51fc85bf2a6f2330fb3d415ef6197374365fbf2ff3e2aa80a60d01bcbb665fd00ebbfba55e77a5cf5a368c350744ac0123442ef9aa5174d96e2927a9d711427145f38814d35744346383ec333057094e58388f2bdf6405d486e7df54c02702ffef3d5ac9cdff491512c42a8d156aca74c1272d548d01342f2207ebc33033e15fab26c7d22e951f85a075468963aa406c84fc2d81e9264714b37363ed707e92582df12b33ad1ed1e028a0ade2f547ddc3d23b57b99f91399ce22f02c4b6669bfa804800bb3679d1c3fba91fc6d8ce19597868faa4fe059ebcd50ea45a239b224148be49538f230efcaf7413254eda79ea721d29c2be60305612211af8fe7cbd60d000e7658840e0b51660c7929b5f86d8b275bbf5df06391a36e343618915d29b2c1b78bb80462af22e5438bf29dd28a195aa1a4c5f1fe787431c37dc2d4b461f21148df3e3508ba712e5c0932be05a47c5d3424698915a)
      (by decide +kernel) (by decide +kernel))

theorem m382 : Minor 10 1 0 10 2 3 4 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m388 : Minor 10 4 0 10 3 0 11 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m394 : Minor 10 7 0 10 4 2 18 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m400 : Minor 10 10 0 10 5 4 22 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K4

theorem pass382 : CheckedAt 382 :=
  pass 382 1208 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K1.m382 K2.m382 K3.m382 K4.m382 K0.m382

theorem pass388 : CheckedAt 388 :=
  pass 388 1227 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K4.m388 K0.m388 K1.m388 K2.m388 K3.m388

theorem pass394 : CheckedAt 394 :=
  pass 394 1246 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m394 K3.m394 K4.m394 K0.m394 K1.m394

theorem pass400 : CheckedAt 400 :=
  pass 400 1265 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m400 K1.m400 K2.m400 K3.m400 K4.m400

theorem verified : Checked [382, 388, 394, 400] :=
  (Checked.cons pass382 (Checked.cons pass388 (Checked.cons pass394 (Checked.cons pass400 Checked.nil))))

end
end EPI.Roster.Five.G382
