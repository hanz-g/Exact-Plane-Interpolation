import EPI.StripCertificate

/-! Nested exponents for m in [456, 462, 468, 474]. -/
namespace EPI.Roster.Five.G456
open EPI.Packed EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace K0
private def fmt : Layout := ⟨26,10,65535⟩
private def rs := cells 26 12 0x1901801701601501401301201101000f00e00d00c00b00a009008007006005004003002001000
private def ts := labels 26 0x240c024070240202009020040000a000050000001c0b01c0601c01018080180300408004030140a01405014000100c01007010020080b008060080100c0900c04

private theorem independent : Independent 12 0 12 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 26 260 0x7c49e5700e1edda53a1eb2a607759fb32dabd2079db2742e6a9af5e111a42266554f3b90d7c12ad41ff7c22530206bd8bd10292b72879fefce6b73e108616d492e3a26a1ca44697e869011f110bf29267584ce55217e38b9683385583117c564411db6024eacaab5e2261f7cbda4123309fcea373e100ff936c315b5f4f0bb73c3b6b55f4f7e9c77eafd013b8edd363a5f1c41373384daabe62d9b19197fa20db5b9c9a7f9cec1b687ee7f487abaea648aa1b64f30f2fb72251794af2bc693a0e9dcfa5fa9c89727c0b53c3c8c9f9b8b97f1f224f20639632a3bd3f7f83a7ee0298fd099f0f5c8747974e533bc6f6dafa738dcbc332e0082e8d1f2d6a1504930a16c9c02d5d925423fcb4a56712db9cebaa59445471bbfb60fe3526785ad6809a32fe6b6b16d7aac5949ea2082da52013ef5953ba0ba4dcf979ec7de8a14bbbe13191f45380cfedab282a15df618ea376243a59144476cdad87d20ea5c047c78c9c68db2fa8ee9f71c6bf1e0c767d56be9d6b5005ebeb98043d6cf51e43d327f0c67a27d1becc2e315e590f3c73ff332081d5421e7e364eed58602aa552ac67a0d02689df657a0bc398224747d2ca9c157dce97e44bf5706c9162dcebc7c6cc1171e3cde2d3fe6a953f3d9cafedfe76727f6bc81d2cad1f3851472f5eabcfaac3630e9dbd15a2090833de699d8f88928068a190754657578d74ef148cb91e3bb6870c5ec1c26edf0b91f724f2a09e88b016d7b1edbc6fa71ee794e3f85212e7b50e983f58dfb388d0fdc578316c1ab5d3eda5ec075c7e695a159b1d4a5d91fcca5960d3a2ebae9c508263a3024d35dd68caedc2fe395b659e4ba807268408501729dc3705f979ca68d60e509558719d310a26d220ac4cff8613785a93e335ea39b7a797c3de27638c571eaf22abacf79ddaa80d2bed121d9e4280105b6f26bf2ef5167af96ccc9ab22075a8dd068cdc1c6b0fb11053684bdc3010a29d26107604077f08228d69bacec7c09167bad50345549b30fb2843b985d40c4d38dc58b9d59aaa22f863ae2fde8adf0436acbd2a0546b158d4cb56007e6f9b6c29838867a0cea5daf2c3f1d5ef1ef5854904b741fd06fe6375abde292bec45f254537d5bb95cec72a1c13aee6de318f398b9c9e756fb0996b64c788de546ee9b3857e5f7c9e086b59ef1b9c307810cfa042)
      (by decide +kernel) (by decide +kernel))

theorem m456 : Minor 12 0 0 12 2 4 2 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m462 : Minor 12 3 0 12 3 1 11 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m468 : Minor 12 6 0 12 4 3 18 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m474 : Minor 12 9 0 12 5 0 26 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K0

namespace K1
private def fmt : Layout := ⟨26,10,65535⟩
private def rs := cells 26 12 0x1901801701601501401301201101000f00e00d00c00b00a009008007006005004003002001000
private def ts := labels 26 0x2408024030200a02005020000000b000060000101c0c01c0701c02018090180400409004040140b014060140101008010030080c008070080200c0a00c0500c00

private theorem independent : Independent 12 0 12 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 26 260 0xcb09b76d4d89efc1696ceb5e533fab3b363c785da77e4420d8edadd858c740285a120fedd630ea828245d8b24af7499d885059e99a5f4a706725cc9f01cd146bfa6dc8ec66956333bd5f3aa5be5281862c44f24a2eb92f4ad219f680099f3242705d827859f815a13f7f0891fb9b31b5bc4b9ba0c6ecf1177453f5b565c91adaa62c4486e5f350c8af71e85b9e10b1f5e273221f2a96ee2cb3bb9a11487caf74923ced7985e45330a3ea59893fc1e4afcff90303fc900157e1eadc8bf4db37db1ac45226cff67ed088dba5580613df7fef14cc623644e748e81102874676dd657ebb9307fec928e41f811c74af64274f66c306ab986766eb6b57ebae75c5cb150b647b92aa83ecc189971671319def787919539fc98d00f411e7c6d46e9da10d61fa06f2419bc98d051a4f8e846f036551e9f8c0864a9345e7cd249d6a8a36d59f3a5f88a57c0a48d6d96c5dfe7e336f9966832e25d3806ad9c8b52f83214d04982e6ae04e7d9690f706675976722e36b648fd7e0bf278595064d5de8acf3642435eeafd898317256daafd0bd6597b0fbddfb991365ccd310460662558155097416dfd2e7d09b62cb652fa775a633838a74d78b460bafb3d8f8badcca01f0d12b87423fed6f1283c62c0bb77d17c26bb70219da3283dc445bcc166e91288a4b13ff91cd3a5d582135ed0623df30319aeee40cead8a43b221d7467b3846b1b705361dbd58d2e46fb4fea2c6397ce8deec0815092ebf6d479c3761e10e145a4e094b2f7cc19e7e33b8b9b7524e4d4eafd6916d1b7f829df64dc5797a10cc09485243927cbf60d8ae14c4c2bbbfad40e81176fe4a591669886ea77b815ca72c621e23bec0923fe3e4ced18e172cab3af811ed77c1b54a755793cb9fb868cf68eb9cefcbf1718cda398f3ca28142fe4e00f8c5bdc463b16bdfb9f848ee5f86a7e662412119592141647d0115aa89f6599ecc6d838f33248e0221c9dd76b9eb846ba68808a41c6898260882acc8869fe64d7853ae69acecbcee19eb4823f7fcbf6670f20b5d0bb75621a08ab8cf6206c95245b43fcea973d9260af4154f8516ab4f5abb2e110015927dd6f82871d182362b2256182f7dbc62723a6fd8e73aed642b7479698af4aba31e0f3410dddba20bce5ccca5b758153a695cd07cbda8800d54a216fb30dc7133c46bc06e26d8db)
      (by decide +kernel) (by decide +kernel))

theorem m456 : Minor 12 0 0 12 2 0 3 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m462 : Minor 12 3 0 12 3 2 11 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m468 : Minor 12 6 0 12 4 4 18 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m474 : Minor 12 9 0 12 5 1 26 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K1

namespace K2
private def fmt : Layout := ⟨26,10,65535⟩
private def rs := cells 26 12 0x1901801701601501401301201101000f00e00d00c00b00a009008007006005004003002001000
private def ts := labels 26 0x2409024040200b02006020010000c000070000201c0801c030180a01805018000040a00405004000140c01407014020100901004008080080300c0b00c0600c01

private theorem independent : Independent 12 0 12 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 26 260 0x2597f58e890940d94633c4cd5fe5bd9732025ab83aa09722fc3a1c9e0b661b90b1210e05cc6a0b6290ece939eb772fdadcbedee70bbcd2abdcb5ece2991ac0d9af4ca2cdf844720dfafc981293e0dd2cb56608466be0601f219168df80587d2cc677aa0f916dd968b293391c6360e5f9c6e645f080832d389d5aa24d124b91891f04063de5077d331333b2604b79873c8a6133c0c8f3e6a1b751589b0f105321b10ecf4dd84efe4e855303662cd0108d51ed3b876f2b13d0fe1865db3c421d37e04d69cef007bf7bdb90e574f2cf84bf07993e63d14f7f57aa99fa5ceb2cfc39ea4bea99776fbdb3bf22e37043fd17d6eaad33d84dd90d1afc582a1cd941a236ae3b574125689aae5ebb5ec8cccc58038980501c79cabc3f476cda14178ea0f1504dd15f9e2812b3ab6dcc2d8d4ab4b27db88e089fc820dd684d12d1cfa1c4120710855efa3d1aa110fd21f4451227beee44e76c535a26e4632697cd5eff56864cbf662a8d0553b635735edaccf30ab46a90ba49cd49d21611f1ac83bcdfc7492d58a00b42317019a54f606062a7478929ccb57efeefb47a6a7d5253080fd76cdc50f8677809c79e372e45d713df3257f209b2e160ad88a45a5c36ceff19527a7e30df2438752a60abc37854f282a68e48164e331740f56fe4e2898d3bd0ac81734a63ae3aef8cab83b13a295b7f55644e781d76ac9b02f9df5d1433c69c93f2886d0a76aa60c37620a2b06bc498ecbdfc3e6d50702ab177b10f12fcdcb7d22f2a404b6bde5df3ba50be44e5081530edcfb94c6fecb7d86b8e25fe038def48b5b3dec9bdaf9f948d5c5d9fd0ea21d5aec878df328cbb900771c2258184a439c2e69d4d15110318d30dc70fc17f1230c41566b17bb97ba6aae54a66ac668fefeef53596a713295466053f82a4ca6881634f8acdd442e9d8aa98dc1017be71d0ae8ae925487537b619d626ab03473027c6ee26425dfc93c3f5e22ff1b489d2862f9cb64a2cba937ee33ec67cf19ece9fd4b9322be4151b05f2346cb6e305511c15e371f3a5dd2c95794322ca740302186f7705f36e1f8786e2df41eba09738af6620457ab6f034d8e51d7303000a0c14bcdc719923cfa61a0874a642700a7c33ed74bdbcf4eae8ed10fe8b3f5c79efd23fbc3f322a43ed2c395c9e891d2afcd6cb3adff0a1feccbb03472c4b1082)
      (by decide +kernel) (by decide +kernel))

theorem m456 : Minor 12 0 0 12 2 1 3 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m462 : Minor 12 3 0 12 3 3 10 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m468 : Minor 12 6 0 12 4 0 18 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m474 : Minor 12 9 0 12 5 2 26 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K2

namespace K3
private def fmt : Layout := ⟨26,10,65535⟩
private def rs := cells 26 12 0x1901801701601501401301201101000f00e00d00c00b00a009008007006005004003002001000
private def ts := labels 26 0x240a02405024000200c0200702002000080000301c0901c040180b01806018010040b004060040101408014030100a0100501000008090080400c0c00c0700c02

private theorem independent : Independent 12 0 12 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 26 260 0x91813d018a58884f89c961665c3b03977e2b2e42047e0135d935faa1686295131557d131b1b35b1ad101778bc203fd70ab43016704af0723f1964b08b839b747eba03e94057474e10f0eb586d8571f73aaea134006ac7c967bc6be27ee1c4c0a5911237ce86b6b2789c3914926f36d8a06cecad5a2ab25c582d90611707fce46ccc75113ff0985951ae8ff3266bf429b77e6d314bd2648c2ce64a813acc9a19b521adfa92bb9ed9187199f691ab39fecb8fc467b8600b986d385130f46b91e57792ba1dd9e88bad4275d82ec3fe4479eb7176176d2b2b95821695fd6150c24cbb0c1ba9a6079ea983669cbe309624ccedfdc2ab606439b8ba7b8d66b64ba1f646a1c5adcdf2e2ed0496b3976fe4503fa92e9b76cef7331eb7027f2e4606cbaa173ad4b228cebb9db04f867e8935f5f84397757bd8d1dd597790ba776ee824fc38efefe9fd62597024be9446c5018fb55becd342bc0e64df36128c48a36edcbcc53847c1dee1fd85cbaf585e7a45ddd0a6ff7297599f91f3198d6d23bf0e5fd6339ddaf4656e661c9b6b06529f8d57c181619a0c7cb89c1d71de345055e7976cb5efc20f696bd9c64af32880c31948625b14a33c9b5fb7779071580ca9f3199d5ca3c56ce2d736df7401c325253a191a675ebc47b9cedcdd39639320e181d4709f5f5d1b2e28e01f51e668ef8921af2eed76d5462b05c1fc8edca97949b4ff88cd29270ccd51ad801fd5cb21b2348d4fcfb055feb55faf156ee9bc0ff3c1c1992125540399b0bb9b9c9187259ccfe6a37cf2a183859f1108123f12272e1d4246abf7d5958ce7c6933b51c6f69e6fc0f5571af8ed4ee6f6fe55804ee7ae8bb4a64b4859c85d957d643aed6ae33919e7508f759a707ba5c46e00a60f6ee39ed6824c045e8d51748c77c1ed664e67768e7ae716dcd3a82d2726edada47a2a8ef63816d6c50af8656852a3e9cca115f56fcd49fb87e9d8a7b47018d016bfcf27d0b2ccfeb7bfc4c7b4e5cd842b9c41df05f6f4bbe0fddcd111d0dc28a91df6daae699a49d0ec658b32fbf9ba0cda34a1b59d429e10f8071b220907025ba08a7f84fe8a90fcb8b94d2ddae177d84080c806cdc9111a98199621ee918443e13a98ab20d3ab0f4c8acc17224dbee776bd0527ee0c76a5ee61e50660a0a62e72e90f0441513db53f1cf77266626c35a5215)
      (by decide +kernel) (by decide +kernel))

theorem m456 : Minor 12 0 0 12 2 2 3 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m462 : Minor 12 3 0 12 3 4 10 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m468 : Minor 12 6 0 12 4 1 18 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m474 : Minor 12 9 0 12 5 3 26 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K3

namespace K4
private def fmt : Layout := ⟨26,10,65535⟩
private def rs := cells 26 12 0x1901801701601501401301201101000f00e00d00c00b00a009008007006005004003002001000
private def ts := labels 26 0x240b02406024010200802003000090000401c0a01c0501c000180c01807018020040c004070040201409014040100b01006010010080a008050080000c0800c03

private theorem independent : Independent 12 0 12 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 26 260 0x1dbcfe9d2c6c87efbe715a9e22b081755ab0e16fdfe91c15e29c8ad55f44dab14e0f3878ab7df98ec7243dec96ba2d4a4281db39ec457eb37e5405424ffb400ace15e197d8459d5861bfb49b004ee32034f2429c5ecf40244b255d43eba9f7658ef386564d062f9db972d81716ef54e947f32c6b5bf6bbd555ec1e3c8085ce2093dc38a87994738f899937205acf903fd6c1c9c8c9fcaa0ba19e2207c493473f395fe818eb2444663270966545703e027075c6aaa2a03ee1d0cb86f1184b76adfaaf63bf92b5354e7b5c045d6150b3e5c37bb656ceb0310f4c171c858893796bea07aa89e6de6b180dfcdef1fe0d85444e40114817bbb17cc51a3660a0e3108ae65c50dae7fc60231398c9e0ebb8a805f77d4e4fbd77b44db42a9539126d69b3ee9606dd8aafc907e1aa264fce848aa4d956d46bc9a9c772bc74a7ea2f37bb739d31359de6162555345628b21139ec30396bef6d2bd7e60f3237c897f4bc64414249635d439bb11ce7fb71c9561242f7f5372efdf11560a638a27a3d28bc30482f651966d8d296c511cf48bc1074ef8560e7d0707144c2ec766cbb10a30aae398db1165fd005f17806857ea342e8c90e55dc671dbd2f4c2076d47ee9cf9c51dc40af0a58970d72f42fd6f703bb5222da357e373321ded3ff6f6a088a5f6f7dd20a305f2314cab46383b3bc1317e1f641904d0c6158a42e4ef3bc84327e9988c2749854ec233a49749253ba26871f52beb3580a5aa55bd0da519377be7058051804c0609205923afe63155c718482c9b66d58c544260b1d794bf25e4a94612674775a25066d1ad07ac6bc4b8efb46102f547b66de81b7fbe403076ac7e50029ca0719280fa43113b89933bd5310562279c942508c76dbb26115d6d01c2c4703f99809461b8183b9c6991bc17151b39d93c5bc3e58e20b7d4da9aa3ac04e1184f656a4a44731dd1301340f63a6f526a635494eb63c27b9f55bf9aeba2631bc8be2bbd1258cfb26dc2f78ff47e56a62757d588901aecc88df7edcbbe65b6de6b663af7a9bc275607891d02ae6a25cc2530c81a73fe0f275e3e8e541f30b87a821387df49b4a3db7ba28c35b0b97aa549f4035ba801d9b3b5d71f9bafc530db51ed5ba661c96258e1775ca500776e97394e67b75761a60c8a2bdbebd8d9cc22311542b1a6f9bf47d506eed6d6ef08f)
      (by decide +kernel) (by decide +kernel))

theorem m456 : Minor 12 0 0 12 2 3 2 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m462 : Minor 12 3 0 12 3 0 10 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m468 : Minor 12 6 0 12 4 2 19 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m474 : Minor 12 9 0 12 5 4 26 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K4

theorem pass456 : CheckedAt 456 :=
  pass 456 1442 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K1.m456 K2.m456 K3.m456 K4.m456 K0.m456

theorem pass462 : CheckedAt 462 :=
  pass 462 1461 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K4.m462 K0.m462 K1.m462 K2.m462 K3.m462

theorem pass468 : CheckedAt 468 :=
  pass 468 1480 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m468 K3.m468 K4.m468 K0.m468 K1.m468

theorem pass474 : CheckedAt 474 :=
  pass 474 1499 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m474 K1.m474 K2.m474 K3.m474 K4.m474

theorem verified : Checked [456, 462, 468, 474] :=
  (Checked.cons pass456 (Checked.cons pass462 (Checked.cons pass468 (Checked.cons pass474 Checked.nil))))

end
end EPI.Roster.Five.G456
