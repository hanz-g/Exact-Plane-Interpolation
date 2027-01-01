import EPI.StripCertificate

/-! Nested exponents for m in [912, 918]. -/
namespace EPI.Roster.Five.G912
open EPI.Packed EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace K0
private def fmt : Layout := ⟨26,10,65535⟩
private def rs := cells 20 12 0x1301201101000f00e00d00c00b00a009008007006005004003002001000
private def ts := labels 20 0xc1800c1300c0e00c0900c0400815008100080b0080600801000140000f0000a000050000000417004120040d0040800403

private theorem independent : Independent 24 0 24 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 20 200 0xc3393a61ca361e5de3fb5b82f30d4d837e6d91cc15ede5d0b3af87931ee17545fc96a3b4cf292d4327cfef887e55c67f3bf6a25edce4cc30804f49905175e8c59eaaf85a2ce9fdab091e501b1a090c1cecb1d862c43b92b5617bdc6005982df552a0469784d0a93e5dbc8b3d066afa8aa3f041b10d17f4b4f098d1c7930fdf83c7743b043463daf992ff60f4279fedadd6582b16be66daefd65fc24dff6b5b6047bb31f96e676c1ba87a6b6428e482b5920d51983828b55673fdaffc23604d13e6c831c8b4c2e5a792cfc707adcabd81f15476854f8d7ccbd1887e396169a33ce85e97c60db91627a4ed6d7adab1f9d2ef2a18ba75190393127c831ff237aacc0b341106b4ac4e3a52ab5a49c63aa81093b17d52093cafc6bbcfea6ee14388036f41bc9585dc50c5aba91362858a1b8f608a8be6ea66f8e684f730444c2834b6f72584d3c610dbfd3acea29f01c17d1767e32183acff210f88aaf7ea22d9cbe516e6d40955ed585d1daed32050accb42079e6065563478cb1e560467789c2cd2b535452de9317389fd4a59c9f1d5a6eabc195aa6602c27a1ee417d34fd2423580d77c7138d6829a453595806238a245d3d3d7fbdc0da5a2f18b605df749ce8ee82173ac7e936250a59fb777fe54adbf23903cb0b2ac5a6b133ed530359d6f9c3e6a7eff39bceec58c7fcc98434ca25b2f9464f53)
      (by decide +kernel) (by decide +kernel))

theorem m912 : Minor 24 0 0 24 4 3 5 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m918 : Minor 24 3 0 24 5 0 20 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K0

namespace K1
private def fmt : Layout := ⟨26,10,65535⟩
private def rs := cells 20 12 0x1301201101000f00e00d00c00b00a009008007006005004003002001000
private def ts := labels 20 0xc1400c0f00c0a00c0500c0000816008110080c008070080200015000100000b000060000100418004130040e0040900404

private theorem independent : Independent 24 0 24 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 20 200 0x545e84293692440ee31ea47b69c0a8d41dcad8df84911ac92a3cc4c279c973df3a61315da6fe3273ead79a96d06aff022c72aa4f48cacd2d54b45d9b100a7211e2b5b4b1f7190bef3cee5ba00c363dc2764a171e07ea1e55321e995ab16358e8ebe6046380d649f2f0e3246065e2a9c82a36553607728c5b1c195551603383545d83cc64924ef5f7e217eaae82a9def7a27b64caa845246656d57dc62a8fcd6acade1073737a6c70dddfb511a568a385e25cce2e0e07e9d13babcadf2afe9ef8436fb494fa29306c5233f23ca30071d2816154c8302a58ad7a30e1eb137558ca5aca0d74e92c45a7f4c1e20a61a18a61245a433932e79309f0a91eeb3f396b8d7e26eeb51d11bd871de0a652e2fb0dd13632cce69add3f1ac78905fe790220cdb65277ce0853debe9b85113401bcb1ad01711ed3fbf6b9110c798798555676447a4a38ca7e622a058fb6fb3ddc7d020974665242c8ba61ecfe6bc4fa59391e177c53cae6fa4668b90f84d59420ef4ced2ad7e9a6b3d68afd13ba8a04dfce30c201fe3a8bb96f3e517232cb05dbb55fbac22520e2aa30a426473201791668bf2620c47b16d16e40b9cc1c4bb4dcbf3c368dd3f9b155603d29c387f4051af3e2ae1f008b6d034f79e2b2da8bbc31a6da86076ee14d3c13600088480270ce5eec100e07679a43db20e8aec63c21c829a9e6b01f85ad)
      (by decide +kernel) (by decide +kernel))

theorem m912 : Minor 24 0 0 24 4 4 5 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m918 : Minor 24 3 0 24 5 1 20 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K1

namespace K2
private def fmt : Layout := ⟨26,10,65535⟩
private def rs := cells 20 12 0x1301201101000f00e00d00c00b00a009008007006005004003002001000
private def ts := labels 20 0xc1500c1000c0b00c0600c0100817008120080d008080080300016000110000c0000700002004140040f0040a0040500400

private theorem independent : Independent 24 0 24 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 20 200 0x73038f22cfa9ac0d3fb05852e324f5457346c5237607cd33679826fb76485575fbbc2b677279cafb0c600021f5b34d9a0f8628b639178f3074ed7268371c754fae9b4cfb9f705031ebed7680493317e1c88783a6f2b725462c5d94800d1f10233afe2c8c7bb3f069355b4b778242d68356b4dca11b8782975a56b1646513e7ac5d4f5151d9203d44956406f43edf70101ab008e5bb21a17c694b70dce4a55ded66563ead397f50a55e849375b1f5c3691bf66ac722939a8ba6504ea10088d777b5fa293f7c207acecb7b93786d59439bf0dba7f5fe0fdf5d83854b80909c31ea01b3694103b1720daef8bb9f06ab927a3f29213cc9cb186cf4cedc3e3b15300c77d643d5aa0dc74b2540e5730e83471d78f680463ec15e11dd946419f6601a21616cc78b01c4ffc229eb53868bcc8cc19f73648eb72e4b276fc331a0f60fccb613e6f718f993e20a3a14cace345d498313bc1de5127105a8f72ff5bc10a16ff1e475c510442b64cdcc7097074091ae48c8ddcf4d8eab8ff5feee9102f6fb502e778174e32385be16a5e32ae00c23cade4399abb25cb820718138d75c2bdcff958df0ab7d77b617f8cbcdba481a6aeb5c726ce526e41d0e711fd58873248f9949b490cf3716aba64fd2582a4d041d3bd34bd5ad70ee34b35d35b0002bd3cd6e32fdc3ffda14a1731dd0d1a5e766d21e5ac9b7ecae)
      (by decide +kernel) (by decide +kernel))

theorem m912 : Minor 24 0 0 24 4 0 5 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m918 : Minor 24 3 0 24 5 2 20 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K2

namespace K3
private def fmt : Layout := ⟨26,10,65535⟩
private def rs := cells 20 12 0x1301201101000f00e00d00c00b00a009008007006005004003002001000
private def ts := labels 20 0xc1600c1100c0c00c0700c0200818008130080e008090080400017000120000d000080000300415004100040b0040600401

private theorem independent : Independent 24 0 24 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 20 200 0x2dc69e5172ccb50df6f773d089b44bc022e68ef9e1449a40571479c49e0b8e4d97adc887fc7f86bf30622a496ec7ae89d60652b00dc6b55d9880fc85f6a3b1f5f60aca7406bf346653540096ff2667655fbaa87154670553f77600008baa33da5d6985b824c39c4bb9c097afeaf0931c4265c95b4a0fe5508aa15e60517a30a602f9bcf1336f677dae6ecdc6375289e697c6d38fdae9ab972a13a4f8b87aa999d6a12e2dd63ed212b967f478e4abcb73d22f6ac96cfab78c13241b0d8dd500f34418d54a776d63f55b66b550d512db4ba3872fa2e8a287219e293973cd3123d662e5ad714fe29e515d687701bd01261386a322f172d328152154d9d4e5bc743f72f0eb25c7c156c123e76f78d5d1bd0f53085d1d908e25fbb1c2ddd4f800510778cf5d7930230d647ad0571d30a6e9ea237377457cd6a5c47621c01470ace28760b09bf051b48f69f26549e29e2c89dc484a3fd3c6561af2e6c98e0321ae3426d71005b9d773c6967731739736b5d92b4041c940f1119a313634fa5ee8a3d45793a678e5125dd6d2fdf4793f4ef3a30a751b4abc68b70028a4f2d60039d370f16529962194077c2db7c607c8df0e4c75f0c1e8a76ff1eaca9be6c061ffa24afa6ad9caa5e0928e6a8cd5763c43e9bddd8686e3373087007a3db5f3e9c63a09ed01b6a762a1b227988ec852a0d089232393427ead)
      (by decide +kernel) (by decide +kernel))

theorem m912 : Minor 24 0 0 24 4 1 5 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m918 : Minor 24 3 0 24 5 3 20 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K3

namespace K4
private def fmt : Layout := ⟨26,10,65535⟩
private def rs := cells 20 12 0x1301201101000f00e00d00c00b00a009008007006005004003002001000
private def ts := labels 20 0xc1700c1200c0d00c0800c03008140080f0080a008050080000018000130000e000090000400416004110040c0040700402

private theorem independent : Independent 24 0 24 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 20 200 0xd1ba07262b65994ee03bd8ec48680e1e6fcaffb628a3ada6ede06d14043f552b24b1e7cb2e956ca6d68d174afb5f32932b09acaa5d28e72f6c32058bd220a759bdef625f26714638c0e44ad547f035cf2da660e8f5982e7b1f3527f85e7172bbe8871c4e08c06401ce36e5cd11645cdc0b18614c927354ba821398f7bdf4e1169d0d561225db012634c00f0c5ff6e9ceb409af9189d1af31c7587f685fe3a72e4af5c18852cab93c263ff55cde1592727e9612aee930765fda107e5dd23c546f7354d323f4ad48645432a99665a49288fa01abd5a591a1704c7c4fbc05e3353143b3ce65a75b9e7f0f1e699bd66057c99a5e8a4897f986e77eab8c6239ee7136081c06ff5b0b328b119fbb12ee228eb495263ef3d143d4d946bd2196e872d678cf4627eacce528a91323f35bd338ea07ac459a3c186e940300188d1f789c1fee55712733a67a8788372c7f3b3450ec47137b43462f87e120429979fd327b631c5c6b5625af07cebb93669048ad9952e41825f5f245fccd42437340d7ca3bb5743e893fa9cfbfd92d99921b9c9e7dc4b5159e9a139b9d57d41a2cb1f8f0ab3a86e70cc66a6456aa1771279fec704f4e11f0293e6159f265f58cd1366db4cd8f058b440d2cb5d05c471ffb7d17489e92d8b02c2da78b916be1056b13954c2cf68ccc0ff128f85f47b28c8312cefaa69209ebc59825)
      (by decide +kernel) (by decide +kernel))

theorem m912 : Minor 24 0 0 24 4 2 5 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m918 : Minor 24 3 0 24 5 4 20 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K4

theorem pass912 : CheckedAt 912 :=
  pass 912 2884 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m912 K3.m912 K4.m912 K0.m912 K1.m912

theorem pass918 : CheckedAt 918 :=
  pass 918 2903 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m918 K1.m918 K2.m918 K3.m918 K4.m918

theorem verified : Checked [912, 918] :=
  (Checked.cons pass912 (Checked.cons pass918 Checked.nil))

end
end EPI.Roster.Five.G912
