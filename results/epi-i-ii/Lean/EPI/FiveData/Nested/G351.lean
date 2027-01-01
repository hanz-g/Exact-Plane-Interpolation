import EPI.StripCertificate

/-! Nested exponents for m in [351, 357, 363, 369, 375]. -/
namespace EPI.Roster.Five.G351
open EPI.Packed EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace K0
private def fmt : Layout := ⟨26,10,65535⟩
private def rs := cells 24 12 0x1701601501401301201101000f00e00d00c00b00a009008007006005004003002001000
private def ts := labels 24 0x300603001008060080102c0802c030280a028050280000c0900c040240702402020090200401c0601c0101808018030140a01405014000100701002

private theorem independent : Independent 10 1 9 4 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 24 240 0x285943b52b33f680ffd4b68c8c5bef3c6cab4f84eafc7bd5a67bbd3dd8b7e846f54c1133ae6bf1d5a81f7900500b0fb73e55c00b8ed31d8b766a09d5d57bfe4000b955e7012769edbf08cbef0eb6256a550d6146cb8924555a60c25ffc50000ead52e955fc745532b26131c14089c2a531635681031d33693604e24c009cc1c2caa719d9025dc6f47233b9e602178d5373b8eeb0afe53c499924002e9039485f008298daec35313b6beeb825e27dfbe391231269c86cfc940030bda0684186ea737e5034ebdce95c85fbe1a8b55baac5914a69b1730800c2eafd265ad614c131be63a1975e3dd064ca98b125d9c0c1537a3208bc007f651063a1b8633f6050ade95b8a79e7b778358a277efdf201fc2455a0004a18fb88909eee1eed466ca505e8b0f118fe1014d33979ff3d0dbc8918001698edb656398f37b4bea038d9bbe3ac7b9d7a84aee438e98403eeb7d80006572f558950c1e859da9483ab72380096757de70614b99aa3935898fc0004ead67529a97be503f0c22a8d31ed8e717615f7c630558d7690786de40091dabdcabf0b7ad6ac39907ce5570cebf80f55a8e63f94aeda9b5c04b00052c101169da6f161aee2e40ab0e478a269d1e67e9db1bda748d7a03974004a9cedc8a3d9816b72fa5e48cb9b9215544d3f5977bd198aede70eb52000a8f776ef6d605bc86e9db4d8b2c7d53e61bbed02ce699c39fe4735c3e80015ef1a28e744bcf1a020ec0a62f3b9754d30d1ed14f2c73f6cbdd6656000c393b7d74ef79c301550af0bbacf5d13b0c0f43e34d7b37125a3455ab400bb0f4a04a092af1f767360b9eb059e8f3f2043d7392507671dcf123957c5431d9b8d9795595511aa616e5109e83da2cde0f08784ca2c693327ba96c5aac030eeb0d36e3ea61da07fbb46da06840b47d3c9b44dc1fc58a8ef1a62a89371491fcf025038ae46c68cd80820ea34679e2f508cbbc1d2588e058d09c95cd26cf682b6710aec241c5a6b408a1fd64d578a0018e4)
      (by decide +kernel) (by decide +kernel))

theorem m351 : Minor 10 5 1 9 0 2 13 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m357 : Minor 10 8 1 9 1 4 20 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m363 : Minor 10 11 1 9 2 1 24 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m369 : Minor 10 14 1 9 3 3 24 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m375 : Minor 10 17 1 9 4 0 24 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K0

namespace K1
private def fmt : Layout := ⟨26,10,65535⟩
private def rs := cells 24 12 0x1701601501401301201101000f00e00d00c00b00a009008007006005004003002001000
private def ts := labels 24 0x103002008070080202c0902c04028060280100c0a00c0500c0002408024030200a020050200001c0701c02018090180401406014010100801003

private theorem independent : Independent 10 1 9 4 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 24 240 0xb8f89fb65e995223512c550cfbe65d9a008ca7c1527088f0c335e417ae3d40a1373eb086b1e89471a8a8a9de624115c708b98c61f689404a0d913737000f71d86cc9ea7ecca7a567b32ad7d83f5cbc9c1ced7bf8393c8ca979d000334700319e954cd56371983eb52dfaad63cc51df3d2fd636906e20f0e100045f3082833453289ad75d3b29f7cb263ef0127b323f1a4a9aa3a1a8590027fa8531c40e4420b51811d692efd683fe9e8b97ca8cc081446ecd1493003c3df8d7d1b68e5757b3d4fcdc85f47213375e4f31543826a2fa2d57ab002ad9896ee768f7cc37a622f3526452561bb6cbe8dc4536ae118d7bcb3b00103fa5489a95d5fbcb652c5689e85027cd54a81a3c61f47a4691e782a9002d5334b3e7e4f2890c6db3beb09589a0b2aa8e5772bacc4dbc24ce1760000da83f17b2cfc768257f592279225432c8bdb310d6e510b797c292f88f0004b6c443e1f9c87175a31b7aba03e531d11fb07378b89ec64fdc3aa7b40032d98318242ae4da85735635fc3df0c3255cf306cb90ab2e51fb99a17f002bb12cb8e5b21bf77fc58fd083b1e2b5e4747e2b9d9e5a3000c6f5bd32003f81baa1444d9012b5a7e242b2b2c82b4b4503e80961722c3a68d352d900216c39e556cd259f15bc61ef498be0996386160c0eddfabedb2b994ba300363104bb6216661a96ce180ab836a2b43196b5397cd8de5097bbf7101d001346b03f2a5d604c913eabe3664d6ee0f7bb1b8abfa5bae19558bd66650021073465e60dab47a344200a4321f1081f881f40cc7aa9628897b2f2af003810d2d17a46cbd4ffc14fe58d67d693bbc33790075be3d381006c8246bad397eee047e4a978288ab3e92c4f8fdede7b222d34d0d7f0e2a241ac6abfdb18d1f9deca348c2b2e4efc78f61c310633f819cbf8829e857d58864b225025a195295541d79989d8ed521260dd66a01aa9c848ee5920ec6b27a65e491ae81080b11c9ec5e25270f639726743d87dfda6d685d89d063fbc0c)
      (by decide +kernel) (by decide +kernel))

theorem m351 : Minor 10 5 1 9 0 3 13 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m357 : Minor 10 8 1 9 1 0 20 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m363 : Minor 10 11 1 9 2 2 23 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m369 : Minor 10 14 1 9 3 4 23 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m375 : Minor 10 17 1 9 4 1 24 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K1

namespace K2
private def fmt : Layout := ⟨26,10,65535⟩
private def rs := cells 24 12 0x1701601501401301201101000f00e00d00c00b00a009008007006005004003002001000
private def ts := labels 24 0x40003003008080080302c0a02c0502c00028070280200c0600c010240902404020060200101c0801c030180a018050180001407014020100901004

private theorem independent : Independent 10 1 9 4 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 24 240 0x52f249748f4a3c9150a221b3f77ed41a8ccab8efae7f21a9f38c8c5b09c3efc39bea41191ebee2f54433e6bd52dd40bbb12fa0572afc8b281433b76700157dc7d0d6e52d082578a28311347004c080193ab041646e34ffcdf39400251dbf68e220f0d22cd3559dc82c2beebde17cea0d8e7adcd5c3e7fcd3003668421cde1f72fcfe5e9b3eaeae337b0fcbd3e7b76ca8bd6ec3b0c948002235744b9d1a9041edd57a6bf0135137bfe8f272746a390c8fd3bd04ca000ec467bf882c14f82bb7bac37d274aeca08400ee05467a2a887b04cd41003334a1d7ba2527fec93ce438fda34c05d32db265d0275f5b1234b4ff98000e8fdfbd494bcb4f96a0dbf4ea7553accbcc419b67a4382c57672764a60025c237069c0fffdd645c777be8a268521efbbf90197f0628a61ab6798f0013bee349fd57d57d86738c88a6e6951abd19121be042490c9ec1460101003710465d23f86aa02b1c905c02d336037c5526281c6f251ce958ef1ee40022efdc5fed3af816d0cea791daa40799a8c533048b05f3319f59c14ae3003d39b3376df65ac1928414205831d6989c7072074560902b47fe1018eb00205178c0aff45d87ca8bf209538f8e149295cf46c0ad95b1159546dabc0001332331b8071d6b83a41eb969176899c6551542f3b6e0d15e44c0dc860037d512530dc37c3805909eec75075c09a979d5c570d4aef5e7423f297b002d2c47d0dbb1e2f4f8da609b2b14941663d457844ac00d5585625f98bc00247ebd28176cc6c3906852916a1423070b365b2d6b8669329e2f747a2d00102cd0d1bf1a27b5bdf5ab867faa3c3f8c5c0ae8ec1363efa7bd3b595b116cd7ebb93a3998929a3285cf3419158e7aefafd291b1dc69ae448b2bfb949bda215aaf9b1515f72a0cc94f76043827eaf505682d8d189818d9c314fc45e481ae5c93418c11ee032beda00f28afd1df43614882c18da81df570863e25b5ed1ae3c47968c93686f91a725d4efb75e980bb4f87e0224c1e15)
      (by decide +kernel) (by decide +kernel))

theorem m351 : Minor 10 5 1 9 0 4 13 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m357 : Minor 10 8 1 9 1 1 20 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m363 : Minor 10 11 1 9 2 3 23 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m369 : Minor 10 14 1 9 3 0 24 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m375 : Minor 10 17 1 9 4 2 24 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K2

namespace K3
private def fmt : Layout := ⟨26,10,65535⟩
private def rs := cells 24 12 0x1701601501401301201101000f00e00d00c00b00a009008007006005004003002001000
private def ts := labels 24 0x40103009008090080402c0602c01028080280300c0700c020240a0240502400020070200201c0901c04018060180101408014030100a0100501000

private theorem independent : Independent 10 1 9 4 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 24 240 0x944a4c46937e26379ecc22c4e6046491049441483a41f0ddfbe25d2afc25577abd00d093b98e6512f5fd0c50cda3599c8300fa67ef19662ae4a157f8000009ca59b931fbcadd6a385aea1b0b7ca309373f22de90451c395a21b60000094195013e257a454ea1f6df8defb42ce0009273d00ef9524b4be7ec000003a69737cf5b5d772aa1b2daa86379ebe979adfe98653c125a183a82000003343fe4f54437a90ac31f35cb6d976548547fe6288bbf8e1518600e000003782544cae93613fd68b00d13bbf2f79b6c4de0931443cd535c106f00000887e77ed32bf645faf091c8fc9d103cf458b3c651daf622de590cde00000b592ab5d96a110312209469660c5e9c6dd487dca4d8f71f74a58d58000003e99c3b2fe39948311825e1a5d4bc1c393d2e920354800f37dcf01200000945c344c134996c0e7ec368ddb0c7cb1f88e7464eaa5215ca14a00b000001cd9788f6216cd9f8198dfb361f5434e1d165608e5813a45e40aef50000013b7654c4a8d3922574830af377c953a8418731feecff2418e6195a000002c6018b24b915bf9047e504d485d69302c81be9e00c3cbfbc82c02c00000dc8dc08d13818f95e58ee188584d96dd99d4c9680be3fd47ac89f4b000006b2f06b67fdba99dda88ec1adea75f21be7d0fb961687b1468424d60000087865ac687c9136e14c04e3b049d8c9d61666915db8a60a5b99a3a200000169f82f1381ef6f0d91dc7ea2c2384143239a00873dea538d926d2600000d235b98fbedc5e6267f06d4b9dae4db22e75174873e1524fd63f0d3000001d1862f11b2bd23b5e2538c0a42f3a0fbfc78e4dc0df01624eb1f8a23d179f52df4982a0714840585630c61dc34de07ac408f311932b6dfd099916ce8d328da7444bfcd68853f3e339a31c6a0a15ec3428379fe67b8c0381b8f028fd165d84c21d0c16322573b9e5714ce58906df9e5930988ea8466632492e940dc90a534fdc91480ecd0c4f652c8894669a51c893573b68b8e)
      (by decide +kernel) (by decide +kernel))

theorem m351 : Minor 10 5 1 9 0 0 14 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m357 : Minor 10 8 1 9 1 2 20 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m363 : Minor 10 11 1 9 2 4 23 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m369 : Minor 10 14 1 9 3 1 24 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m375 : Minor 10 17 1 9 4 3 24 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K3

namespace K4
private def fmt : Layout := ⟨26,10,65535⟩
private def rs := cells 24 12 0x1701601501401301201101000f00e00d00c00b00a009008007006005004003002001000
private def ts := labels 24 0x3005030000080a008050080002c0702c02028090280400c0800c030240602401020080200301c0a01c0501c00018070180201409014040100601001

private theorem independent : Independent 10 1 9 4 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 24 240 0xdc28c8f8842ff6437acdc040b3b9ed02dabf1e0ecb682f557d42641d36c7044d93e2451cac4135da0c93271f914db7ea1175a9fccdd0c1804f44aac484542c49490002c105c017c3e39045e987c2615a49086ac2a0f97b1741d0b046ab184c00015f452712bef5fb5be8801ce019bfefaff37387d5f5ce33f2315472260007962fb99852d933a0d63b5c5d9e3fd13612c8c1729aab88b4f897732d00322ca605bf6213eda371deed92b4a5c0ac0f6a4cb993b7d2002d434c000000074000177db003a00022d001290032a00022003b911000132bb687a90003108780be0e91e64514251abd8d66c6fbab801d85f48bd8475f92b1fe003a100b3cd735bc0040ecc95001cef4f3dfef5c1d8fb172fc0f812b5f530023b8058456feb449bdde516d79b9b3d56baae7d92769ff9571a1334c63003e50424f78b2ab1ed886d59fcbc13519178686cd4b7cb0d3ddfecf621e000b27efd12311515cf5749303a35fcaa5b3134454a44c9188e892993a010018de0ecbb9d97068ab75db5dce045c3ad2924f272c6d35e2755b19377d003b8e8a6d632ec901292b7ca8d02577da1f191edc4f7c223d5d3b41e7da00268950216dfa8a1bc0e4de93e28c195f8aebbd14366ae19a0032501000000000ec00e1fe900076003c2000d8003f900014003d50a000951b14e5a0001b6d2bf0e48dc81e491bdc34cb5bb30e07d247666b00385649ae3587bc00124869b38fed5c8c583bacab0199a686e0e4a75e4ca7951bb0e411954e002fcf5e3bcaed2ccc96186d429347639b57a188dfd6e0637935336e4e020024b820deaef8e57ba4967327952516bc3ae63f2a73be4c9dc948fe8bedec13e784db4cc0d17bb2cae40b63df7e860419dbdbdc06c3ce546e867e6136744d99b4309b800f92d12cf6a3a2532794d4018ada805e10ae3f66fe97a900d354d1098d4715ad6370bdac37fa6ac2c74d88614f549df65599f0c1de331eddb6657f242690e30fba022e4ff4cecad0604c2cc348)
      (by decide +kernel) (by decide +kernel))

theorem m351 : Minor 10 5 1 9 0 1 13 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m357 : Minor 10 8 1 9 1 3 19 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m363 : Minor 10 11 1 9 2 0 24 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m369 : Minor 10 14 1 9 3 2 24 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m375 : Minor 10 17 1 9 4 4 24 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K4

theorem pass351 : CheckedAt 351 :=
  pass 351 1110 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K3.m351 K4.m351 K0.m351 K1.m351 K2.m351

theorem pass357 : CheckedAt 357 :=
  pass 357 1129 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K1.m357 K2.m357 K3.m357 K4.m357 K0.m357

theorem pass363 : CheckedAt 363 :=
  pass 363 1148 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K4.m363 K0.m363 K1.m363 K2.m363 K3.m363

theorem pass369 : CheckedAt 369 :=
  pass 369 1167 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m369 K3.m369 K4.m369 K0.m369 K1.m369

theorem pass375 : CheckedAt 375 :=
  pass 375 1186 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m375 K1.m375 K2.m375 K3.m375 K4.m375

theorem verified : Checked [351, 357, 363, 369, 375] :=
  (Checked.cons pass351 (Checked.cons pass357 (Checked.cons pass363 (Checked.cons pass369 (Checked.cons pass375 Checked.nil)))))

end
end EPI.Roster.Five.G351
