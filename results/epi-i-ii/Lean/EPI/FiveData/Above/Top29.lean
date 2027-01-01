import EPI.UpperInputs
import EPI.WideCheck

namespace EPI.Roster.Upper
open EPI.Sextic EPI.Roster.Five
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Top29

namespace K0
private def ts := labels 18 0x80109401080010740206c0106002058010500004c020440103c000380203001028000240201c010140001002
private def segments : List Wide.Segment :=
  [⟨.matching 0,0,1⟩,
  ⟨.matching 1,0,1⟩,
  ⟨.opposite 0 false 0,0,3⟩,
  ⟨.opposite 0 false 1,0,1⟩,
  ⟨.opposite 0 true 0,0,3⟩,
  ⟨.opposite 0 true 1,0,1⟩,
  ⟨.opposite 1 false 0,0,3⟩,
  ⟨.opposite 1 false 1,0,1⟩,
  ⟨.opposite 1 true 0,0,3⟩,
  ⟨.opposite 1 true 1,0,1⟩]
private def proposed : List ℕ := [
  0x23cf71ad00383267630011a22bdf0001b3c062a5ec30024bd128f0019ef5616000842a5c500229d76a3293ab0016da2565001e26090f00062244ae0011d59a4615f29001236bd3a00311fea55002dfd228d003e846469bb6080037fa49bd0001c82f2f0016b3943e002c164697e9ff600341ecdb9002f723fbc003a5ee3650011cda8fcc4e9800237b3e060015bdb10600335a66e8002fe86d36e9d23a17b30549c6a5a5edd97d9ff996d9be1315bc3bb5de275e13e925ba9529c5d1d92590bea9df1e41388acbd158f00394b47800006354690001a4873060002531220795a1839ee469eba4516c3898da0f0b70828b0c41bf12346d47bd529d4f85b123243dd25503e897d7468ffd37d60bba000f9e0fc60031b6501d002c8a23d600011b80aba9687b79adaf58ed0a179425a45ab6cc455756f5605f8937b547ef9a76a32ece1761e1b9eae951908a15882cb3df23d0024bf9de6000bee65980039681653000c30dca6d1e73c6108926e5beb888cd18f6f9eeae378149a74caa81d4b39654b0e6b40d0647fb00881e637cd7e326c8112554c8]

private theorem independent : Independent 2 3 0 5 ts :=
  Wide.check segments 18 proposed (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem m29 : Minor 2 35 3 0 2 4 17 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m35 : Minor 2 38 3 0 3 1 18 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m41 : Minor 2 41 3 0 4 3 18 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m47 : Minor 2 44 3 0 5 0 18 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K0

namespace K1
private def ts := labels 18 0x8c01080020780106c020640105c000580205001048000440203c010340003002028010200001c020140100c00
private def segments : List Wide.Segment :=
  [⟨.matching 0,0,1⟩,
  ⟨.matching 1,0,1⟩,
  ⟨.opposite 0 false 0,0,3⟩,
  ⟨.opposite 0 false 1,0,1⟩,
  ⟨.opposite 0 true 0,0,3⟩,
  ⟨.opposite 0 true 1,0,1⟩,
  ⟨.opposite 1 false 0,0,3⟩,
  ⟨.opposite 1 false 1,0,1⟩,
  ⟨.opposite 1 true 0,0,3⟩,
  ⟨.opposite 1 true 1,0,1⟩]
private def proposed : List ℕ := [
  0x35ea200800389184310025fca8cc000fafc13e69cb2002426999100090db7bd00051ca55b003b552aa3dc1cc001144d2bf003a401460001f77a9ee000d680dcf7af4600297d45470027db6b12000ae69186003dd18c4b27c87002716aae9000d5f3e6b00314a187c0029a0ae958b9a99471bcf36d0b7fb2f44559bb1af64acb91803a7bfa3ad6b07232f67f43b809ea8a5dc38a91d33ea5e55385e5f5000a231367003e42b811000c11bee700238df335c35882eb06c284e80964f24b255ac9bbabf27be9e2e0df7634d0f3d368e67efe53a27ba9ea7bafb7d7e3f819e97cea1000895089d0003b37d4200018116f60011024449d807ba00239ca25c741650df9a4748e15c65d240e6fa05ac095f56763b203830c5f30c5b392f0651a277f1938c9ed15000ebfacec001d22c9ee00132300ec00149e4de1c68ff4ed6e848016548f64627880046098197afc7f611c5e6ab0b984024b9a096299b17751a3a1d367c47b03b799a6b0033c96a56000a0c986e0023295eea003dfc82eefc9c9002c9d1c6200277e1aea0019f87bc800153e180e60246]

private theorem independent : Independent 2 3 0 5 ts :=
  Wide.check segments 18 proposed (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem m29 : Minor 2 35 3 0 2 0 18 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m35 : Minor 2 38 3 0 3 2 18 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m41 : Minor 2 41 3 0 4 4 18 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m47 : Minor 2 44 3 0 5 1 18 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K1

namespace K2
private def ts := labels 18 0x8c020840107802070010640205c010540005002048010400003c020340102c000280202001018000140200c01
private def segments : List Wide.Segment :=
  [⟨.matching 0,0,1⟩,
  ⟨.matching 1,0,1⟩,
  ⟨.opposite 0 false 0,0,3⟩,
  ⟨.opposite 0 false 1,0,1⟩,
  ⟨.opposite 0 true 0,0,3⟩,
  ⟨.opposite 0 true 1,0,1⟩,
  ⟨.opposite 1 false 0,0,3⟩,
  ⟨.opposite 1 false 1,0,1⟩,
  ⟨.opposite 1 true 0,0,3⟩,
  ⟨.opposite 1 true 1,0,1⟩]
private def proposed : List ℕ := [
  0x142d938e000f40a41a000643c2bc002aae13b06bf6e003997153d00351b0ef300178eb6d40001f0779822b9d0005782d0e00053cdfa500168e261f003245623858a3c0023dcb0210024852c7e00112845ae001606918616977003fb5411700326acdc6003db2d826001f9a6f80242160027c8e4ea001da16eac00191000030026019a2aa81963e9e5b6d4911a68a5a23b900b961ef3d7d4ee17375f71c0c3805d09edca26167a466d87e1b8c23dc6fe30393d0002e8ea558002d762720000c05abe500228ec44842eca5ea2014c2be47c24767ba6ea066a70757f95c59933554a0d6209f361b19634b9f58b3ac4ac08a14db2f9d06ce800033f5aaf0016aeec250012e855650027093ddefbd90986d0d92b6c48b3f319c1f98c9179e1e8734d4c9a175e6701c0998d3acf3ddda2dfcd1852efe0f406d65ba30b100299a8b8f002277f89c00301602ab002904d921b64ab35200e9f4e9d95d78ed56e1c850a2a10c5662e0460171ca544412dc61d6045917915ad0e39beebbfe1c4ea5a310031d478640003e9bc27001c28f5f9002bc9b254638f8]

private theorem independent : Independent 2 3 0 5 ts :=
  Wide.check segments 18 proposed (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem m29 : Minor 2 35 3 0 2 1 18 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m35 : Minor 2 38 3 0 3 3 18 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m41 : Minor 2 41 3 0 4 0 18 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m47 : Minor 2 44 3 0 5 2 18 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K2

namespace K3
private def ts := labels 18 0x4010840207c01070020680105c020540104c000480204001038000340202c010240002002018010100000c02
private def segments : List Wide.Segment :=
  [⟨.matching 0,0,1⟩,
  ⟨.matching 1,0,1⟩,
  ⟨.opposite 0 false 0,0,3⟩,
  ⟨.opposite 0 false 1,0,1⟩,
  ⟨.opposite 0 true 0,0,3⟩,
  ⟨.opposite 0 true 1,0,1⟩,
  ⟨.opposite 1 false 0,0,3⟩,
  ⟨.opposite 1 false 1,0,1⟩,
  ⟨.opposite 1 true 0,0,3⟩,
  ⟨.opposite 1 true 1,0,1⟩]
private def proposed : List ℕ := [
  0x3b278ef100111cd437003679841100201b6d90d9fad0019f10fe8003ef27815001f3251d0002699c3134e457003c4b3ee5003f9fbd9d002cb95d140038b87a3821f7b001cd4a7e00039eb03820009643652003384710f2692e002d338ab50034629da900264d9296002df4f314015710023b1c89d003c3eb56e000a72c73e0038a885630d83c001688803f002e80e9eb002a44ba2a000ab1f0429be1b8753d6aba8e1d375c1640e9f9b1d9980b2d6dadebb60e78206c1ae71d884c79aff0c786a7a27ede6deb4e444c5001ac01106003d4048df00203cabdd0019b7158e1305cd8c1434353d5670bff040b37d790174e50e4550866f092694bb78bd2a37908836f46cdf3716b1172ae37d867470016c345b000142e471d0000de6afb002dfe95d93de77888451111887b423257130348e09648b111ef88bdaf5076f668dc0b77f2dfca5bcf4486d93174580d82a21518a00051c8a4c003af897d7001d00820c003e19a7f92d8fcd6c9581918f52b6b262b7734b1ca56c1b7505fba036ad289f14cdd40a53620c688846703ad63df6fe74fd7e91c]

private theorem independent : Independent 2 3 0 5 ts :=
  Wide.check segments 18 proposed (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem m29 : Minor 2 35 3 0 2 2 17 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m35 : Minor 2 38 3 0 3 4 17 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m41 : Minor 2 41 3 0 4 1 18 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m47 : Minor 2 44 3 0 5 3 18 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K3

namespace K4
private def ts := labels 18 0x8000880107c02074010680206001058000540204c010440004002038010300002c020240101c000180201001
private def segments : List Wide.Segment :=
  [⟨.matching 0,0,1⟩,
  ⟨.matching 1,0,1⟩,
  ⟨.opposite 0 false 0,0,3⟩,
  ⟨.opposite 0 false 1,0,1⟩,
  ⟨.opposite 0 true 0,0,3⟩,
  ⟨.opposite 0 true 1,0,1⟩,
  ⟨.opposite 1 false 0,0,3⟩,
  ⟨.opposite 1 false 1,0,1⟩,
  ⟨.opposite 1 true 0,0,3⟩,
  ⟨.opposite 1 true 1,0,1⟩]
private def proposed : List ℕ := [
  0x114c5be6001d7607fc000c093a380013b410ee06255002bb111c40033002953003f6f7cc500073d60afd8ff20039d215b900133f240a0005c77e34001fea019422f5000351404c0000403a218001ba407510034ddd7c344f59003334d41c00220e0db3001e58531f001223f6f2a811d0000df2f1c001f5662fb0018b13590001b5310297618c5ba41a2dbd7b1311d5cd1752fd2f3bb3e4869a873c35ba3d317e57384553481d6e83b9dba4c4bb6e60b9ffe3b500306ec83f001ac1445900374fd2910003ac81818c1d1309375cb5cc4f93d80c34f63153ff11ea5406f3540ececedfab98cf3a9a2848d5b0024c4bb0e0d91284ff4ea8700278f4310002f469f3600060ad49b00116b4fee1f93a6ab4ed8c7aaab86803ebfd3e52232b2795e6880f8585594f203b76654eb186e45027a712120d7db93e829c97c800263f9f9a0002d0ef6c00273d58c000001883c8c953518b8f9c5245628ea010d8a06a90ab971f33dd964608ece6e3e61059a95df183cf75616ec8968d9cab795f41e16001ca710980034e7d156002b1fdb740014b703550ce18]

private theorem independent : Independent 2 3 0 5 ts :=
  Wide.check segments 18 proposed (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem m29 : Minor 2 35 3 0 2 3 17 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m35 : Minor 2 38 3 0 3 0 18 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m41 : Minor 2 41 3 0 4 2 18 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m47 : Minor 2 44 3 0 5 4 18 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K4

theorem m29 : At 29 := by
  have f : First 92 29 := by unfold First;decide +kernel
  have a : Parameters 92 29 2 35 1 2 3 := by
    constructor <;> decide +kernel
  exact Upper.pass f a (by decide +kernel) K1.m29 K2.m29 K3.m29 K4.m29 K0.m29

theorem m35 : At 35 := by
  have f : First 111 35 := by unfold First;decide +kernel
  have a : Parameters 111 35 2 38 1 3 3 := by
    constructor <;> decide +kernel
  exact Upper.pass f a (by decide +kernel) K4.m35 K0.m35 K1.m35 K2.m35 K3.m35

theorem m41 : At 41 := by
  have f : First 130 41 := by unfold First;decide +kernel
  have a : Parameters 130 41 2 41 1 4 3 := by
    constructor <;> decide +kernel
  exact Upper.pass f a (by decide +kernel) K2.m41 K3.m41 K4.m41 K0.m41 K1.m41

theorem m47 : At 47 := by
  have f : First 149 47 := by unfold First;decide +kernel
  have a : Parameters 149 47 2 44 1 5 3 := by
    constructor <;> decide +kernel
  exact Upper.pass f a (by decide +kernel) K0.m47 K1.m47 K2.m47 K3.m47 K4.m47

theorem verified : Upper.Checked [29, 35, 41, 47] :=
  (Upper.Checked.cons m29 (Upper.Checked.cons m35 (Upper.Checked.cons m41 (Upper.Checked.cons m47 Upper.Checked.nil))))

end Top29
end
end EPI.Roster.Upper
