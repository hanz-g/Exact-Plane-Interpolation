import EPI.StripCertificate

/-! Nested exponents for m in [992]. -/
namespace EPI.Roster.Five.G992
open EPI.Packed EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace K0
private def fmt : Layout := ⟨26,10,65535⟩
private def rs := cells 17 12 0x1000f00e00d00c00b00a009008007006005004003002001000
private def ts := labels 17 0x81a00815008100080b008060080100417004120040d004080040300019000140000f0000a0000500000

private theorem independent : Independent 26 0 26 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 17 170 0x71eacc9ec63aedbe29ac2ae75506a9bd355c425c4236f31d8fbe1fc41feb8bc55a9d2ff530042c642b0d530e25c652496a93e513d4ba7c67a5c3d86729710ce789fbf754cb53cf918dd2f4fe5a5a656db0f42a40d3aef30a828d6b28ae2801c50ef0e9f4cc524b63bbee97a9ca1c14bc445d42a664d21e218f6098fe180a5f4f25d91ddb57de0dec54ece2f22050df71a7b4b81b1163b282d4f250277e0a9ef2b9effadba740d5cca966d3fa2ef56231b4eedcc8aa3cc4dc1b2a944555d066080948bc7da1a7e3955c7872949247c11621f6cb19179e5822b11dc3711b868d91e071e8a08ae74ac8b09308ef795be52176326c0f15e47abae104d411d3665a5b65ec0f316d2fe8eb84a1da9a59aac17516aa193f0730030210f47e34d800bc320f9e379cc07c2d73cac5d1833508ab367d83e05a92ee5ef28f916c2a436e380167527ef7724272183ddabd36c66aae6ae1ed1de5d60d908bdf4c5bc7e0dc0717cf51661b28a1225367)
      (by decide +kernel) (by decide +kernel))

theorem m992 : Minor 26 2 0 26 5 0 17 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K0

namespace K1
private def fmt : Layout := ⟨25,10,32767⟩
private def rs := cells 16 12 0xf00e00d00c00b00a009008007006005004003002001000
private def ts := labels 16 0x816008110080c008070080200418004130040e00409004040001a00015000100000b0000600001

private theorem independent : Independent 26 0 26 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 16 160 0xa03486842606b5f9c30560f2aa4420e215cf2e8e35cb8848b4b57df1b8b330d55807c7e5d1f90b56e65d3e6262e1c20936618e35eee2f16a87d306f7df57ea5b019a833ca1eb57f876c0c5e2555a2669f35e4092c1cc729c8d9457738e53e2e93e9239621cf356fca10e8bbf8b30d8e12f41c4058213dc8627084de4e318e05b00cd8586ccc667eb272535156c49440e0dc3e89eebac2e1af5bdc2897841d03f3387a70db7d8066dd697a697039ddfdcc29b691da938ea09968f0ed27afe81bf64d1336169f44bb58c79b0afd753e9995f5a0b4cd9c776c8d5f80a770a7c0364282db6e425846512449aad44a4462d4419dbba645ea07bcf921889e47bb7e2f3f2100c857bce0badccd0b5c8c557b3ba04e77799a5bc3ad70715a3c58ae5505a0d79f9e49b21d4a2901728ea493c5fbc696ae62d98b79ae002b1a4ce4d96628c)
      (by decide +kernel) (by decide +kernel))

theorem m992 : Minor 26 2 0 26 5 1 16 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K1

namespace K2
private def fmt : Layout := ⟨25,10,32767⟩
private def rs := cells 16 12 0xf00e00d00c00b00a009008007006005004003002001000
private def ts := labels 16 0x817008120080d008080080300419004140040f0040a004050040000016000110000c0000700002

private theorem independent : Independent 26 0 26 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 16 160 0xba0f6c18846dfd1b96b2470b2041a40178daa8cbb83cbfb99dcf940e00338fdc07eb44f3058250f88b9e147c757e981c079c12b735c9fb4e7b17437111887fea69cd30f9761827e4ff7378aef842cd7befeb71de85006ce56da76c1d35a1f19b16f59f1b87c055b11b490fbc32b0a95fe9078f48d21778239dd9d2b25dd833cbd36916b9d23968d4f04438962cd039c238e5fba4b65a637c9bb98023fe44483c486d21dd38255d471e42bb81c3fc4a05c5a02854b4bc70b225f9d1ae1108fdeaa5c4b240efb07ac6be03fe0bcf7b257b942fb51da7dfb7019d261dc0fa249b3d72310b3036f75f88575ab5ec86d16e18a12e6f17b806865fb36a7c359d7da35df6a85582f32547de3a9104f48ef08726480c1d57af1740707d63f23182c6bbe0e9ab9c5cdd864b7339f85bd8329900736cb0fc13104b750446f52165f0b795ba)
      (by decide +kernel) (by decide +kernel))

theorem m992 : Minor 26 2 0 26 5 2 16 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K2

namespace K3
private def fmt : Layout := ⟨25,10,32767⟩
private def rs := cells 16 12 0xf00e00d00c00b00a009008007006005004003002001000
private def ts := labels 16 0x818008130080e00809008040041a00415004100040b004060040100017000120000d0000800003

private theorem independent : Independent 26 0 26 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 16 160 0xbd88adc928dd6f30ada9b23d6625a7fe6872dce74413a81c2e620e443559abb985b28364f38617d0a673d790d963082c4e67a864e40e6caedb903fe21423b49ada2b7ad1b83fd8e152989ffb890585a15b1fb1449b797cb87c0e68637d7a3229229aad81976aca9fed69629d313676d2f0971eed7386e8b594e4a4a659a8b38ed8504d6a62335e4245d4d5d6d20d1b0e745b68fb41f9179344a24b65059f66db04ad5751d7e1d97a9c746af9cf0cb82d4a83c1393dc9cc95aeb5fd4c25335df02f2bdb30e396eff396fbd6563a9a418892a94a22aad5ffddf13d59f4e0bbfa4b7a2b7d0fc5dd9e037f6c58f0922e784c0aa4f9562d8fc8070876e55f5f52b612472cfc420c30f1e121aebe47d680ee314da134eeebb3d1b5d0b014bd4c6cc3966861ec6c3fc15c800f691231646a56dc58d426362277ad1e651b511eace921ec)
      (by decide +kernel) (by decide +kernel))

theorem m992 : Minor 26 2 0 26 5 3 16 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K3

namespace K4
private def fmt : Layout := ⟨25,10,32767⟩
private def rs := cells 16 12 0xf00e00d00c00b00a009008007006005004003002001000
private def ts := labels 16 0x819008140080f0080a008050080000416004110040c004070040200018000130000e0000900004

private theorem independent : Independent 26 0 26 5 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 16 160 0xe79798f0670d2b46dfaab4b521264cc6f9aae5d9c71f6aa61a20d36914f795bd4bf92ea31dec1fcdaaea3c6b91ce4e762db35efba653ddf471a324d5cec808aaf9858d206ad270aebeb271d9c08be8bbd0d6560ac0f863c135fa0d0889b0b13a0eb9139b0dafedaec350dc0f86df8dec110315f10e1d482551d27dc85b39ab5b631e4584fab9faac660cce68271aa1498eb71e0356289b225221e63ba18539267bc53fea31380b824636c677ad7c557ce5f78940a5fcbdeb9ea05a5d9809618bbc6acd1f949c44ced1fe648ba59876a30fd49b24caaa8be9d9f08bf5e222e0a2a722506f87c64bfd8fab11fbc2c99d7789c57be5cee5dd498b88ae43c411b27ed31942adbbc9d94b59270099bb10ca35372de0468d19da40bfb98b0827622a5879470d692def0fd6b4c71b47bf7f06238ce4e20b84833bbfac335f27a2af63a1)
      (by decide +kernel) (by decide +kernel))

theorem m992 : Minor 26 2 0 26 5 4 16 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K4

theorem pass992 : CheckedAt 992 :=
  pass 992 3137 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m992 K1.m992 K2.m992 K3.m992 K4.m992

theorem verified : Checked [992] :=
  (Checked.cons pass992 Checked.nil)

end
end EPI.Roster.Five.G992
