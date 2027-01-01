import EPI.StripCertificate

/-! Nested exponents for m in [277, 283, 289, 295, 301]. -/
namespace EPI.Roster.Five.G277
open EPI.Packed EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace K0
private def fmt : Layout := ⟨26,10,65535⟩
private def rs := cells 20 12 0x1301201101000f00e00d00c00b00a009008007006005004003002001000
private def ts := labels 20 0x80600801030060300102c0802c0300c04028050280002407024020200401c0601c01018080180301405014000100701002

private theorem independent : Independent 8 1 7 4 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 20 200 0x4312b4e72d1d96d7296f439869208bc91452417f05e027dfb5ee81141a5f9a208f8935c20d94a97ef7b654dcd993979b47b6ce400f624a0942a601fade78cb45ba5eb6c9e7c37b8bab6a878a800a36175c19e6f7d65706f45e945d4905f8d3bf8fbe67189bc009d6a0621329ae4c18ddc5128e621528f4de85b9aed383f2400fcddd02afc65fbd17b61493638f1b436642bcb6e44b29c800028944d6ce1dd6af41b261f78bf91fbc17227a93d3cc281bc0040ac1beefe865175dd24087edf4706a87442bcda4049ba7c00dcbe322fd062a4a469fadb83c8f88d3e04c425de86df3e7000993eb66450f07d7927e528cfac3bdd41ae7d412278f78df000840897b5f3fb39f719dfe7eef6d7897bb7e92bf8a989726000d91a82649603d5e4e461659c09e9503c5e5e21b64f5a0024000a721f515310f6be1c1b9418e74763b05e95f1184ca99b14008461d7b0bbcf630c42f220720d56737c75af1ba099255d80000c732f30928d7a86f48e811672943f8b6ae3a3ef0a27318c00a24ed5d27f907812110d6e73d6aa4c35a2497c684acf16fbc5e5d6ee53c52046823787d68eedb46f37975e020152c0e4e2c5f5812f6412af1c59a963c6f0ca166f1e586f7e9024d0d5de62eaeac2ae152d4a3374966b05d38871852dc8c1c60bcaec318d83e9d2631b884509b1cc88e479f500aa79632ebe496b3)
      (by decide +kernel) (by decide +kernel))

theorem m277 : Minor 8 6 1 7 0 2 13 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m283 : Minor 8 9 1 7 1 4 18 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m289 : Minor 8 12 1 7 2 1 20 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m295 : Minor 8 15 1 7 3 3 20 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m301 : Minor 8 18 1 7 4 0 20 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K0

namespace K1
private def fmt : Layout := ⟨26,10,65535⟩
private def rs := cells 20 12 0x1301201101000f00e00d00c00b00a009008007006005004003002001000
private def ts := labels 20 0x100802030070300202c0400c0500c0002806028010240802403020050200001c0701c020180401406014010100801003

private theorem independent : Independent 8 1 7 4 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 20 200 0xb8c79f3d0d84ba2209e385320a40a2fdf548ed66d368ef28a2408fa62d9ae489ca8ee0cc23bf800f7854749adba43197c23d0012c6ce8b6a0ee73ef9cf78538d5c04a1153f05eacbd2e4f300111727833a5ca4eddb1603e096b9d2c73eb557097d93acbc003325dd798ad330cde31020a2252ed84f86a71ea6438ecd1d00307b0a3cf1c6f493df23da1ce452a7992bf71190064378b80024159545080d58408ab08b50c216772e638af111fab8dc66002929e1f887cf7cb065285d8884514d81833cb2178679989a003921294b1e39ab54c5d5aa755a54d4b7be21c20b6b560d3e000a5122c968fa3e964020511807dcf91911dde5eb672ce06700214b8b553aeed0081509233fa5a469cd9e58d57905d88f5a00189217e134dc359ccc6081901702fb1508eb9b4ae40479190013f24eaed2afd2200eaa9a29f0eafd5a91fb0d02a7a2171f0025c28531cbce78fcff5605b00e92289af14b4dbe88335aac003ea32ffafb6624cc004c40349de554f023110b1d254211d400146c9f8df825afb6764383d234b84645af74ed458ffa6232bac9a5be96c42b356f8ead86b5d627192c71036fe9d63a2e7abff2676f29c748445d50158d6b8f6201ec16112ee2dca0488322411192513dbdf7e16bb9547784d91d305cfcb00f181a7b405e797836cc28ea296a092c7e8f1541f5372d10eed1a616bb2c)
      (by decide +kernel) (by decide +kernel))

theorem m277 : Minor 8 6 1 7 0 3 13 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m283 : Minor 8 9 1 7 1 0 18 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m289 : Minor 8 12 1 7 2 2 19 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m295 : Minor 8 15 1 7 3 4 19 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m301 : Minor 8 18 1 7 4 1 20 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K1

namespace K2
private def fmt : Layout := ⟨26,10,65535⟩
private def rs := cells 20 12 0x1301201101000f00e00d00c00b00a009008007006005004003002001000
private def ts := labels 20 0x40000803030080300302c0502c0000c0600c01028070280202404020060200101c0801c030180501800014070140201004

private theorem independent : Independent 8 1 7 4 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 20 200 0x52dde12722a96fa545cb8fc50f53b2e8be2bc2dc315345b26befc5af4d1c09f0f12a87129278aec07de64ad9cd2f0435441f0026b888a0ae947c66d5f675523d8e4551ad90f78cb499cb7a00006ad5cdbd1e9353e136cbef79add79954627bfcc9a9b15c0014da2a62a477ed34f649eb895a994faeb5ec97265c190ea200119aafad576c8a67a16162b712296f3c16b213f626abe273000e6efd580683fb476a832557381f0f1361315b1484b7bb6f001fabfcadddddf47169ce15e0839dd1da4131daa8b81572f600237bf9568961d0e8dbb1dac584f41eec9f340fb08a31aeff003dfa6854c48c0b8b7418ff002a8519a41d32e2c6dea82b7600189af4dfb0c9b0f0e9b40918a546392e468a8de5a300dde2003afd3668f982dc6074ce73749059d1970c6e25b09a76c6b10000d1841da309d13ab91fe0d87128ca64efec32599383af40001fb392e6c029b4ea5c7e68c480fbcff81faa1e5eaa60b1a200398afec2254c2823795480d62766eb92f615b26204cb4edc002e0fae87e2e470bb65815eadaa1f6b7620822d350a54bbc11167570bceae1c770a41daddca4141523278d59076b454821b94b8cbc9626c550124a1cf4449aab80d96386848b11d9f78ecfc518077b4908a6acf5b238155f1ffae429648ac0bfe617fa7861877b18aa8a640005273ec9b3b28ac61f060a461bc56ffe0)
      (by decide +kernel) (by decide +kernel))

theorem m277 : Minor 8 6 1 7 0 4 12 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m283 : Minor 8 9 1 7 1 1 18 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m289 : Minor 8 12 1 7 2 3 19 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m295 : Minor 8 15 1 7 3 0 20 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m301 : Minor 8 18 1 7 4 2 20 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K2

namespace K3
private def fmt : Layout := ⟨26,10,65535⟩
private def rs := cells 20 12 0x1301201101000f00e00d00c00b00a009008007006005004003002001000
private def ts := labels 20 0x401034070300402c0602c0100c0700c0202808028030240502400020070200201c04018060180101408014030100501000

private theorem independent : Independent 8 1 7 4 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 20 200 0x944a4768c996d41e073724697a4feedd6e0237425fd015fe3a577abe778c555a37874bd7d24e77415c0b85da2b6d38686a5d00000b0cd59bbf05fe40631c16412b55b01f6680dcadf2b93b00000966d50babcfcfc9077ada9e89aa809ece3b02fc64c45300000b9cadd03419920ac7a3238679f0c367e878b47fbf8ded000000b764887c38923171da410922b55017c54d6c2ed1159a00000b967d7a6e0c283f3191b18e904cdad681382705dcce3a00000ae1931ea839603978f8112ebad26db400d7541dc4f47d0000044d9ff534a081b04c2498dbdb65f405358ae2b08287ea0000046d041ebb589707eb7ee9c6d96a3e9e44db1f59dce81900000ff23d2756d4f1a2861fdedd294729e13bcacdeb6894ec00000c188007a6f147e85e3392250de5f6edc985c7e142e73f00000cb062138e0fe7ea7c3042f39a73df78e45762a74272c100000a261c909843d98689d50cd08dfa1421e7b2505d5c841c0000016fb5f9dcbd56f8416a44f9fff9a3b5661ab7ca7167da00000fc6e704d25bd3f9550739767afb501a333e778a7647bb23d17e03599ff312a387153baebbc9726818317cb73a35d560916cea83b09b32daaf95b48b4e979b1e94fa48837acb3a42401b8f06c80b034a5efda3f15135ce3f12ce6ea5886c5b11fe2763249d205cf7f303077ed27ab6c39c683e6379f266c6a0a484)
      (by decide +kernel) (by decide +kernel))

theorem m277 : Minor 8 6 1 7 0 0 13 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m283 : Minor 8 9 1 7 1 2 18 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m289 : Minor 8 12 1 7 2 4 19 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m295 : Minor 8 15 1 7 3 1 20 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m301 : Minor 8 18 1 7 4 3 20 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K3

namespace K4
private def fmt : Layout := ⟨26,10,65535⟩
private def rs := cells 20 12 0x1301201101000f00e00d00c00b00a009008007006005004003002001000
private def ts := labels 20 0x80500800030050300002c0702c0200c0800c03028040240602401020080200301c0501c000180701802014040100601001

private theorem independent : Independent 8 1 7 4 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 20 200 0xe28bf6b387fe1f9a5212a30b4cf351979706ccd68618dfaa9ada872b908572deeb4ad193d304ebea4dbc822da1fdfd46a895370007b87083c6c15e121e66484044ba9951396bf68c4add0f608008b11a745f45b1f3fcade71e19f4306e675a8b6d27cc88fdc006589e99e3ab92a06ab9f4b3d6c82c04c4eebf385585630000000009003d9344000dbd90000900000344002e4e92e400280001012def7bc601cadf3d98a7b64e84ffe84b1e8895f593720005797aa7d26bdf5613834de4db866c7b539ef7af1d6adcea00021a6fdde8e892a5b3ff9404323db6026aa360e3e5edad840008f6da7024e510fbe1c75abad328896120172343e698f2a4400d8ca626a9db54c4d4782701e195f7a5306948349db4a8f48002ed25d0be75cadcfcc1e99edaca464cde06084a1a3d4c0000000192001b27a0005c9b200192000007a00016b761680028400a95715614ca755acd751e2eb4529edb653875c9d04202b6400f41960b493412c3b51f3cbd0a14524c1f56ee7b71f25eb1c00c57463a0912696f5525cf9c73dc7751f12a0768c0fbc44a3b0033934d7219645e1b503a8d53f8082a8970486f61229605cd991c7801498cf5a621f68dfc1d9889bb0b1cd0c2a886b79b2a476f806eedbdfd6c5d19255c7f677bf2990373d5bca5217eb78536d1dda7a579ae9d9be9b6df8a492b9f59038f9cd96a)
      (by decide +kernel) (by decide +kernel))

theorem m277 : Minor 8 6 1 7 0 1 12 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m283 : Minor 8 9 1 7 1 3 18 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m289 : Minor 8 12 1 7 2 0 20 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m295 : Minor 8 15 1 7 3 2 20 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

theorem m301 : Minor 8 18 1 7 4 4 20 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K4

theorem pass277 : CheckedAt 277 :=
  pass 277 876 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K3.m277 K4.m277 K0.m277 K1.m277 K2.m277

theorem pass283 : CheckedAt 283 :=
  pass 283 895 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K1.m283 K2.m283 K3.m283 K4.m283 K0.m283

theorem pass289 : CheckedAt 289 :=
  pass 289 914 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K4.m289 K0.m289 K1.m289 K2.m289 K3.m289

theorem pass295 : CheckedAt 295 :=
  pass 295 933 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m295 K3.m295 K4.m295 K0.m295 K1.m295

theorem pass301 : CheckedAt 301 :=
  pass 301 952 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m301 K1.m301 K2.m301 K3.m301 K4.m301

theorem verified : Checked [277, 283, 289, 295, 301] :=
  (Checked.cons pass277 (Checked.cons pass283 (Checked.cons pass289 (Checked.cons pass295 (Checked.cons pass301 Checked.nil)))))

end
end EPI.Roster.Five.G277
