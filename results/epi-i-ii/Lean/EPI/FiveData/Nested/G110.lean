import EPI.StripCertificate

/-! Nested exponents for m in [110]. -/
namespace EPI.Roster.Five.G110
open EPI.Packed EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace K0
private def fmt : Layout := ⟨25,10,32767⟩
private def rs := cells 14 12 0xd00c00b00a009008007006005004003002001000
private def ts := labels 14 0x40030340402c0302800024020200401c0101803014000100200c04008010040300000

private theorem independent : Independent 4 2 3 0 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 14 140 0x339000c4d28b3a7400580d9c9000000000011d70d1d0000006bc9068000000000000003b20004bb3530fbc0003acc4c40000000002b10014c8b1d122000dd476e1c0000000003b424bb400000a32e2a300000000000000022d001d0c4cea48400b70bbd0800de06a58f9e6ca9a107936fb44d4a484b4c56382b360a4d97e2b26f68ac5d3fd88d48a3ebe08d924fbf7c520090d852d6bef0973f61ffa17ae10c86055a3152a8de3f088c46ea9bb4b0a2e6448c65a4cc45453818509f73a093f65691c0c8b51b4bc363b089e996d1b7f8b9ac33c70d14c10b9306a9e6ad93cc2eb73038f755e9371ff44be211d1395fb4e6b7)
      (by decide +kernel) (by decide +kernel))

theorem m110 : Minor 4 18 2 3 0 0 14 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K0

namespace K1
private def fmt : Layout := ⟨25,10,32767⟩
private def rs := cells 14 12 0xd00c00b00a009008007006005004003002001000
private def ts := labels 14 0x40040380302c0402801024030200001c0201804014010100300c00008020040400001

private theorem independent : Independent 4 2 3 0 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 14 140 0x28a5cd08002f5107bc624009d00000000000000010b79d0b0000006fc706c0000000000e3c6b7d0008020b7b8b4007400000000002a5560de0031f3bf0ed48002ac000000000000002f7832f700000411f54100000000003e705b7600087f482b8980075c00bf4b5302da5a008d9900c79d9a28455ebe91cfd265e8a77984dc3943c14619af81b0a8151cd9f2d1ebaa3d5c3e7e60c9c3e2997b691a05d7e1e6dc69ba1ec0c083d3912beb50c61697840deeddbdb2d15f0137ccaa5d050fe77448cc34c55b5a11bebae9e3d3702b01da32f1ac55eba2b2abb158feace0e35facfd87236ec6d11d48522b27dfdf5905ddffea)
      (by decide +kernel) (by decide +kernel))

theorem m110 : Minor 4 18 2 3 0 1 14 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K1

namespace K2
private def fmt : Layout := ⟨25,10,32767⟩
private def rs := cells 14 12 0xd00c00b00a009008007006005004003002001000
private def ts := labels 14 0x4403038040300302802024040200101c0301800014020100400c01008030040000002

private theorem independent : Independent 4 2 3 0 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 14 140 0x3c20eec44e52abbbe252eb228b5b000000014cac4fdc0287c8a5117f9e74a2b000000016fa3a8a5cd7c47165ed049fe40400000000c3cebab14b1548bc3899d738b1b00000001ed840e1c70956b1bcb19375ba8f0000000000003e1070ed00310d18b70000014c31305632c7b6279ff516fe7bbc53ca62dce8c785087937fd3988427eb8ddc9f98a5d51be2cd28cce44acac7e3e87cfc4176ebdbeb6282244f496080a1e5fb0901695da81d86ee623fbe432e0e1475df0f1f5b1623336ad87d0b3a1b03812d1620ad54c896a646a157bafdf643af8e6fbc2fdf95aad9e3e97bb30ee4e60be15eaf9e7706461ef29e1a345c)
      (by decide +kernel) (by decide +kernel))

theorem m110 : Minor 4 18 2 3 0 2 14 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K2

namespace K3
private def fmt : Layout := ⟨25,10,32767⟩
private def rs := cells 14 12 0xd00c00b00a009008007006005004003002001000
private def ts := labels 14 0x440403c030300402803024000200201c0401801014030100000c02008040040100003

private theorem independent : Independent 4 2 3 0 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 14 140 0x3bc00c3ad24ac930036a043ed0000000000535635340000227eb227000000000000000f900006440ef6f10010c173a10000000000bc4004318e9bd40002bd6327100000000008c7988c400000c89b4c800000000000000042800bccc8cd66900194cecc25616bbec038f2fe42684b9c094a8e59e420e895d90ba766c3e93c0766d91dd8b6b7d342d89459572ea7833f38acb6d86831d994549e2cfe720f2cfcb298b71223d3cd900ddae5f4c19bb2653e83e513f28f5651da66bf6c5c796a42411360ab6faa35875b5de8d92ea302c03bd78199d79ad0b5c581cf5b905f1720a1be6b2f1d746d4339e6dff3069a0c817)
      (by decide +kernel) (by decide +kernel))

theorem m110 : Minor 4 18 2 3 0 3 14 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K3

namespace K4
private def fmt : Layout := ⟨25,10,32767⟩
private def rs := cells 14 12 0xd00c00b00a009008007006005004003002001000
private def ts := labels 14 0x480303c040340302804024010200301c0001802014040100100c03008000040200004

private theorem independent : Independent 4 2 3 0 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 14 140 0x1879c750008a778216eb00112000000000000000670c56700000010f74100000000000c2cf248800b6fe605c600039d0000000000d44acd00002f463e6aed001100000000000000007604d76000001a12eda100000000002fb3f24000db5849e5b20024b0c29cf66b16d9f2382c76990ef80cb47319663a1c7957a9b2c0ed1572e44fe00705ea1ce6728ba20fc828ab68358cb0653e2eee57828d6eb59b2fdd1d307edcb345f0ba36d93763c8c615ed3484e5444a9251b8c34a361bdc2a3cbdfdc3445460f5b6f9f178faa0cee260d979e7eb1240015a9922f4d529a594d9661547620b6ce66b0e61327c649327730ea)
      (by decide +kernel) (by decide +kernel))

theorem m110 : Minor 4 18 2 3 0 4 14 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K4

theorem pass110 : CheckedAt 110 :=
  pass 110 348 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m110 K1.m110 K2.m110 K3.m110 K4.m110

theorem verified : Checked [110] :=
  (Checked.cons pass110 Checked.nil)

end
end EPI.Roster.Five.G110
