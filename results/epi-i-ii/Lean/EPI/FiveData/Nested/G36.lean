import EPI.StripCertificate

/-! Nested exponents for m in [36]. -/
namespace EPI.Roster.Five.G36
open EPI.Packed EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace K0
private def fmt : Layout := ⟨25,10,32767⟩
private def rs := cells 10 12 0x9008007006005004003002001000
private def ts := labels 10 0x44010380203001028000240201c0101400010020080100000

private theorem independent : Independent 2 2 1 0 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 10 100 0x3cf0b80050abb00000000000023671c00d8c9a00000de06a58f7b1cbd46c2a7dd4c56382b362316f5c2f63ac374a3ebe08d9223bc510acf8a53ff61ffa17af44fc8800227ce66ea9bb4b0a1e2b723543262b373a093f656a7be1529f0eec141b7f8b9ac338b6f3d545f4c31aeb73038f75e839492ec786cd2b7)
      (by decide +kernel) (by decide +kernel))

theorem m36 : Minor 2 19 2 1 0 0 10 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K0

namespace K1
private def fmt : Layout := ⟨25,10,32767⟩
private def rs := cells 10 12 0x9008007006005004003002001000
private def ts := labels 10 0x440203c0103002028010200001c020140100c000080200001

private theorem independent : Independent 2 2 1 0 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 10 100 0xf28330027661c00000000000066e62002dd48000bf4b530045eb0c23e919cc3e91cfd265c6bf40bb8db2e270a8151cd9f28280839023525a3b691a05d7fd5b7e5e2cdbe67f50c6169787c8e049a63f7327850fe77448df43c2eea6b6e58b01da32f1ac0630dc65425eceecfd87236ecb4178e77651e097ea)
      (by decide +kernel) (by decide +kernel))

theorem m36 : Minor 2 19 2 1 0 1 10 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K1

namespace K2
private def fmt : Layout := ⟨25,10,32767⟩
private def rs := cells 10 12 0x9008007006005004003002001000
private def ts := labels 10 0x480103c02034010280202001018000140200c010040000002

private theorem independent : Independent 2 2 1 0 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 10 100 0x50eb400ae9430000000000003c00f40087dde14c313061415fb8a29b6a18cedce8c786ecb406387003da522d51be2cc5e3e513f3780d753bbeb6282219d8ad7f3a9ac4c7486ee623ccd9a3f93a6ef29b1cad87d0b2640e2232f88fba14a57bafdf5043636c66c9ccdc2c30ee4e61154af0307dae6c937)
      (by decide +kernel) (by decide +kernel))

theorem m36 : Minor 2 19 2 1 0 2 10 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K2

namespace K3
private def fmt : Layout := ⟨25,10,32767⟩
private def rs := cells 10 12 0x9008007006005004003002001000
private def ts := labels 10 0x4802040010340202c010240002002018010100000c0200401

private theorem independent : Independent 2 2 1 0 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 10 100 0x432f100146adc000000000000ecc4a003ca0cc005616bbec03d03035ba62ece99e895d90ba7b994268a8accc162d894595723eb31ae83cd72b99e2cfe720f5efa93fd6cd51e55f4c19bb26386887887b72d1e5c796a42417575d20c6933a51302c03bd7854b569f307dc32e20a1be6b2ff872ab5e35c9449)
      (by decide +kernel) (by decide +kernel))

theorem m36 : Minor 2 19 2 1 0 3 10 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K3

namespace K4
private def fmt : Layout := ⟨25,10,32767⟩
private def rs := cells 10 12 0x9008007006005004003002001000
private def ts := labels 10 0x4c0104002038010300002c020240101802010010080000402

private theorem independent : Independent 2 2 1 0 ts :=
  check fmt rs (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (covered_of_batch (cells 10 100 0x6fe3800000005d68800000003692500000000696580c29cf67cab93a8540f172f35663a1c7a26cb9d5c6e3f07ea0ce6728b8108401da5a44d9692828d6eb4e02ee90cfcb32e270763c8c6382767d1a0137ff0e0dc2a3cbc5b68b523ac009421b260d979d6c44907fda4b68338661547617425c1c7c0edad329)
      (by decide +kernel) (by decide +kernel))

theorem m36 : Minor 2 19 2 1 0 4 10 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K4

theorem pass36 : CheckedAt 36 :=
  pass 36 114 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m36 K1.m36 K2.m36 K3.m36 K4.m36

theorem verified : Checked [36] :=
  (Checked.cons pass36 Checked.nil)

end
end EPI.Roster.Five.G36
