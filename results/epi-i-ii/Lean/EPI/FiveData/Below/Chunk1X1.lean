import EPI.LowerWindow
import EPI.WideCheck

namespace EPI.Roster.Five.Below
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Chunk1X1

namespace R1X1

namespace K0
private def ts := labels 6 0x19000140000f0000a0000500000
private def segments : List Wide.Segment :=
  [⟨.matching 0,1,2⟩,
  ⟨.opposite 0 false 0,0,1⟩,
  ⟨.opposite 0 true 0,0,1⟩,
  ⟨.opposite 1 false 0,0,1⟩,
  ⟨.opposite 1 true 0,0,1⟩]
private def proposed : List ℕ := [
  0x12ddd491c84a04c1f1a53eea50c3c5026e49d540d9a84492a975a3c11a7fec54480b2032b4ee190a133bc1fd33]

private theorem independent : Independent 26 1 25 1 ts :=
  Wide.check segments 6 proposed (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem m949 : Minor 26 0 1 25 1 0 6 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K0

namespace K1
private def ts := labels 6 0x1a00015000100000b0000600001
private def segments : List Wide.Segment :=
  [⟨.matching 0,1,2⟩,
  ⟨.opposite 0 false 0,0,1⟩,
  ⟨.opposite 0 true 0,0,1⟩,
  ⟨.opposite 1 false 0,0,1⟩,
  ⟨.opposite 1 true 0,0,1⟩]
private def proposed : List ℕ := [
  0x28cffc6981ed00185e7e461aa729bc044ee97825f460d8efbf397754a74824c95f5157648a14ab389791fb63b7]

private theorem independent : Independent 26 1 25 1 ts :=
  Wide.check segments 6 proposed (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem m949 : Minor 26 0 1 25 1 1 6 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K1

namespace K2
private def ts := labels 5 0x16000110000c0000700002
private def segments : List Wide.Segment :=
  [⟨.matching 0,1,1⟩,
  ⟨.opposite 0 false 0,0,1⟩,
  ⟨.opposite 0 true 0,0,1⟩,
  ⟨.opposite 1 false 0,0,1⟩,
  ⟨.opposite 1 true 0,0,1⟩]
private def proposed : List ℕ := [
  0x15a4d5ff424ff94671fb18c2e6057fe34bfa57479154b8a62a67d0a564150eb]

private theorem independent : Independent 26 1 25 1 ts :=
  Wide.check segments 5 proposed (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem m949 : Minor 26 0 1 25 1 2 5 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K2

namespace K3
private def ts := labels 5 0x17000120000d0000800003
private def segments : List Wide.Segment :=
  [⟨.matching 0,1,1⟩,
  ⟨.opposite 0 false 0,0,1⟩,
  ⟨.opposite 0 true 0,0,1⟩,
  ⟨.opposite 1 false 0,0,1⟩,
  ⟨.opposite 1 true 0,0,1⟩]
private def proposed : List ℕ := [
  0x7c177509fdf05e1066f08bdc6a4cf6a24d9a99cca94e7fdc7b45f927a3a79]

private theorem independent : Independent 26 1 25 1 ts :=
  Wide.check segments 5 proposed (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem m949 : Minor 26 0 1 25 1 3 5 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K3

namespace K4
private def ts := labels 5 0x18000130000e0000900004
private def segments : List Wide.Segment :=
  [⟨.matching 0,1,1⟩,
  ⟨.opposite 0 false 0,0,1⟩,
  ⟨.opposite 0 true 0,0,1⟩,
  ⟨.opposite 1 false 0,0,1⟩,
  ⟨.opposite 1 true 0,0,1⟩]
private def proposed : List ℕ := [
  0x36c7ed5894915cd7bc6fa803c76e426fc3e3d31b40c7ab1a990ccdc0eece3e4]

private theorem independent : Independent 26 1 25 1 ts :=
  Wide.check segments 5 proposed (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem m949 : Minor 26 0 1 25 1 4 5 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K4

theorem done : vanish 1 1 := by
  have e : Parameters 3001 949 26 0 51 1 1 := by
    constructor <;> decide +kernel
  exact Nat.eq_zero_of_le_zero (free_pass (N:=0) e (by decide +kernel) K0.m949 K1.m949 K2.m949 K3.m949 K4.m949)

end R1X1

namespace R2X1

namespace K0
private def ts := labels 7 0x1e00019000140000f0000a0000500000
private def segments : List Wide.Segment :=
  [⟨.matching 0,1,3⟩,
  ⟨.opposite 0 false 0,0,1⟩,
  ⟨.opposite 0 true 0,0,1⟩,
  ⟨.opposite 1 false 0,0,1⟩,
  ⟨.opposite 1 true 0,0,1⟩]
private def proposed : List ℕ := [
  0x388f9301bece1d6678461b584d89e716f2b8654785aa996e1bf31c54b0bd510bb810929a0df5e1625e22b796731da991f12944cef48ae271caeb5fcefbd]

private theorem independent : Independent 32 1 31 2 ts :=
  Wide.check segments 7 proposed (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem m1177 : Minor 32 0 1 31 2 0 7 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K0

namespace K1
private def ts := labels 7 0x1f0001a00015000100000b0000600001
private def segments : List Wide.Segment :=
  [⟨.matching 0,1,3⟩,
  ⟨.opposite 0 false 0,0,1⟩,
  ⟨.opposite 0 true 0,0,1⟩,
  ⟨.opposite 1 false 0,0,1⟩,
  ⟨.opposite 1 true 0,0,1⟩]
private def proposed : List ℕ := [
  0x1808b3014ace423b6d1d084d711dc83778738ecf0c4e504f5adee554be2e53c208108c433bec23d0d72560ff760f0e0308f6a4cf836777c4899a0e4e823]

private theorem independent : Independent 32 1 31 2 ts :=
  Wide.check segments 7 proposed (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem m1177 : Minor 32 0 1 31 2 1 7 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K1

namespace K2
private def ts := labels 7 0x200001b00016000110000c0000700002
private def segments : List Wide.Segment :=
  [⟨.matching 0,1,3⟩,
  ⟨.opposite 0 false 0,0,1⟩,
  ⟨.opposite 0 true 0,0,1⟩,
  ⟨.opposite 1 false 0,0,1⟩,
  ⟨.opposite 1 true 0,0,1⟩]
private def proposed : List ℕ := [
  0x746e13d78b21389eab5f70e4948729d967da2c7620f6232342c246ffaeb4fe391c4c307173ae5ccf6ff1091541378d87c8d1e13dfc819cdce03b9c2525]

private theorem independent : Independent 32 1 31 2 ts :=
  Wide.check segments 7 proposed (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem m1177 : Minor 32 0 1 31 2 2 7 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K2

namespace K3
private def ts := labels 6 0x1c00017000120000d0000800003
private def segments : List Wide.Segment :=
  [⟨.matching 0,1,2⟩,
  ⟨.opposite 0 false 0,0,1⟩,
  ⟨.opposite 0 true 0,0,1⟩,
  ⟨.opposite 1 false 0,0,1⟩,
  ⟨.opposite 1 true 0,0,1⟩]
private def proposed : List ℕ := [
  0x88794e57f0555ba82c03f6afb7f5b5731844c79ef64679eb672e8a6b2013e2a275de65be57f42c25c1b88848ea]

private theorem independent : Independent 32 1 31 2 ts :=
  Wide.check segments 6 proposed (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem m1177 : Minor 32 0 1 31 2 3 6 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K3

namespace K4
private def ts := labels 6 0x1d00018000130000e0000900004
private def segments : List Wide.Segment :=
  [⟨.matching 0,1,2⟩,
  ⟨.opposite 0 false 0,0,1⟩,
  ⟨.opposite 0 true 0,0,1⟩,
  ⟨.opposite 1 false 0,0,1⟩,
  ⟨.opposite 1 true 0,0,1⟩]
private def proposed : List ℕ := [
  0xba70e568c88a0689fa2641facb771dfc0a59a07f5d501fbd2fd65d7a394745f7f8096981e9b2510e7aebd7f715]

private theorem independent : Independent 32 1 31 2 ts :=
  Wide.check segments 6 proposed (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem m1177 : Minor 32 0 1 31 2 4 6 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K4

theorem done : vanish 2 1 := by
  have e : Parameters 3722 1177 32 0 63 2 1 := by
    constructor <;> decide +kernel
  exact Nat.eq_zero_of_le_zero (free_pass (N:=0) e (by decide +kernel) K0.m1177 K1.m1177 K2.m1177 K3.m1177 K4.m1177)

end R2X1

namespace R3X1

namespace K0
private def ts := labels 8 0x230001e00019000140000f0000a0000500000
private def segments : List Wide.Segment :=
  [⟨.matching 0,1,4⟩,
  ⟨.opposite 0 false 0,0,1⟩,
  ⟨.opposite 0 true 0,0,1⟩,
  ⟨.opposite 1 false 0,0,1⟩,
  ⟨.opposite 1 true 0,0,1⟩]
private def proposed : List ℕ := [
  0x8c31e08f44bd6f3f74ccac02f1fe2adde428929a966b85924dc3254c9a2efb3a017349998cfbaec3c30eddb28a5fbd00ef38e16db6d379b457bda85b112ccb4d1d6f961dbf038940da83347201b25800]

private theorem independent : Independent 38 1 37 3 ts :=
  Wide.check segments 8 proposed (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem m1405 : Minor 38 0 1 37 3 0 8 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K0

namespace K1
private def ts := labels 8 0x240001f0001a00015000100000b0000600001
private def segments : List Wide.Segment :=
  [⟨.matching 0,1,4⟩,
  ⟨.opposite 0 false 0,0,1⟩,
  ⟨.opposite 0 true 0,0,1⟩,
  ⟨.opposite 1 false 0,0,1⟩,
  ⟨.opposite 1 true 0,0,1⟩]
private def proposed : List ℕ := [
  0x28303c6e6ee873a3a20710dd066cf0f13219346b1d5fca043aab0bb9ab4f3171c0d99479c1ef8dcb5ce6d187725847e521f08b12748addd3f94ad46371eb0550770f14e3014d4edce0653d36a3fd4ac6]

private theorem independent : Independent 38 1 37 3 ts :=
  Wide.check segments 8 proposed (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem m1405 : Minor 38 0 1 37 3 1 8 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K1

namespace K2
private def ts := labels 8 0x25000200001b00016000110000c0000700002
private def segments : List Wide.Segment :=
  [⟨.matching 0,1,4⟩,
  ⟨.opposite 0 false 0,0,1⟩,
  ⟨.opposite 0 true 0,0,1⟩,
  ⟨.opposite 1 false 0,0,1⟩,
  ⟨.opposite 1 true 0,0,1⟩]
private def proposed : List ℕ := [
  0xc6c4af3232f65575bf703f5a1d705f3ca9f5a0436727015603dcfd090b0864da29d06b2f24d797c54acbea0ab38998db6dbc76197ee1c19457c8d0b9a2b4d67cf3f413b3df54c64b852d0e41afe9fabf]

private theorem independent : Independent 38 1 37 3 ts :=
  Wide.check segments 8 proposed (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem m1405 : Minor 38 0 1 37 3 2 8 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K2

namespace K3
private def ts := labels 8 0x26000210001c00017000120000d0000800003
private def segments : List Wide.Segment :=
  [⟨.matching 0,1,4⟩,
  ⟨.opposite 0 false 0,0,1⟩,
  ⟨.opposite 0 true 0,0,1⟩,
  ⟨.opposite 1 false 0,0,1⟩,
  ⟨.opposite 1 true 0,0,1⟩]
private def proposed : List ℕ := [
  0xa697ab76bf7230cecbc48e5241a5293c36d3782107c3278c4a60323b99bb0f9d95c895a9bd0741753ebd29cf966c0d44ed3644e140ae6eec3f0f2cd1dbe39a84f70615f811d8e6f9b90304cf1716fb38]

private theorem independent : Independent 38 1 37 3 ts :=
  Wide.check segments 8 proposed (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem m1405 : Minor 38 0 1 37 3 3 8 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K3

namespace K4
private def ts := labels 7 0x220001d00018000130000e0000900004
private def segments : List Wide.Segment :=
  [⟨.matching 0,1,3⟩,
  ⟨.opposite 0 false 0,0,1⟩,
  ⟨.opposite 0 true 0,0,1⟩,
  ⟨.opposite 1 false 0,0,1⟩,
  ⟨.opposite 1 true 0,0,1⟩]
private def proposed : List ℕ := [
  0x318449351f5cb8088f581474de26cb04f6765a32a8bf8dc87f0a894afe10ace96f624394beec80468dd49c167e1ef7117436f0e6e5e6af5b27123ffa018]

private theorem independent : Independent 38 1 37 3 ts :=
  Wide.check segments 7 proposed (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem m1405 : Minor 38 0 1 37 3 4 7 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K4

theorem done : vanish 3 1 := by
  have e : Parameters 4443 1405 38 0 75 3 1 := by
    constructor <;> decide +kernel
  exact Nat.eq_zero_of_le_zero (free_pass (N:=0) e (by decide +kernel) K0.m1405 K1.m1405 K2.m1405 K3.m1405 K4.m1405)

end R3X1

namespace R1X2

namespace K0
private def ts := labels 10 0x2d00028000230001e00019000140000f0000a0000500000
private def segments : List Wide.Segment :=
  [⟨.matching 0,1,2⟩,
  ⟨.opposite 0 false 0,0,2⟩,
  ⟨.opposite 0 true 0,0,2⟩,
  ⟨.opposite 1 false 0,0,2⟩,
  ⟨.opposite 1 true 0,0,2⟩]
private def proposed : List ℕ := [
  0xcccf655609575c854c0e940144d62253364bd36b6eacb201e934ec58840df86328a0a08fc53896de99564324e36aaad0dd136fe4767b94d2d17558f47a1eb8f06667e16b55d9fcf33c8a76fbc139e45b5e887f8f0b318048b6e1a173dc0121adee49eb668262b050c0afa0bbf54c253bd1247bd019fbdf314d47f08e04]

private theorem independent : Independent 46 2 45 1 ts :=
  Wide.check segments 10 proposed (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem m1670 : Minor 46 0 2 45 1 0 10 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K0

namespace K1
private def ts := labels 10 0x2e00029000240001f0001a00015000100000b0000600001
private def segments : List Wide.Segment :=
  [⟨.matching 0,1,2⟩,
  ⟨.opposite 0 false 0,0,2⟩,
  ⟨.opposite 0 true 0,0,2⟩,
  ⟨.opposite 1 false 0,0,2⟩,
  ⟨.opposite 1 true 0,0,2⟩]
private def proposed : List ℕ := [
  0x8a4576ad6a9f7bcbc8a4b45c3e7d90f5938b6f69091d77b31a93c17ea18790537b1673149cc590204ea0b89fa7d81b1878d28a532f16c2e42f02c6e33d4850454997866363690bb113611689994ae6619d298a2720b4c0e22f9a529a796f15da2e2f19f66ae6d5ab7ed5255ddc62723f6a809fb2769251a2facd622846]

private theorem independent : Independent 46 2 45 1 ts :=
  Wide.check segments 10 proposed (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem m1670 : Minor 46 0 2 45 1 1 10 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K1

namespace K2
private def ts := labels 9 0x2a00025000200001b00016000110000c0000700002
private def segments : List Wide.Segment :=
  [⟨.matching 0,1,1⟩,
  ⟨.opposite 0 false 0,0,2⟩,
  ⟨.opposite 0 true 0,0,2⟩,
  ⟨.opposite 1 false 0,0,2⟩,
  ⟨.opposite 1 true 0,0,2⟩]
private def proposed : List ℕ := [
  0x363be528f1bdc357e1c3e6cd9adcb6637924a9c35a56f2d6e6aaeb850af2efcb0cc74d98209b3f112d086dc252b5be74cad366c9237c8277f6d17f03663348cc75d0f4a7d3d34b48be1b2d1c8726b69bdfb40c23c5b901567f7b5bf68e895e23cc266724cd]

private theorem independent : Independent 46 2 45 1 ts :=
  Wide.check segments 9 proposed (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem m1670 : Minor 46 0 2 45 1 2 9 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K2

namespace K3
private def ts := labels 9 0x2b00026000210001c00017000120000d0000800003
private def segments : List Wide.Segment :=
  [⟨.matching 0,1,1⟩,
  ⟨.opposite 0 false 0,0,2⟩,
  ⟨.opposite 0 true 0,0,2⟩,
  ⟨.opposite 1 false 0,0,2⟩,
  ⟨.opposite 1 true 0,0,2⟩]
private def proposed : List ℕ := [
  0x2909acc41c485211bb9b7ee6ce8710b449481408bcbbddeda89126af15d6702221638640d07228a3b6865ff2b3927a1009d34570fdae1c80cf15ea93b315bdd310f9ac0d22392ee66b290a63657b7c42b1a07b700cc2da38a5e4091bf0c19e3c5d1626a626e]

private theorem independent : Independent 46 2 45 1 ts :=
  Wide.check segments 9 proposed (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem m1670 : Minor 46 0 2 45 1 3 9 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K3

namespace K4
private def ts := labels 9 0x2c00027000220001d00018000130000e0000900004
private def segments : List Wide.Segment :=
  [⟨.matching 0,1,1⟩,
  ⟨.opposite 0 false 0,0,2⟩,
  ⟨.opposite 0 true 0,0,2⟩,
  ⟨.opposite 1 false 0,0,2⟩,
  ⟨.opposite 1 true 0,0,2⟩]
private def proposed : List ℕ := [
  0x34490f68e2aec084309c5c43706bca4d73101b919b2cc26e7ceed3551ae4c6682f6a4ddbe65e94f8f65d334d8ab45151cb7dca0deff005cfb3afa2ed5b97fd7b0aa3f0bb134172ad7c82b4e62bfa6c409223d818295bc1dc0eae9bb5f40ecb39d2aea7c064c]

private theorem independent : Independent 46 2 45 1 ts :=
  Wide.check segments 9 proposed (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem m1670 : Minor 46 0 2 45 1 4 9 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K4

theorem done : vanish 1 2 := by
  have e : Parameters 5281 1670 46 0 90 1 2 := by
    constructor <;> decide +kernel
  exact Nat.eq_zero_of_le_zero (free_pass (N:=0) e (by decide +kernel) K0.m1670 K1.m1670 K2.m1670 K3.m1670 K4.m1670)

end R1X2

namespace R2X2

namespace K0
private def ts := labels 11 0x320002d00028000230001e00019000140000f0000a0000500000
private def segments : List Wide.Segment :=
  [⟨.matching 0,1,3⟩,
  ⟨.opposite 0 false 0,0,2⟩,
  ⟨.opposite 0 true 0,0,2⟩,
  ⟨.opposite 1 false 0,0,2⟩,
  ⟨.opposite 1 true 0,0,2⟩]
private def proposed : List ℕ := [
  0x1cdb737bd1889f89bd22ea6e3b54ebb527e6f4daa1b948be3cf09ab47f2242e232e99c387abc52ea6ee06e047ddebf55782f1cd275d762064693dd7b8737ca473f0ed06310aac1e285a03d242727a8c3511e6d6d9645cf155b1cca59b118d0ec779fa7122812f6b97918256c245bc9c37d575d71b4bffb948b6eb1f12111fc9e225f2190f068b2f09b450c1b96dac28d3bb4b9a2d723360]

private theorem independent : Independent 52 2 51 2 ts :=
  Wide.check segments 11 proposed (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem m1898 : Minor 52 0 2 51 2 0 11 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K0

namespace K1
private def ts := labels 11 0x330002e00029000240001f0001a00015000100000b0000600001
private def segments : List Wide.Segment :=
  [⟨.matching 0,1,3⟩,
  ⟨.opposite 0 false 0,0,2⟩,
  ⟨.opposite 0 true 0,0,2⟩,
  ⟨.opposite 1 false 0,0,2⟩,
  ⟨.opposite 1 true 0,0,2⟩]
private def proposed : List ℕ := [
  0x3e661a0ac23b0d2c1b9b0e48a6f62a3822414dfd13fed959b75bca9cc4747261e6ae8547ca6fc1f65b88b03cb8a82c949bad8fcb9d10f118d760964a27a4ffe17ef7d1c7d3362670205ac1d75a9528eb526785121375c334635f48b2fbadf1504fcf78a74bdcc4ab7dae6a1baf338be3057ae368454fb199d74e31b0baacdfdc75c7e48dd59b0e9a6d6e8e1a028f0b08d3b709e96b25cd6]

private theorem independent : Independent 52 2 51 2 ts :=
  Wide.check segments 11 proposed (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem m1898 : Minor 52 0 2 51 2 1 11 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K1

namespace K2
private def ts := labels 11 0x340002f0002a00025000200001b00016000110000c0000700002
private def segments : List Wide.Segment :=
  [⟨.matching 0,1,3⟩,
  ⟨.opposite 0 false 0,0,2⟩,
  ⟨.opposite 0 true 0,0,2⟩,
  ⟨.opposite 1 false 0,0,2⟩,
  ⟨.opposite 1 true 0,0,2⟩]
private def proposed : List ℕ := [
  0x3c40a3d61c426133cf4e71594243f6ea8950ce1b3d6bb49329675d8610026e76b58233949b12ef9bf53abb592a35bee60e6a74f74aa7a8457ddf3c793e2724f1b5e78a6cbc3e843274fb9f62071a8935d7c3d996a38bd4ae9ab131c59b40bff4a497f5489b1131431652fb4b5e4985fcab56b1d09ecb0b62e8e4935ab8df8d2869fab6ec327bcd92cfa786e15f72f53c47b935d83425ae3]

private theorem independent : Independent 52 2 51 2 ts :=
  Wide.check segments 11 proposed (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem m1898 : Minor 52 0 2 51 2 2 11 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K2

namespace K3
private def ts := labels 10 0x300002b00026000210001c00017000120000d0000800003
private def segments : List Wide.Segment :=
  [⟨.matching 0,1,2⟩,
  ⟨.opposite 0 false 0,0,2⟩,
  ⟨.opposite 0 true 0,0,2⟩,
  ⟨.opposite 1 false 0,0,2⟩,
  ⟨.opposite 1 true 0,0,2⟩]
private def proposed : List ℕ := [
  0x2fdfc4f431a508ebc1fa6c895b5c1e92602e1622ab01b2689d00ebbf2c288a39b1f6a023df6970c8b6125e93535b05d4f782123d361cd63de975cab21a6af531aa2327d4a3aaeae158af25dfd1d3c4a99b0acf0c9be98a0c0a931f538dade36453c963a6c3dade5487fe8b34fe0f2078805da0e53479d5eb0a840e6c4b]

private theorem independent : Independent 52 2 51 2 ts :=
  Wide.check segments 10 proposed (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem m1898 : Minor 52 0 2 51 2 3 10 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K3

namespace K4
private def ts := labels 10 0x310002c00027000220001d00018000130000e0000900004
private def segments : List Wide.Segment :=
  [⟨.matching 0,1,2⟩,
  ⟨.opposite 0 false 0,0,2⟩,
  ⟨.opposite 0 true 0,0,2⟩,
  ⟨.opposite 1 false 0,0,2⟩,
  ⟨.opposite 1 true 0,0,2⟩]
private def proposed : List ℕ := [
  0x13dbe019a48d3885cf3d7ad9e75bb57cca88cd2048afa167651f2c0408dd2f71e8342d38b26547cfcac06def97ae846c13309b64d19d819c1fe02edd64e90512247b1e5775c3e38226c8bb708a8e97570586ef49d58c3959ce2ab08e7202b31b41ad15e761f70cee44587eff34e9b02c299c0471f5ef39f7e37b908576]

private theorem independent : Independent 52 2 51 2 ts :=
  Wide.check segments 10 proposed (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem m1898 : Minor 52 0 2 51 2 4 10 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K4

theorem done : vanish 2 2 := by
  have e : Parameters 6002 1898 52 0 102 2 2 := by
    constructor <;> decide +kernel
  exact Nat.eq_zero_of_le_zero (free_pass (N:=0) e (by decide +kernel) K0.m1898 K1.m1898 K2.m1898 K3.m1898 K4.m1898)

end R2X2

namespace R3X2

namespace K0
private def ts := labels 12 0x37000320002d00028000230001e00019000140000f0000a0000500000
private def segments : List Wide.Segment :=
  [⟨.matching 0,1,4⟩,
  ⟨.opposite 0 false 0,0,2⟩,
  ⟨.opposite 0 true 0,0,2⟩,
  ⟨.opposite 1 false 0,0,2⟩,
  ⟨.opposite 1 true 0,0,2⟩]
private def proposed : List ℕ := [
  0x8640a4e17d38226f2f1483b43694f1d17a8653c886f25344ecbc6f9bc03bc96f69a9e9933848aadf96a461698c6c3c0e7b0bc34f5db4ad3d0448ec9a7c0e80c36772689f7351592cf7c143c960408c978c11a196235ab049a080d4b6f977839abca74caa86e8a396699ccef9557eede067ce6d30d3615c6c1d644900f3677b9ce5a21bc4946b59ae3aafc1b63e8794741b2b357458160086b52e0ae7a1fe932edabe0e1f503f8c2cf28b52141b6deca912417bb7]

private theorem independent : Independent 58 2 57 3 ts :=
  Wide.check segments 12 proposed (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem m2126 : Minor 58 0 2 57 3 0 12 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K0

namespace K1
private def ts := labels 12 0x38000330002e00029000240001f0001a00015000100000b0000600001
private def segments : List Wide.Segment :=
  [⟨.matching 0,1,4⟩,
  ⟨.opposite 0 false 0,0,2⟩,
  ⟨.opposite 0 true 0,0,2⟩,
  ⟨.opposite 1 false 0,0,2⟩,
  ⟨.opposite 1 true 0,0,2⟩]
private def proposed : List ℕ := [
  0x95355d7ff9ebfc76575325d688455be182dee9acc391e10a133e7f25e0595dc646c4721d67e716deea8336e1a5204b0bf34910b6596805ce8273d040bf82ccd6c09ade684a2314eecc821567f41a0276f50904d1508278283a9b483df24de1185360d43d591f20cae7163d62775085236af67d38584fe9ce852d6c07bbe997cf691560b83958f7bc937671b9ecc0e43e97147dfe125bd5b37947c949b8920604af5582613ede30fd6773a030bc681c4af9b114ec]

private theorem independent : Independent 58 2 57 3 ts :=
  Wide.check segments 12 proposed (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem m2126 : Minor 58 0 2 57 3 1 12 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K1

namespace K2
private def ts := labels 12 0x39000340002f0002a00025000200001b00016000110000c0000700002
private def segments : List Wide.Segment :=
  [⟨.matching 0,1,4⟩,
  ⟨.opposite 0 false 0,0,2⟩,
  ⟨.opposite 0 true 0,0,2⟩,
  ⟨.opposite 1 false 0,0,2⟩,
  ⟨.opposite 1 true 0,0,2⟩]
private def proposed : List ℕ := [
  0xdd6af9e26d8d54bcf5e605e058d12963f6b6ef00e21b3b8816b9c28b4a9c72c31e95ba65e60a0a40dbec6a7c45344a0f3793eb08070f2a57cf096340b7332b104eb0b9c00cddbd63e41bd9037cf65780d19a694328e089382fbd2e229ad043e38b552de0e247479b84e27c282668bbdf915865b84df551394413c63dd6e400c3fa703f5f367d79dce100371a8ce151cc621a0c64b0b184e63e6ab87362fb7961a737f79a77ac794fdeefacedf21c251f9d0d2f4d]

private theorem independent : Independent 58 2 57 3 ts :=
  Wide.check segments 12 proposed (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem m2126 : Minor 58 0 2 57 3 2 12 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K2

namespace K3
private def ts := labels 12 0x3a00035000300002b00026000210001c00017000120000d0000800003
private def segments : List Wide.Segment :=
  [⟨.matching 0,1,4⟩,
  ⟨.opposite 0 false 0,0,2⟩,
  ⟨.opposite 0 true 0,0,2⟩,
  ⟨.opposite 1 false 0,0,2⟩,
  ⟨.opposite 1 true 0,0,2⟩]
private def proposed : List ℕ := [
  0xa0e9a91cd9018ed02d7286efa5a8fe79d5c92f855f3252a6b30334281f2ac5763f9aec9572101f089f06858535e4faa92037344f27eae25b18d210ed87c1970edfba64706a95c58a429ab0eb0fb4f0496c2b2d846aab163f233811432400b37562a6c1fb5580e96443cf3600a6cf3280f6baf1192789c2d6aa2ffe9a22baae4a87f75a5399520d6d404d6b11d5f37178dde7bad5da9c5eddc1aa33186180d8ab99123a4e181372d8d892d371479abfd315a1d4a9]

private theorem independent : Independent 58 2 57 3 ts :=
  Wide.check segments 12 proposed (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem m2126 : Minor 58 0 2 57 3 3 12 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K3

namespace K4
private def ts := labels 11 0x36000310002c00027000220001d00018000130000e0000900004
private def segments : List Wide.Segment :=
  [⟨.matching 0,1,3⟩,
  ⟨.opposite 0 false 0,0,2⟩,
  ⟨.opposite 0 true 0,0,2⟩,
  ⟨.opposite 1 false 0,0,2⟩,
  ⟨.opposite 1 true 0,0,2⟩]
private def proposed : List ℕ := [
  0x12398acee09388599e8fb8a4c30fe3b9c5fa88cc826c0a291747b1d8ebeb7150bf59139e2e10514ced72d5a31f63aa472a524092d127a8d57ce2ec507f5c2e1715bc2e54e2afe6eaa359ee4fd196f3232251237bf7b15f39da31b0e86a47319e7a112e3bbad128be3d10bf2eb04da30fd11430b34bdf931d8a2525b8eaead297656441a0b1a7daf149d81cfc53bbce6ddaf9b3a4fc66e5f]

private theorem independent : Independent 58 2 57 3 ts :=
  Wide.check segments 11 proposed (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem m2126 : Minor 58 0 2 57 3 4 11 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K4

theorem done : vanish 3 2 := by
  have e : Parameters 6723 2126 58 0 114 3 2 := by
    constructor <;> decide +kernel
  exact Nat.eq_zero_of_le_zero (free_pass (N:=0) e (by decide +kernel) K0.m2126 K1.m2126 K2.m2126 K3.m2126 K4.m2126)

end R3X2

theorem verified : Verified [(3, 2), (2, 2), (1, 2), (3, 1), (2, 1), (1, 1)] :=
  (Verified.cons R3X2.done (Verified.cons R2X2.done (Verified.cons R1X2.done (Verified.cons R3X1.done (Verified.cons R2X1.done (Verified.cons R1X1.done Verified.nil))))))

end Chunk1X1

end
end EPI.Roster.Five.Below
