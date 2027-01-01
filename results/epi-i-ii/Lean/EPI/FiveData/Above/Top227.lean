import EPI.UpperInputs
import EPI.WideCheck

namespace EPI.Roster.Upper
open EPI.Sextic EPI.Roster.Five
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Top227

namespace K0
private def ts := labels 16 0x280502800024020200401c0601c010180301405014000100200c040080600801004030000500000
private def segments : List Wide.Segment :=
  [⟨.matching 0,0,6⟩,
  ⟨.matching 1,0,6⟩,
  ⟨.opposite 0 false 0,0,1⟩,
  ⟨.opposite 0 true 0,0,1⟩,
  ⟨.opposite 1 false 0,0,1⟩,
  ⟨.opposite 1 true 0,0,1⟩]
private def proposed : List ℕ := [
  0x90e6d548fc0000000000001c50000000000003f222767c13c7ef6e8f049d9dcf12895d879d5638da5068255ad5af5152d3601713dcaaa068228f2791d758be8d0150115d2760e861534ea0976280d3fccf247d91f0102e80f09d61b4cd6d5d77dd59be8d1ea49a20897938d000db42eb9053f6000eb35102dd7cc94762000e000247003a40000e00227000323c9d7969888678d000dbbc90ffa7f6000ebca7bc19c802ae3514e0d6056d9a1af569ebc9dce7404a506410c2fd67df0dde900443cb1612a0a2f45b0b793e9bd96b979f021a90fb0494e2125ee2fb9d3201a50c4a9eeaa0d9f16d65605a8deb359ce8b4f5664a6e1a97d6db6001f93325b1ada60010d8ab87a86eddc048000910000b003e6000b1001e3000ed1c96e29136289b6001f9cc597e49a60010d74fcfc713ec9fc00000000000003640000000000002b0]

private theorem independent : Independent 6 1 5 4 ts :=
  Wide.check segments 16 proposed (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem m227 : Minor 6 19 1 5 4 0 16 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K0

namespace K1
private def ts := labels 16 0x28060280102403020050200001c020180401406014010100300c0500c0000802004040000600001
private def segments : List Wide.Segment :=
  [⟨.matching 0,0,6⟩,
  ⟨.matching 1,0,6⟩,
  ⟨.opposite 0 false 0,0,1⟩,
  ⟨.opposite 0 true 0,0,1⟩,
  ⟨.opposite 1 false 0,0,1⟩,
  ⟨.opposite 1 true 0,0,1⟩]
private def proposed : List ℕ := [
  0xf34f7861f9000000000000139000000000000057f4e5cfed4593772001e8ab59def5330018f5bf084ef209c8cb001160002d0010500197000df003d4d49399fc996c372001e8540bc101330018fa390e283a5d0cc2c69854fe28d4d0c35532e20ec63ffa16bb97bda2e2e78101d52ad130b2cb57f11f39fab10a41dc3f1ca78ef5d5d4804f46cba7b110bec62829f18a1238d85afa282aae3ca1321d4ec9bbb7eee2019a8f08a85002856ad41a1b67001cfd0a5d0af5c91cc4002f0002f00002f0012c0005f003641a54e1f61df6e8500285949fe5df67001cf2eef344aac9db0556e4ed9f337de7b8ccbad70deeac980e9491dfa6b29af708ca7669dc174378f1f98fec5d34d119aa4cdaf8ecca891d83e34386b1f66a0911f9536f3aa8a4e25b3381ac4728ba284de14874baeff225790000000000002e3000000000000102]

private theorem independent : Independent 6 1 5 4 ts :=
  Wide.check segments 16 proposed (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem m227 : Minor 6 19 1 5 4 1 16 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K1

namespace K2
private def ts := labels 16 0x2c050280202404020060200101c030180501800014020100400c0600c0100803004050040000002
private def segments : List Wide.Segment :=
  [⟨.matching 0,0,6⟩,
  ⟨.matching 1,0,6⟩,
  ⟨.opposite 0 false 0,0,1⟩,
  ⟨.opposite 0 true 0,0,1⟩,
  ⟨.opposite 1 false 0,0,1⟩,
  ⟨.opposite 1 true 0,0,1⟩]
private def proposed : List ℕ := [
  0x33d4f9f66e0000000000003630000000000003f2c42afeea0f719dc05b661031c41ed8796480d20a4fe3d9b3ec639510897c442ab5805f01e0d37618c06d1a04022a4d0f1718ab5d1658c6847a5bb363b0096226a3ae49338ff945096b26da4f4417139e9f7a108510675726a7777f2083b424959c5a7091bcece4f8dae91f85c48a3b69b11cff1a9f7e691402ebc1a9a6fae92cbf53e89133d1d5c46957cc173c2f244cf11042301f2646ac55d2c75d3caf716be322e5cd20324a97f74dc1189f83d080d1dfe646d2196e4a4fc149fb1e310eab56cb8b5c87e8bcc5f069eb0b97f33e1239396346510856ca97a3e9bc6ad75751bf47bcc71c71ac3c28490c6a3d18bf161f0d4a9c5fc404d6a253ef4576a69bca2af3535fbf5cd0c4ad217c54090283d6daaa3feea8c7b0f651485f016bde038beefb7bbdb54dbe10d71846c9]

private theorem independent : Independent 6 1 5 4 ts :=
  Wide.check segments 16 proposed (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem m227 : Minor 6 19 1 5 4 2 16 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K2

namespace K3
private def ts := labels 16 0x38050280302405024000200201c04018060180101403010050100000c0200804004060040100003
private def segments : List Wide.Segment :=
  [⟨.matching 0,0,6⟩,
  ⟨.matching 1,0,6⟩,
  ⟨.opposite 0 false 0,0,1⟩,
  ⟨.opposite 0 true 0,0,1⟩,
  ⟨.opposite 1 false 0,0,1⟩,
  ⟨.opposite 1 true 0,0,1⟩]
private def proposed : List ℕ := [
  0x45ece3c2490000000000000a40000000000003abe43358efec3d68f000ecdf72e44dcc00356f8987b61d370855c216e0031120128baa31000a706da1117447bcce90e37a951b5547c4cbdf18ada89db6b60beb27ed682fb02ccc0843f14600b5e4fc9d692c6755dc7c1dcf8fc849c0f74724314985be7bb828c6b04ceae81d0561cde04542c5eae6e76c2d60e386aba4856e30f000ccecd152f2d50016f7927f2d8b6533a80fd870012673c0ec839a00091a6373e7a311717b81b640020b9e12b0858b001fddfa9026680a7f51d7397fc6ffa16a98245f767c2cb0282068deead77f6650917e793e99b7609bce4aeb022a1b664a11ed9baf65fd4c0eb13e7363a73e219c5b655f2591ba04403180986dccd5c8890e1a2645babb3e5f53eced00021c121c7492380016a13d5468a8f352361292d001e1ed48ab65c500293eb809]

private theorem independent : Independent 6 1 5 4 ts :=
  Wide.check segments 16 proposed (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem m227 : Minor 6 19 1 5 4 3 16 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K3

namespace K4
private def ts := labels 16 0x30050280402406024010200301c0501c000180201404010060100100c0300805008000040200004
private def segments : List Wide.Segment :=
  [⟨.matching 0,0,6⟩,
  ⟨.matching 1,0,6⟩,
  ⟨.opposite 0 false 0,0,1⟩,
  ⟨.opposite 0 true 0,0,1⟩,
  ⟨.opposite 1 false 0,0,1⟩,
  ⟨.opposite 1 true 0,0,1⟩]
private def proposed : List ℕ := [
  0x5064ce58c60000000000001a70000000000000b260dea264db7b762f567cd25eac5c871820e50fd5fdf32537898409b0a1812d22d39b76e75efaea0a094aa657a59bb5f220e688f4b4de5f14b599f1c63398c89f244f3c0fdbae77e5735f3b376a007c9ae1765fe9b814cdbdf366fe23e7be60b3a015897ca668c35489f99a6b02a7b28d7c7be4f7e7cc7ff162f5840b2f8af021967bac71c3f3a2161d683b5680583e482508af6812c08b36d7a0964350b612becd429448a871c5cb441814c797e3dbada9d526cdb83afdaf810e64fb6979cf71db17a348b60d32a8df9af59b254c05e8944deaca2575a34f31f550306ef130a269a5150bee374487af62b467d7bd6bf8dc5d596c86ef0994878bc5889e02f4eb123e32d0ad0e68149849d16ef3ba41cfbf02c927315cedfa6221b9065ac5e4ec74b5f77382ea3decbc24cfa2]

private theorem independent : Independent 6 1 5 4 ts :=
  Wide.check segments 16 proposed (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem m227 : Minor 6 19 1 5 4 4 16 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K4

theorem m227 : At 227 := by
  have f : First 718 227 := by unfold First;decide +kernel
  have a : Parameters 718 227 6 19 11 4 1 := by
    constructor <;> decide +kernel
  exact Upper.pass f a (by decide +kernel) K0.m227 K1.m227 K2.m227 K3.m227 K4.m227

theorem verified : Upper.Checked [227] :=
  (Upper.Checked.cons m227 Upper.Checked.nil)

end Top227
end
end EPI.Roster.Upper
