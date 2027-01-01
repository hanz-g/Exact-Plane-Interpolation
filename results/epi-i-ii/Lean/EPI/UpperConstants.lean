import EPI.UpperInputs
import EPI.WideCheck

/-! Independent constant comparisons on the first six trace spaces. -/
namespace EPI.Roster.Upper.Initial
open EPI.Sextic EPI.Roster.Five
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem count {H w n₀ n₁ n₂ n₃ n₄ : ℕ}
    (g : (H+1) - (n₀+n₁+n₂+n₃+n₄) ≤ (w+1)*(w+2)/2)
    (b₀ : Minor H 0 0 0 w 0 n₀) (b₁ : Minor H 0 0 0 w 1 n₁)
    (b₂ : Minor H 0 0 0 w 2 n₂) (b₃ : Minor H 0 0 0 w 3 n₃)
    (b₄ : Minor H 0 0 0 w 4 n₄) :
    H+1 - (reduced H 0 0 0 w).rank ≤ (w+1)*(w+2)/2 := by
  have b (i : Fin 5) : Minor H 0 0 0 w i.val (![n₀,n₁,n₂,n₃,n₄] i) := by
    fin_cases i
    · exact b₀
    · exact b₁
    · exact b₂
    · exact b₃
    · exact b₄
  have r := rank_lower _ b
  rw [Fin.sum_univ_five] at r
  change n₀+n₁+n₂+n₃+n₄ ≤ _ at r
  exact (Nat.sub_le_sub_left r _).trans g

namespace W1

namespace K0
private def ts := labels 1 0x0
private def segments : List Wide.Segment :=
  [⟨.matching 0,0,1⟩]
private def proposed : List ℕ := [
  0x369]

private theorem independent : Independent 6 0 0 1 ts :=
  Wide.check segments 1 proposed (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem m1 : Minor 6 0 0 0 1 0 1 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K0

namespace K1
private def ts := labels 1 0x1
private def segments : List Wide.Segment :=
  [⟨.matching 0,0,1⟩]
private def proposed : List ℕ := [
  0x3f4]

private theorem independent : Independent 6 0 0 1 ts :=
  Wide.check segments 1 proposed (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem m1 : Minor 6 0 0 0 1 1 1 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K1

namespace K3
private def ts := labels 1 0x3
private def segments : List Wide.Segment :=
  [⟨.matching 0,0,1⟩]
private def proposed : List ℕ := [
  0x35d]

private theorem independent : Independent 6 0 0 1 ts :=
  Wide.check segments 1 proposed (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem m1 : Minor 6 0 0 0 1 3 1 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K3

namespace K4
private def ts := labels 1 0x4
private def segments : List Wide.Segment :=
  [⟨.matching 0,0,1⟩]
private def proposed : List ℕ := [
  0x229]

private theorem independent : Independent 6 0 0 1 ts :=
  Wide.check segments 1 proposed (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem m1 : Minor 6 0 0 0 1 4 1 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K4

theorem upper : 6+1 - (reduced 6 0 0 0 1).rank ≤ (1+1)*(1+2)/2 :=
  count (by decide +kernel) K0.m1 K1.m1 Five.empty K3.m1 K4.m1

end W1

namespace W2

namespace K0
private def ts := labels 2 0x500000
private def segments : List Wide.Segment :=
  [⟨.matching 0,0,1⟩,
  ⟨.matching 1,0,1⟩]
private def proposed : List ℕ := [
  0x69cb29b1ed]

private theorem independent : Independent 12 0 0 2 ts :=
  Wide.check segments 2 proposed (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem m2 : Minor 12 0 0 0 2 0 2 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K0

namespace K1
private def ts := labels 2 0x600001
private def segments : List Wide.Segment :=
  [⟨.matching 0,0,1⟩,
  ⟨.matching 1,0,1⟩]
private def proposed : List ℕ := [
  0x6bf6e467e4]

private theorem independent : Independent 12 0 0 2 ts :=
  Wide.check segments 2 proposed (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem m2 : Minor 12 0 0 0 2 1 2 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K1

namespace K2
private def ts := labels 1 0x2
private def segments : List Wide.Segment :=
  [⟨.matching 0,0,1⟩]
private def proposed : List ℕ := [
  0x369]

private theorem independent : Independent 12 0 0 2 ts :=
  Wide.check segments 1 proposed (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem m2 : Minor 12 0 0 0 2 2 1 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K2

namespace K3
private def ts := labels 1 0x3
private def segments : List Wide.Segment :=
  [⟨.matching 0,0,1⟩]
private def proposed : List ℕ := [
  0x3f4]

private theorem independent : Independent 12 0 0 2 ts :=
  Wide.check segments 1 proposed (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem m2 : Minor 12 0 0 0 2 3 1 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K3

namespace K4
private def ts := labels 1 0x9
private def segments : List Wide.Segment :=
  [⟨.matching 0,0,1⟩]
private def proposed : List ℕ := [
  0x237]

private theorem independent : Independent 12 0 0 2 ts :=
  Wide.check segments 1 proposed (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem m2 : Minor 12 0 0 0 2 4 1 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K4

theorem upper : 12+1 - (reduced 12 0 0 0 2).rank ≤ (2+1)*(2+2)/2 :=
  count (by decide +kernel) K0.m2 K1.m2 K2.m2 K3.m2 K4.m2

end W2

namespace W3

namespace K0
private def ts := labels 2 0x500000
private def segments : List Wide.Segment :=
  [⟨.matching 0,0,1⟩,
  ⟨.matching 1,0,1⟩]
private def proposed : List ℕ := [
  0xd8ff249ba4]

private theorem independent : Independent 18 0 0 3 ts :=
  Wide.check segments 2 proposed (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem m3 : Minor 18 0 0 0 3 0 2 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K0

namespace K1
private def ts := labels 2 0xb00001
private def segments : List Wide.Segment :=
  [⟨.matching 0,0,1⟩,
  ⟨.matching 1,0,1⟩]
private def proposed : List ℕ := [
  0x293ab346ec]

private theorem independent : Independent 18 0 0 3 ts :=
  Wide.check segments 2 proposed (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem m3 : Minor 18 0 0 0 3 1 2 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K1

namespace K2
private def ts := labels 2 0x700002
private def segments : List Wide.Segment :=
  [⟨.matching 0,0,1⟩,
  ⟨.matching 1,0,1⟩]
private def proposed : List ℕ := [
  0x69cb29b1ed]

private theorem independent : Independent 18 0 0 3 ts :=
  Wide.check segments 2 proposed (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem m3 : Minor 18 0 0 0 3 2 2 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K2

namespace K3
private def ts := labels 2 0x800003
private def segments : List Wide.Segment :=
  [⟨.matching 0,0,1⟩,
  ⟨.matching 1,0,1⟩]
private def proposed : List ℕ := [
  0x6bf6e467e4]

private theorem independent : Independent 18 0 0 3 ts :=
  Wide.check segments 2 proposed (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem m3 : Minor 18 0 0 0 3 3 2 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K3

namespace K4
private def ts := labels 1 0x4
private def segments : List Wide.Segment :=
  [⟨.matching 0,0,1⟩]
private def proposed : List ℕ := [
  0x369]

private theorem independent : Independent 18 0 0 3 ts :=
  Wide.check segments 1 proposed (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem m3 : Minor 18 0 0 0 3 4 1 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K4

theorem upper : 18+1 - (reduced 18 0 0 0 3).rank ≤ (3+1)*(3+2)/2 :=
  count (by decide +kernel) K0.m3 K1.m3 K2.m3 K3.m3 K4.m3

end W3

namespace W4

namespace K0
private def ts := labels 2 0x500000
private def segments : List Wide.Segment :=
  [⟨.matching 0,0,1⟩,
  ⟨.matching 1,0,1⟩]
private def proposed : List ℕ := [
  0x717f238716]

private theorem independent : Independent 24 0 0 4 ts :=
  Wide.check segments 2 proposed (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem m4 : Minor 24 0 0 0 4 0 2 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K0

namespace K1
private def ts := labels 2 0x600001
private def segments : List Wide.Segment :=
  [⟨.matching 0,0,1⟩,
  ⟨.matching 1,0,1⟩]
private def proposed : List ℕ := [
  0x4e457b2c29]

private theorem independent : Independent 24 0 0 4 ts :=
  Wide.check segments 2 proposed (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem m4 : Minor 24 0 0 0 4 1 2 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K1

namespace K2
private def ts := labels 2 0x700002
private def segments : List Wide.Segment :=
  [⟨.matching 0,0,1⟩,
  ⟨.matching 1,0,1⟩]
private def proposed : List ℕ := [
  0xd8ff249ba4]

private theorem independent : Independent 24 0 0 4 ts :=
  Wide.check segments 2 proposed (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem m4 : Minor 24 0 0 0 4 2 2 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K2

namespace K3
private def ts := labels 2 0xd00003
private def segments : List Wide.Segment :=
  [⟨.matching 0,0,1⟩,
  ⟨.matching 1,0,1⟩]
private def proposed : List ℕ := [
  0x293ab346ec]

private theorem independent : Independent 24 0 0 4 ts :=
  Wide.check segments 2 proposed (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem m4 : Minor 24 0 0 0 4 3 2 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K3

namespace K4
private def ts := labels 2 0x900004
private def segments : List Wide.Segment :=
  [⟨.matching 0,0,1⟩,
  ⟨.matching 1,0,1⟩]
private def proposed : List ℕ := [
  0x69cb29b1ed]

private theorem independent : Independent 24 0 0 4 ts :=
  Wide.check segments 2 proposed (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem m4 : Minor 24 0 0 0 4 4 2 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K4

theorem upper : 24+1 - (reduced 24 0 0 0 4).rank ≤ (4+1)*(4+2)/2 :=
  count (by decide +kernel) K0.m4 K1.m4 K2.m4 K3.m4 K4.m4

end W4

namespace W5

namespace K0
private def ts := labels 2 0x500000
private def segments : List Wide.Segment :=
  [⟨.matching 0,0,1⟩,
  ⟨.matching 1,0,1⟩]
private def proposed : List ℕ := [
  0xe0594b3297]

private theorem independent : Independent 30 0 0 5 ts :=
  Wide.check segments 2 proposed (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem m5 : Minor 30 0 0 0 5 0 2 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K0

namespace K1
private def ts := labels 2 0x600001
private def segments : List Wide.Segment :=
  [⟨.matching 0,0,1⟩,
  ⟨.matching 1,0,1⟩]
private def proposed : List ℕ := [
  0xbad6b3f629]

private theorem independent : Independent 30 0 0 5 ts :=
  Wide.check segments 2 proposed (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem m5 : Minor 30 0 0 0 5 1 2 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K1

namespace K2
private def ts := labels 2 0x700002
private def segments : List Wide.Segment :=
  [⟨.matching 0,0,1⟩,
  ⟨.matching 1,0,1⟩]
private def proposed : List ℕ := [
  0x717f238716]

private theorem independent : Independent 30 0 0 5 ts :=
  Wide.check segments 2 proposed (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem m5 : Minor 30 0 0 0 5 2 2 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K2

namespace K3
private def ts := labels 2 0x800003
private def segments : List Wide.Segment :=
  [⟨.matching 0,0,1⟩,
  ⟨.matching 1,0,1⟩]
private def proposed : List ℕ := [
  0x4e457b2c29]

private theorem independent : Independent 30 0 0 5 ts :=
  Wide.check segments 2 proposed (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem m5 : Minor 30 0 0 0 5 3 2 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K3

namespace K4
private def ts := labels 2 0x900004
private def segments : List Wide.Segment :=
  [⟨.matching 0,0,1⟩,
  ⟨.matching 1,0,1⟩]
private def proposed : List ℕ := [
  0xd8ff249ba4]

private theorem independent : Independent 30 0 0 5 ts :=
  Wide.check segments 2 proposed (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem m5 : Minor 30 0 0 0 5 4 2 :=
  independent.earlier (by decide) (by decide +kernel) (by decide +kernel)

end K4

theorem upper : 30+1 - (reduced 30 0 0 0 5).rank ≤ (5+1)*(5+2)/2 :=
  count (by decide +kernel) K0.m5 K1.m5 K2.m5 K3.m5 K4.m5

end W5

theorem upper {w : ℕ} (hw : w ≤ 5) :
    6*w+1 - (reduced (6*w) 0 0 0 w).rank ≤ (w+1)*(w+2)/2 := by
  have f : w < 6 := by omega
  change w < 6 at f
  interval_cases w
  · exact Nat.sub_le _ _
  · exact W1.upper
  · exact W2.upper
  · exact W3.upper
  · exact W4.upper
  · exact W5.upper

end
end EPI.Roster.Upper.Initial
