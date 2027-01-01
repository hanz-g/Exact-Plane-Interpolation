import EPIActualPellRange
import EPI.FreeRectangle

/-! A single arithmetic window for below, inside and above the square strip.
For each (H,U), the six remainders have the same row lengths and the same
matching cutoff. Their columns nest after the exponent shifts. -/
namespace EPI.Roster.Five
open EPI.Sextic EPI.TenSmall EPI.Roster.Direct EPI.Ten
open BiranII EPIShared.ActualAtSitesMatrix
noncomputable section
set_option autoImplicit false

def residual (m d : ℕ) := 2280*m < 721*d ∧ 228*d < 721*m+38

/-- One affine line of bidegrees per shared set of matching equations.
The denominator-cleared formulas also determine the character shift. -/
theorem coordinates {d m : ℕ} (hm : 8189 ≤ m) (a : residual m d) :
    ∃ H U P w : ℕ, 0 < U ∧ U ≤ H ∧ w < 6 ∧ 2 ∣ H ∧
      d+60*U = 117*H+19*w ∧ m+19*U = 37*H+6*w ∧
      H+2*P = 20*U+6*w ∧ Parameters d m H P (2*H-U) w U := by
  let H := 6*d+2*(d/6)-20*m
  let P := (721*d-2280*m)/6
  let U := H+6*d-19*m
  let w := d%6
  unfold residual at a
  refine ⟨H,U,P,w,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals dsimp only [U,P,H,w]
  all_goals first | omega | (constructor <;> omega)

namespace Window
def At (m : ℕ) : Prop :=
  ∀ d, residual m d → PrimeTest (fun _ : Fin 10 => m) (d+1)

def Checked (ms : List ℕ) := ∀ m ∈ ms, At m

theorem at_of_minors (d m H P U L w : ℕ) {n₀ n₁ n₂ n₃ n₄ : ℕ}
    (a : d = 2280*m/721+1 ∧ d = (721*m+37)/228 ∧ d = 6*(d/6)+w ∧
      m+(2*H-U) = 2*(d/6) ∧ 6*d+2*(d/6) = 20*m+H ∧
      d/6+20*H = P+20*(2*H-U) ∧ U ≤ 2*H)
    (b : (H+1)*(P+1) - (n₀+n₁+n₂+n₃+n₄) ≤ (χ d m).toNat)
    (b₀ : Minor H P U L w 0 n₀) (b₁ : Minor H P U L w 1 n₁)
    (b₂ : Minor H P U L w 2 n₂) (b₃ : Minor H P U L w 3 n₃)
    (b₄ : Minor H P U L w 4 n₄) : At m := by
  intro d' hd
  obtain ⟨hlo,hhi,hw,ht,hh,hp,hu⟩ := a
  unfold residual at hd
  have he : d' = d := by omega
  subst d'
  have par : Parameters d m H P (2*H-U) w U := ⟨hw,ht,hh,hp,by omega⟩
  have eq := Nat.le_antisymm (free_pass par b b₀ b₁ b₂ b₃ b₄) (ten_lower d m)
  apply (genericDim_eq_iff _ _).mp
  change genericDim (orders m) (d+1) = tri (d+1) - jetLength (orders m)
  rw [length_eq,← χ_pospart]
  exact eq

def covers (lo hi : ℕ) (ms : List ℕ) : Bool :=
  (List.range (hi-lo)).all fun i =>
    let m := lo+i+1
    decide ((721*m+37)/228 ≤ 2280*m/721) || ms.contains m

/-- The argument checks the floors and all levels and requires no full-rank hypothesis. -/
theorem extend (lo hi : ℕ) {ms : List ℕ} (old : Verified lo)
    (tests : Checked ms) (c : covers lo hi ms = true) : Verified hi := by
  intro m hm D
  by_cases h : m ≤ lo
  · exact old m h D
  cases D with
  | zero =>
    apply (genericDim_eq_iff _ _).mp
    simp [genericDim,tri]
  | succ d =>
    by_cases a : residual m d
    · have e := List.all_eq_true.mp c (m-lo-1) (List.mem_range.mpr (by omega))
      dsimp only at e
      rw [show lo+(m-lo-1)+1 = m by omega] at e
      rw [Bool.or_eq_true,decide_eq_true_eq,List.contains_iff_mem] at e
      have up : d ≤ (721*m+37)/228 := (Nat.le_div_iff_mul_le (by decide)).mpr
        (by unfold residual at a;omega)
      have low : 2280*m/721 < d := (Nat.div_lt_iff_lt_mul (by decide)).mpr
        (by unfold residual at a;omega)
      exact tests m (e.resolve_left (not_le_of_gt (low.trans_le up))) d a
    · exact prime_of_cones (by unfold residual at a;omega)

end Window
end
end EPI.Roster.Five
