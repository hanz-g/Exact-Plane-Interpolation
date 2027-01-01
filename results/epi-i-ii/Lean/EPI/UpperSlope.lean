import EPI.Uniform2500

/-! An unbounded interpolation cone. The constant 38 pays for the
last partially occupied row of the limiting rectangle. -/
namespace EPI.Roster.Upper
open EPI.Sextic.Sample EPI.Roster.Rect EPI.Roster.Transform Polynomial
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
open Matrix Module LinearMap

open EPIShared.ActualAtSitesMatrix BiranII EPI.Sextic EPI.Roster.Direct EPI.TenSmall
variable {d m : ℕ}

theorem cone_positive (h : 721*m + 38 ≤ 228*d) : 0 ≤ χ d m := by
  apply above_positive
  have h₂ := Nat.pow_le_pow_left (show 721*(m+1) ≤ 228*(d+3) by omega) 2
  nlinarith [Nat.zero_le (m^2)]

theorem cone_direct (h : 721*m + 38 ≤ 228*d) (g : 6*d ≤ 19*m) :
    genericDim (orders m) (d+1) = (χ d m).toNat := by
  refine le_antisymm (criterion (H:=6*d+2*(d/6)-20*m) (P:=d/6+120*d-380*m)
    (T:=2*(d/6)-m) (w:=d%6) (U:=12*d+2*(d/6)-39*m) ?_ ?_ ?_ ?_) (ten_lower d m)
  · constructor <;> omega
  all_goals omega

theorem cone (h : 721*m + 38 ≤ 228*d) :
    genericDim (orders m) (d+1) = (χ d m).toNat := by
  by_cases small : m ≤ 265
  · rw [χ_pospart,← length_eq,genericDim_eq_iff]
    exact Uniform.certified2500 m (by omega) _
  let e := (721*m+265)/228
  have lo : 721*m+38 ≤ 228*e := by unfold e;omega
  have hi : 6*e ≤ 19*m := by unfold e;omega
  have le : e ≤ d := by unfold e;omega
  obtain ⟨p,inj,mn⟩ := minimum_exists ℚ (orders m) (e+1)
  have a := on_ten ℚ inj (mn.trans (cone_direct lo hi))
  have b := Five.propagate inj a (D:=d) (.inr ⟨le,cone_positive lo⟩)
  exact le_antisymm ((genericDim_le _ p _).trans_eq b.1) (ten_lower d m)

end
end EPI.Roster.Upper
