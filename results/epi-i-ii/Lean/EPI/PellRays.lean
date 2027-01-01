import EPI.GeneralTen
import EPI.Uniform4500

/-! Uniform exactness along entire rays, including every multiple of
each square class of order below 9360. The cutoff 9360 is itself a new
solution of the Pell equation. -/
namespace EPI.Ten
open EPI.Sextic EPI.Roster EPI.Roster.Direct EPI.TenSmall
open EPIShared.ActualAtSitesMatrix BiranII Module EPI.Orders
open EPI.MarkedCenter EPI.ChartExtension
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536

variable {K : Type*} [Field K] {p : Fin 10 → K × K}
variable {d m k : ℕ} {n : Fin 10 → ℕ}

theorem pell_list {D M : ℤ} (a : Orbit D M) :
    (D=3 ∧ M=1) ∨ (D=19 ∧ M=6) ∨ (D=38 ∧ M=12) ∨
    (D=174 ∧ M=55) ∨ (D=778 ∧ M=246) ∨ (D=1499 ∧ M=474) ∨
    (D=6663 ∧ M=2107) ∨ (0 ≤ D ∧ 9360 ≤ M) := by
  induction a with
  | one | six | twelve => omega
  | step a ih =>
    rcases ih with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨hd,hm⟩
    all_goals try decide
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (by unfold nextD nextM;constructor <;> omega)))))))

theorem square_multiple (h : χ d m = 0) (k : ℕ) :
    2 * χ (↑(k*d)) (↑(k*m)) = ((k : ℤ)-1)*(square d m*k-2) := by
  have a := χ_twice d m
  rw [h] at a
  rw [χ_twice,Nat.cast_mul,Nat.cast_mul]
  unfold square
  linear_combination -k * a

namespace VeryGeneral
variable (a : VeryGeneral p)
include a

theorem multiples {N : ℕ} (v : Verified N) (h : 721*m < 228*d)
    (low : 37 / (228*d-721*m) * m ≤ N) (k : ℕ) :
    OnTen K (k*d) (k*m) p (χ (↑(k*d)) (↑(k*m))).toNat := by
  by_cases H : 721*(k*m)+38 ≤ 228*(k*d)
  · exact a.upper H
  apply a.verified v
  refine le_trans (Nat.mul_le_mul_right m ?_) low
  rw [Nat.le_div_iff_mul_le (by omega),Nat.mul_sub]
  rw [show k*(228*d)=228*(k*d) by ring,show k*(721*m)=721*(k*m) by ring]
  omega

theorem cubic_multiple (k : ℕ) :
    OnTen K (k*3) (k*1) p (χ (↑(k*3)) (↑(k*1))).toNat := by
  by_cases z : k=0
  · exact a.verified Uniform.certified4500 (by omega) _
  have eq : ∑ i, orders (k*1) i = 10*k := by simp [orders]
  have g := (a.lower_mixed (n:=orders (k*1)) (d:=k*3) (by omega) (by omega)).1
  have q := (ten_lower (k*3) (k*1)).trans (genericDim_le _ p _)
  apply on_ten K a.inj
  exact le_antisymm (g.trans_le (Nat.zero_le _)) q

theorem pell_all (h : χ d m = 0) (l : m < 9360) (k : ℕ) :
    OnTen K (k*d) (k*m) p (χ (↑(k*d)) (↑(k*m))).toNat := by
  have b := pell_list ((orbit_iff (Int.natCast_nonneg d) (Int.natCast_nonneg m)).mp h)
  by_cases o : m = 1
  · have : d = 3 := by omega
    subst d m
    exact a.cubic_multiple k
  apply a.multiples Uniform.certified4500 (by omega) _ k
  rcases b with ⟨g,t⟩|⟨g,t⟩|⟨g,t⟩|⟨g,t⟩|⟨g,t⟩|⟨g,t⟩|⟨g,t⟩|u
  all_goals first | omega | (norm_cast at g t;subst d m;decide)

end VeryGeneral

end
end EPI.Ten
