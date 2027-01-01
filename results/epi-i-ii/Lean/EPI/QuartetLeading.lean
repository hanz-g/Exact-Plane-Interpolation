import EPI.LengthArgument

/-! The multiplication image of the actual leading pencil in every degree. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

open EPI.Leading LinearMap

def pencil (a b c d : K × K) (m : ℕ) : Submodule K (R K) :=
  range (binary (top 2 (P a b c d)) (top 2 (Q a b c d)) m)

instance finite_pencil (a b c d : K × K) (m : ℕ) : Module.Finite K (pencil a b c d m) := by
  unfold pencil
  infer_instance

theorem top_binary (a b c d : K × K) (m : ℕ) (s : Fin (m+1) → K) :
    top (2*m) (binary (P a b c d) (Q a b c d) m s) =
      binary (top 2 (P a b c d)) (top 2 (Q a b c d)) m s := by
  have x : (P a b c d).totalDegree ≤ 2 :=
    (totalDegree_mul ..).trans (Nat.add_le_add (degree_le _ _) (degree_le _ _))
  have y := Q_le a b c d
  simp only [binary,LinearMap.coe_mk,AddHom.coe_mk,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hx : ((P a b c d)^i.val).totalDegree ≤ 2*i.val :=
    (totalDegree_pow ..).trans ((Nat.mul_le_mul_left _ x).trans_eq (mul_comm _ _))
  rw [top,homogeneousComponent_C_mul,show 2*m = 2*i.val + 2*(m-i.val) from by omega,
    top_mul hx (Q_power_le ..),top_pow x,top_pow y]

theorem leading (h : General a b c d) (m : ℕ) :
    symbol (orders m) (sites a b c d) (2*m) = pencil a b c d m := by
  rw [symbol,filtered_step,span_eq h]
  ext g
  constructor
  · rintro ⟨_,⟨s,rfl⟩,rfl⟩
    exact ⟨s,(top_binary a b c d m s).symm⟩
  · rintro ⟨s,rfl⟩
    exact ⟨_,⟨s,rfl⟩,top_binary a b c d m s⟩

theorem pencil_rank (h : General a b c d) (m : ℕ) : finrank K (pencil a b c d m) = m+1 := by
  have z := graded (orders m) (sites a b c d) (2*m)
  rw [leading h m,lower h m,upper h m,length_high m,length_low m] at z
  omega

theorem higher (h : General a b c d) {k : ℕ} (hk : 2*m < k) :
    symbol (orders m) (sites a b c d) k = forms K k :=
  full (all_degrees h m k) (all_degrees h m (k+1))
    ((threshold m).2.le.trans (tri_mono hk))

end
end EPI.Quartet
