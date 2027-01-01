import EPIEllipticMarkedCubicNodeEquation

/-! The remaining three triangular terms are obtained by dividing by 2, 12 and 2 in the coefficient ring. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open WeierstrassCurve PowerSeries
variable {K : Type*} [Field K] [CharZero K]
local notation "P" => PowerSeries K
variable (W W' : WeierstrassCurve (PowerSeries K))

theorem divide_scalars (K : Type*) [Field K] [CharZero K] :
    (2 : PowerSeries K)*C (2:K)⁻¹ = 1 ∧ (12 : PowerSeries K)*C (12:K)⁻¹ = 1 := by
  constructor
  · rw [← map_ofNat (C (R:=K)) 2,← map_mul,mul_inv_cancel₀ (by norm_num),map_one]
  · rw [← map_ofNat (C (R:=K)) 12,← map_mul,mul_inv_cancel₀ (by norm_num),map_one]

def translation (u : (PowerSeries K)ˣ) : VariableChange P :=
  let r := C (12:K)⁻¹ * (u.val^2*W'.b₂-W.b₂)
  let s := C (2:K)⁻¹ * (u.val*W'.a₁-W.a₁)
  let t := C (2:K)⁻¹ * (u.val^3*W'.a₃-(W.a₃+r*W.a₁))
  ⟨u,r,s,t⟩

theorem translation_act (u : Pˣ)
    (a : W.c₄ = u.val^4*W'.c₄) (b : W.c₆ = u.val^6*W'.c₆) :
    translation W W' u • W = W' := by
  let _ : CharZero P := ⟨fun _ _ h => Nat.cast_injective (R:=K) (by
    simpa only [map_natCast] using congrArg constantCoeff h)⟩
  obtain ⟨l,r⟩ := divide_scalars K
  refine recognize_change W W' (translation W W' u) ?_ ?_ ?_ a b
  · simp only [translation,← mul_assoc,l,one_mul]
    abel
  · simp only [translation,← mul_assoc,r,one_mul]
    abel
  · simp only [translation,← mul_assoc,l,one_mul]
    abel

end
end EPI.Elliptic.MarkedCubic
