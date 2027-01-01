import EPIEllipticMarkedCubicChangeUniformizer

/-! Over a closed residue field an arbitrary period of order two becomes exactly T² in a new uniformizer. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open TauCeti WeierstrassCurve PowerSeries Binary
open scoped LaurentSeries PowerSeries.WithPiTopology Valued Classical
attribute [local instance] discreteK discreteK' laurentRank
variable {K : Type*} [Field K]
local notation "PS" => PowerSeries K
local notation "L" => LaurentSeries K
variable (e : PowerSeries K ≃ₐ[K] PowerSeries K)
variable [CharZero K] [IsAlgClosed K] (q : (LaurentSeries K)ˣ)

theorem quadratic_period (h : ‖(q : L)‖ = ‖(parameter K).val‖^2) :
    ∃ f : PS ≃ₐ[K] PS, Units.map (reparam f).toMonoidHom q = parameter K ^ 2 := by
  have t : ‖(↑(q / parameter K ^ 2) : L)‖ = 1 := by
    rw [Units.val_div_eq_div_val,Units.val_pow_eq_pow_val,norm_div,norm_pow,h]
    exact div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr (parameter K).ne_zero))
  obtain ⟨a,ra⟩ := lift_unit _ t
  obtain ⟨b,r⟩ := IsAlgClosed.exists_pow_nat_eq (constantCoeff a.val) (by decide : 0 < 2)
  obtain ⟨v,_,rv⟩ := square_unit a r.symm
  obtain ⟨f,hf⟩ := disc_exists (p:=X*v.val)
    (by rw [map_mul,constantCoeff_X,zero_mul])
    (by rw [coeff_succ_X_mul 0,coeff_zero_eq_constantCoeff_apply]
        exact (v.isUnit.map (constantCoeff (R:=K))).ne_zero)
  have eq : (parameter K * Binary.point v)^2 = q := by
    rw [mul_pow,show Binary.point v ^ 2 = Binary.point a from by
      rw [← rv,Binary.point,Binary.point,map_pow],ra,mul_comm,div_mul_cancel]
  refine ⟨f.symm,?_⟩
  rw [← eq,map_pow]
  have z : Units.map (reparam f.symm).toMonoidHom (parameter K * Binary.point v) = parameter K := by
    apply Units.ext
    change reparam f.symm (includePS K X * includePS K v.val) = includePS K X
    rw [← map_mul,← hf,reparam_apply,AlgEquiv.symm_apply_apply]
  rw [z]

end
end EPI.Elliptic.MarkedCubic
