import EPIEllipticMarkedCubicNodalParameter

/-! An affine point in the smooth part of the limiting cubic has a unit lift. The quotient y/(x+y) determines its residue, even on the disc around infinity. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open TauCeti WeierstrassCurve
variable {F : Type*} [NormedField F] [CompleteSpace F] [IsUltrametricDist F]
    {q p v : Fˣ} (hq : ‖(q:F)‖ < 1) {x y : F}

include hq in
theorem affine_unit (h : (tateCurveAt q hq).toAffine.Equation x y) (hx : 1 ≤ ‖x‖) :
    ∃ u : Fˣ, ‖(u:F)‖ = 1 ∧ u ≠ 1 ∧
      tateUniformizationX q u = x ∧ tateUniformizationY q u = y := by
  rcases hx.eq_or_lt with h₁|h₁
  · obtain ⟨u,a,b,r,t⟩ := exists_tateUniformizationX_eq_and_tateUniformizationY_eq q hq h h₁.symm
    exact ⟨u,a,fun w => by rw [w] at b; simp at b,r,t⟩
  · obtain ⟨u,a,b,r,t⟩ :=
      exists_tateUniformizationX_eq_and_tateUniformizationY_eq_of_one_lt_norm q hq h h₁
    have c := IsUltrametricDist.norm_eq_of_norm_sub_lt_left
      (x := (1:F)) (y := (u:F)) (by rwa [norm_one])
    exact ⟨u,c.symm.trans (norm_one),a,r,t⟩

include hq in
theorem nodal_lift (h : (tateCurveAt q hq).toAffine.Equation x y) (hx : 1 ≤ ‖x‖) :
    1 ≤ ‖x+y‖ ∧ ∃ u : Fˣ, ‖(u:F)‖ = 1 ∧ u ∉ Subgroup.zpowers q ∧
      tateUniformizationX q u = x ∧ tateUniformizationY q u = y ∧
      ‖y/(x+y) - (u:F)‖ ≤ ‖(q:F)‖ := by
  obtain ⟨u,a,b,r,t⟩ := affine_unit hq h hx
  have k := nodal_error hq u a b
  rw [r,t] at k
  have v : 1 ≤ ‖x+y‖ := by
    have i : ‖1 - (u:F)‖ ≤ 1 := by
      simpa only [a,norm_one,max_self] using IsUltrametricDist.norm_sub_le_max (1:F) u
    have w : x = (1-(u:F))*(x+y) - (y-(u:F)*(x+y)) := by ring
    by_contra! z
    apply (not_lt.mpr hx)
    rw [w]
    refine (IsUltrametricDist.norm_sub_le_max _ _).trans_lt (max_lt ?_ (k.trans_lt hq))
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) i).trans_lt z
  refine ⟨v,u,a,notMem_zpowers_of_norm_eq_one hq.ne a b,r,t,?_⟩
  have ne : x+y ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le v)
  rw [div_sub' ne,mul_comm (x+y) (u:F),norm_div]
  exact (div_le_self (norm_nonneg _) v).trans k

end
end EPI.Elliptic.MarkedCubic
