import EPIPaperICommonNestedPureDirections094

/-! I 2.6. Comparing the actual section obstruction with the canonical extension on the same central curve. -/

namespace EPI.Incidence.NormalDirections.Nested
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting EPI.ExtRow
open EPI.Incidence.NormalDirections.Tangent
open EPI.ExtRow.Thickening
open EPI.Incidence.Coble.NormalPencil
open LineExtension
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open scoped AlgebraicGeometry
universe u
variable {X Y Z : Scheme.{u}}

section
/-! Paper I, Proposition 2.6. The actual section obstruction and canonical conormal class differ by a nonzero scale. -/
variable (K : Type u) [Field K] [Y.Over (Spec (.of K))] [X.Over (Spec (.of K))]
  (j : X ⟶ Y) [j.IsOver (Spec (.of K))] [IsClosedImmersion j]
  [Smooth (X ↘ Spec (.of K))] [IsIntegral X]
  {L : X.Modules} (C : Realized K L) (t : Parameter j) {x : Γ(Y,⊤)} (u : Induced j x t)
  (T : Thickening x (central j)) (hp : T.p = quotient j)
  (N : InvertibleSheaf Y) (e : L ≅ (pullback j).obj N.obj)

  (b₀ : Module.finrank K (Cohomology (unitLine C.ideal.subscheme) 0) = 1)

include hp u b₀

/-- The scale can depend on the curve and the direction. Its precise
value is not needed to pass from pure extension classes to tests. -/
theorem velocity_multiple :
    ∃ c : K, c ≠ 0 ∧ extensionClass C.cartier (curve K j t C.ideal) =
      c • C.velocityClass j T N e := by
  by_cases n : C.velocityClass j T N e = 0
  · exact ⟨1,one_ne_zero,by rw [one_smul,n]; exact (velocity_vanishes K j C t u T hp N e).mp n⟩
  obtain ⟨a,b,z,h,hc,hz,ha⟩ := parameter_row C j T N e hp
  subst a
  let D : conormalRows C.ideal := ⟨_,_,b,z,h⟩
  let m : (curve K j t C.ideal).E ≅ D.E :=
    (pullbackComp C.ideal.subschemeι j).app (ambientIdeal j C.ideal).sheaf
  have hm : (curve K j t C.ideal).i ≫ m.hom = D.i := by
    have v : D.i ≫ m.inv = (curve K j t C.ideal).i :=
      curve_linear K j t C.ideal u hz
    rw [← v,Category.assoc,m.inv_hom_id,Category.comp_id]
  obtain ⟨r,hr⟩ := class_multiple C.ideal C.cartier b₀ (curve K j t C.ideal) D m hm
  refine ⟨r,fun he => n ((velocity_vanishes K j C t u T hp N e).mpr ?_),?_⟩
  · exact hr.trans (by rw [he,zero_smul])
  rw [hc]
  exact hr
end

end
end EPI.Incidence.NormalDirections.Nested
