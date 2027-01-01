import EPIActualNativeGlobalHomSectionsLinear

/-! The literal unit-morphism to global-section correspondence,
linear for the same explicit native coefficient map. -/
noncomputable section
namespace EPI.ActualNativeExplicitScalarTop
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualNativeHomScalar
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable {R : Type u} [CommRing R] {X : Scheme.{u}}
private abbrev O : X.Modules := SheafOfModules.unit X.ringCatSheaf

def actualNativeUnitHomTopLinearEquiv (a : R →+* Γ(X,⊤)) (M : X.Modules) :
    letI := actualNativeHomModule a (O (X := X)) M
    letI := actualNativeTopModule a M
    (O (X := X) ⟶ M) ≃ₗ[R] Γ(M,⊤) := by
  let _ := actualNativeHomModule a (O (X := X)) M
  let _ := actualNativeTopModule a M
  refine { toEquiv := M.unitHomEquivTop, map_add' := ?_, map_smul' := ?_ }
  · intro f g
    rfl
  · intro r f
    change M.unitHomEquivTop (f ≫ M.globalSectionsSmul (a r)) = a r • M.unitHomEquivTop f
    exact (M.unitHomEquivTop_comp f (M.globalSectionsSmul (a r))).trans
      (globalSectionsSmul_app_top_apply M (a r) (M.unitHomEquivTop f))

theorem actual_native_unit_Hom_top_linear_equiv_apply (a : R →+* Γ(X,⊤)) (M : X.Modules)
    (f : O (X := X) ⟶ M) :
    actualNativeUnitHomTopLinearEquiv a M f = M.unitHomEquivTop f := rfl

end EPI.ActualNativeExplicitScalarTop
