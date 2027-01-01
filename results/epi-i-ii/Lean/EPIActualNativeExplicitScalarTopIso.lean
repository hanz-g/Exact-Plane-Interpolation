import TauCeti.AlgebraicGeometry.Modules.GlobalSections

/-! Actual native module iso evaluated at top, linear for the same
explicit scalar map rather than an alternative ground scheme instance. -/
noncomputable section
namespace EPI.ActualNativeExplicitScalarTop
open AlgebraicGeometry CategoryTheory Opposite AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable {R : Type u} [CommRing R] {X : Scheme.{u}}

abbrev actualNativeTopModule (a : R →+* Γ(X,⊤)) (M : X.Modules) :
    Module R Γ(M,⊤) := Module.compHom Γ(M,⊤) a

def actualNativeTopIsoLinearEquiv (a : R →+* Γ(X,⊤)) {M N : X.Modules} (e : M ≅ N) :
    letI := actualNativeTopModule a M
    letI := actualNativeTopModule a N
    Γ(M,⊤) ≃ₗ[R] Γ(N,⊤) := by
  let _ := actualNativeTopModule a M
  let _ := actualNativeTopModule a N
  exact {
    toFun := e.hom.app ⊤
    invFun := e.inv.app ⊤
    left_inv := fun s => by
      have h := congrArg (fun f : M ⟶ M => f.app ⊤ s) e.hom_inv_id
      simpa only [Scheme.Modules.Hom.comp_app,ConcreteCategory.comp_apply,Scheme.Modules.Hom.id_app,
        ConcreteCategory.id_apply] using h
    right_inv := fun s => by
      have h := congrArg (fun f : N ⟶ N => f.app ⊤ s) e.inv_hom_id
      simpa only [Scheme.Modules.Hom.comp_app,ConcreteCategory.comp_apply,Scheme.Modules.Hom.id_app,
        ConcreteCategory.id_apply] using h
    map_add' := (e.hom.app ⊤).hom.map_add
    map_smul' := fun r s => by
      change e.hom.app ⊤ (a r • s) = a r • e.hom.app ⊤ s
      exact Scheme.Modules.Hom.app_smul e.hom (a r) s }

theorem actual_native_top_iso_linear_equiv_apply (a : R →+* Γ(X,⊤))
    {M N : X.Modules} (e : M ≅ N) (s : Γ(M,⊤)) :
    actualNativeTopIsoLinearEquiv a e s = e.hom.app ⊤ s := rfl

end EPI.ActualNativeExplicitScalarTop
