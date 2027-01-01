import BiranIINativeIsoGroundGlobalSections
import EPIActualOpenModuleFrame
import EPIActualSpecGlobalScalar
/-! Literal open Γ(M,U) over the actual field arrow q equals the global
sections of the actual pulled module on U, via the native restriction
and the very same topIso coefficient field. No independent scalar action. -/
namespace BiranII.NativeOpenGroundSectionsIso
open AlgebraicGeometry CategoryTheory Opposite AlgebraicGeometry.Scheme.Modules
open BiranII.NativeIsoGroundGlobalSections EPI.ActualSpecGlobalScalar
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
theorem actual_native_open_ground_sections_iso
    (L : Type u) [Field L] {X : Scheme.{u}} (U : X.Opens)
    (q : U.toScheme ⟶ Spec (CommRingCat.of L)) (M : X.Modules) :
    let _ : U.toScheme.Over (Spec (CommRingCat.of L)) := ⟨q⟩
    let _ : Module L Γ(M,U) := Module.compHom Γ(M,U) (U.topIso.hom.hom.comp (coefficient q))
    Nonempty (Γ((pullback U.ι).obj M,⊤) ≃ₗ[L] Γ(M,U)) := by
  intro overU moduleU
  let _ : U.toScheme.Over (Spec (CommRingCat.of L)) := overU
  let _ : Module L Γ(M,U) := moduleU
  let V := U.ι ''ᵁ (⊤ : U.toScheme.Opens)
  let i : U ⟶ V := eqToHom U.ι_image_top.symm
  let R := M.restrict U.ι
  let e₀ := M.restrictAppIso U.ι ⊤
  let e₁ := M.presheaf.mapIso (eqToIso U.ι_image_top.symm).op
  let eTop := e₀ ≪≫ e₁
  let F : Γ(R,⊤) →ₗ[L] Γ(M,U) :=
    { toFun := fun s => eTop.hom s
      map_add' := fun x y => eTop.hom.hom.map_add x y
      map_smul' := by
        intro a s
        rw [base_smul_globalSections L]
        let c := coefficient q a
        change eTop.hom (c • s) = U.topIso.hom c • eTop.hom s
        have h₀ : e₀.hom (c • s) = (U.ι.appIso ⊤).inv c • e₀.hom s := rfl
        have h₁ : X.presheaf.map i.op ((U.ι.appIso ⊤).inv c) = U.topIso.hom c := by
          rw [U.ι_appIso]
          change X.presheaf.map i.op c = U.topIso.hom c
          rfl
        change M.presheaf.map i.op (e₀.hom (c • s)) =
          U.topIso.hom c • M.presheaf.map i.op (e₀.hom s)
        rw [h₀,M.map_smul,h₁] }
  let E := LinearEquiv.ofBijective F (ConcreteCategory.bijective_of_isIso eTop.hom)
  let e := ((restrictFunctorIsoPullback U.ι).app M).symm
  exact ⟨(nativeActualModuleIsoGroundSections L e).trans E⟩
end
end BiranII.NativeOpenGroundSectionsIso
