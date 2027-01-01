import EPIActualNativeFrameCoefficient
import EPIActualNativeAmbientHomCoefficientOverlap

/-! The native Hom coefficient is literally the multiplier of its
map on the original ambient chosen frame section. This bridges an
exact local coefficient to a global chosen frame-value equation. -/
noncomputable section
namespace EPI.ActualNativeAmbientHomCoefficientOverlap
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualNativeFrameCoefficient EPI.ActualNativeFramedCoefficientTransition
open EPI.ActualOpenModuleFrame EPI.ActualOpenDualFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

private theorem native_frameHom_injective {X : Scheme.{u}} (M : X.Modules) (U : X.Opens) :
    Function.Injective (frameHom M U) := by
  intro s t h
  have hR : restrictedBasisSection M U s = restrictedBasisSection M U t :=
    (M.restrict U.ι).unitHomEquivTop.symm.injective h
  have hE (z : Γ(M,U)) : nativeOpenTopLinearEquiv M U (restrictedBasisSection M U z) = z := by
    let i : U ⟶ U.ι ''ᵁ (⊤ : U.toScheme.Opens) := eqToHom U.ι_image_top.symm
    let j : U.ι ''ᵁ (⊤ : U.toScheme.Opens) ⟶ U := homOfLE (U.ι_image_le ⊤)
    change M.presheaf.map i.op (M.presheaf.map j.op z) = z
    have hij : i ≫ j = 𝟙 U := Subsingleton.elim _ _
    rw [← ConcreteCategory.comp_apply,← Functor.map_comp,← op_comp,hij]
    exact ConcreteCategory.congr_hom (M.presheaf.map_id (op U)) z
  exact (hE s).symm.trans ((congrArg (nativeOpenTopLinearEquiv M U) hR).trans (hE t))

theorem actual_native_ambient_Hom_frame_value
    {X : Scheme.{u}} {A B : X.Modules} (m : A ⟶ B) (U : X.Opens)
    (a : O U.toScheme ≅ A.restrict U.ι) (b : O U.toScheme ≅ B.restrict U.ι) :
    m.app U (ambientCompatibleFrameSection A U a) =
      ambientNativeHomFrameCoefficient m U a b • ambientCompatibleFrameSection B U b := by
  let c := ambientNativeHomFrameCoefficient m U a b
  let s := ambientCompatibleFrameSection A U a
  let t := ambientCompatibleFrameSection B U b
  let r : Γ(U.toScheme,⊤) := (O U.toScheme).unitHomEquivTop (a.hom ≫ (restrictFunctor U.ι).map m ≫ b.inv)
  have hr : U.topIso.inv c = r := U.topIso.hom_inv_id_apply r
  apply native_frameHom_injective B U
  have hs : frameHom B U (m.app U s) = a.hom ≫ (restrictFunctor U.ι).map m :=
    (frameHom_comp_native_restrict_map m U s).symm.trans
      (congrArg (· ≫ (restrictFunctor U.ι).map m) (ambientCompatibleFrameSection_hom A U a))
  have ht : frameHom B U (c • t) = (O U.toScheme).globalSectionsSmul r ≫ b.hom :=
    (frameHom_scalar_coefficient B U t c).trans
      (congrArg₂ (· ≫ ·) (congrArg ((O U.toScheme).globalSectionsSmul) hr)
        (ambientCompatibleFrameSection_hom B U b))
  exact hs.trans ((coefficient_comp_target_frame ((restrictFunctor U.ι).map m) a b).trans ht.symm)

end EPI.ActualNativeAmbientHomCoefficientOverlap
