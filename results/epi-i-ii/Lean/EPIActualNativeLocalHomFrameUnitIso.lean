import EPIActualNativeFrameChangeUnit
import EPIActualNativeLinearHomFrameNaturalSection

/-! A native Hom in two actual line frames is an isomorphism
precisely when its literal structure-ring coefficient is a unit. -/
noncomputable section
namespace EPI.ActualOpenDualFrame
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem actual_native_local_Hom_frame_scalar_isIso_iff
    {X : Scheme.{u}} (A B : X.Modules) (U : X.Opens)
    (a : O U.toScheme ≅ A.restrict U.ι) (b : O U.toScheme ≅ B.restrict U.ι)
    (r : Γ(X,U)) :
    IsIso (nativeLinearHomModuleSectionsEquiv A B U (r • nativeLinearHomFrameSection A B U a b)) ↔
      IsUnit r := by
  let R := Γ(U.toScheme,⊤)
  let c : R := U.topIso.inv r
  let M := A.restrict U.ι
  let N := B.restrict U.ι
  let m : M ⟶ N := nativeLinearHomModuleSectionsEquiv A B U (r • nativeLinearHomFrameSection A B U a b)
  have hm : m = a.inv ≫ b.hom ≫ N.globalSectionsSmul c := rfl
  have hcomp : a.hom ≫ m = (O U.toScheme).globalSectionsSmul c ≫ b.hom := by
    rw [hm, Iso.hom_inv_id_assoc]
    exact (globalSectionsSmul_naturality b.hom c).symm
  constructor
  · intro hi
    let _ : IsIso m := hi
    let e : O U.toScheme ≅ N := a ≪≫ asIso m
    obtain ⟨u,hu⟩ := actual_native_frame_change_is_unit b e
    have hu' : a.hom ≫ m = (O U.toScheme).globalSectionsSmul (↑u : R) ≫ b.hom := hu
    have hS := (cancel_mono b.hom).mp (hcomp.symm.trans hu')
    have hVal (z : R) : (O U.toScheme).unitHomEquivTop ((O U.toScheme).globalSectionsSmul z) = z := by
      change ((O U.toScheme).globalSectionsSmul z).app ⊤ (1 : R) = z
      exact (globalSectionsSmul_app_top_apply (O U.toScheme) z (1 : R)).trans (mul_one z)
    have hc : c = (↑u : R) := (hVal c).symm.trans ((congrArg (O U.toScheme).unitHomEquivTop hS).trans (hVal _))
    have hr : r = U.topIso.hom (↑u : R) := (U.topIso.inv_hom_id_apply r).symm.trans
      (congrArg (fun z : R => U.topIso.hom z) hc)
    exact hr.symm ▸ (u.isUnit.map U.topIso.hom.hom)
  · intro hr
    have hc : IsUnit c := hr.map U.topIso.inv.hom
    obtain ⟨u,hu⟩ := hc
    have hI : IsIso (N.globalSectionsSmul c) := hu ▸ (inferInstance : IsIso (N.globalSectionsSmul (↑u : R)))
    let _ : IsIso (N.globalSectionsSmul c) := hI
    change IsIso m
    exact hm.symm ▸ (inferInstance : IsIso (a.inv ≫ b.hom ≫ N.globalSectionsSmul c))

end EPI.ActualOpenDualFrame
