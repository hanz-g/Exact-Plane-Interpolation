import EPIActualNativeHomGlobalIsoScalar
import EPIActualNativeAmbientHomCoefficientOverlap

/-! Normalize a native Hom section in *any* chosen actual source
and target frames, against one genuine global iso. The varying
factor is explicitly the coefficient of that very global iso,
rather than separately choosing an unspecified frame on each open. -/
namespace EPI.ActualNativeHomGlobalIsoScalar
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualNativeAmbientHomCoefficientOverlap
open EPI.ActualNativeFramedCoefficientTransition
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem native_global_iso_aligned_frame_in_any_frames
    {X : Scheme.{u}} (A B : X.Modules) (e : A ≅ B) (U : X.Opens)
    (a : O U.toScheme ≅ A.restrict U.ι) (b : O U.toScheme ≅ B.restrict U.ι) :
    nativeLinearHomFrameSection A B U a (a ≪≫ (restrictFunctor U.ι).mapIso e) =
      ambientNativeHomFrameCoefficient e.hom U a b • nativeLinearHomFrameSection A B U a b := by
  let eU := (restrictFunctor U.ι).map e.hom
  let s : Γ(U.toScheme,⊤) := (O U.toScheme).unitHomEquivTop (a.hom ≫ eU ≫ b.inv)
  change a.inv ≫ (a ≪≫ (restrictFunctor U.ι).mapIso e).hom =
    (a.inv ≫ b.hom) ≫ (B.restrict U.ι).globalSectionsSmul
      (U.topIso.inv (U.topIso.hom s))
  have hs : U.topIso.inv (U.topIso.hom s) = s := U.topIso.hom_inv_id_apply s
  rw [hs,Iso.trans_hom,Functor.mapIso_hom]
  have h := coefficient_comp_target_frame eU a b
  change a.hom ≫ eU = (O U.toScheme).globalSectionsSmul s ≫ b.hom at h
  calc
    _ = a.inv ≫ ((O U.toScheme).globalSectionsSmul s ≫ b.hom) :=
      congrArg (a.inv ≫ ·) h
    _ = a.inv ≫ b.hom ≫ (B.restrict U.ι).globalSectionsSmul s :=
      congrArg (a.inv ≫ ·) (globalSectionsSmul_naturality b.hom s)
    _ = _ := (Category.assoc _ _ _).symm

theorem exists_actual_native_Hom_scalar_for_all_local_coefficients
    {X : Scheme.{u}} (A B : X.Modules) (hA : HasNativeCofinalFrames A)
    (e : A ≅ B) (m : A ⟶ B) :
    ∃ c : Γ(X,⊤), ∀ (U : X.Opens)
      (a : O U.toScheme ≅ A.restrict U.ι) (b : O U.toScheme ≅ B.restrict U.ι) (r : Γ(X,U)),
      (nativeLinearHomModuleSheaf A B).presheaf.map U.leTop.op
        (nativeGlobalLinearHomSectionsEquiv A B m) = r • nativeLinearHomFrameSection A B U a b →
      r = (X.presheaf.map U.leTop.op c) * ambientNativeHomFrameCoefficient e.hom U a b := by
  obtain ⟨c,hc⟩ := exists_actual_native_Hom_scalar_in_all_aligned_frames A B hA e m
  refine ⟨c,?_⟩
  intro U a b r hr
  have h := hc U a
  rw [native_global_iso_aligned_frame_in_any_frames A B e U a b] at h
  rw [← mul_smul] at h
  let h₀ := (nativeLinearHomModuleSectionsEquiv A B U).symm
    (a.inv ≫ b.hom)
  have hMap : (nativeLinearHomModuleSheaf A B).presheaf.map
      (homOfLE (le_rfl : U≤U)).op h₀ = h₀ := by
    rw [show (homOfLE (le_rfl : U≤U) : U ⟶ U) = 𝟙 U from Subsingleton.elim _ _,op_id]
    exact ConcreteCategory.congr_hom ((nativeLinearHomModuleSheaf A B).presheaf.map_id (op U)) h₀
  apply (native_linearHom_frame_section_is_basis A B U a b U le_rfl).injective
  change r • (nativeLinearHomModuleSheaf A B).presheaf.map (homOfLE (le_rfl : U≤U)).op h₀ =
    ((X.presheaf.map U.leTop.op c)*ambientNativeHomFrameCoefficient e.hom U a b) •
      (nativeLinearHomModuleSheaf A B).presheaf.map (homOfLE (le_rfl : U≤U)).op h₀
  rw [hMap]
  exact hr.symm.trans h

end
end EPI.ActualNativeHomGlobalIsoScalar
