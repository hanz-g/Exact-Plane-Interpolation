import EPIActualNativeLineTensorCancelIsoAllFrames
import EPIActualNativeAmbientHomCoefficientOverlap

/-! Reflect the actual scalar of a native Hom after tensoring by a
common line. This is an equality of its literal coefficients in
all chosen frames, not only a global isomorphism of dimension. -/
namespace EPI.ActualNativeLineHomCancellation
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open EPI.ActualNativeAmbientHomCoefficientOverlap EPI.ActualNativeFramedCoefficientTransition
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem actual_native_Hom_restriction_reads_ambient_coefficient
    {X : Scheme.{u}} (A B : X.Modules) (m : A ⟶ B) (U : X.Opens)
    (a : O U.toScheme ≅ A.restrict U.ι) (b : O U.toScheme ≅ B.restrict U.ι) :
    (nativeLinearHomModuleSheaf A B).presheaf.map U.leTop.op
      (nativeGlobalLinearHomSectionsEquiv A B m) =
      ambientNativeHomFrameCoefficient m U a b • nativeLinearHomFrameSection A B U a b := by
  let mU := (restrictFunctor U.ι).map m
  let s : Γ(U.toScheme,⊤) := (O U.toScheme).unitHomEquivTop (a.hom ≫ mU ≫ b.inv)
  apply (nativeLinearHomModuleSectionsEquiv A B U).injective
  rw [nativeGlobalLinearHomSectionsEquiv_restrict]
  change mU = (a.inv ≫ b.hom) ≫ (B.restrict U.ι).globalSectionsSmul (U.topIso.inv (U.topIso.hom s))
  have hs : U.topIso.inv (U.topIso.hom s) = s := U.topIso.hom_inv_id_apply s
  rw [hs]
  calc
    _ = a.inv ≫ a.hom ≫ mU := (a.inv_hom_id_assoc mU).symm
    _ = a.inv ≫ ((O U.toScheme).globalSectionsSmul s ≫ b.hom) :=
      congrArg (a.inv ≫ ·) (coefficient_comp_target_frame mU a b)
    _ = a.inv ≫ b.hom ≫ (B.restrict U.ι).globalSectionsSmul s :=
      congrArg (a.inv ≫ ·) (globalSectionsSmul_naturality b.hom s)
    _ = _ := (Category.assoc _ _ _).symm

private theorem native_same_open_frame_id_restriction
    {X : Scheme.{u}} (A B : X.Modules) (U : X.Opens)
    (a : O U.toScheme ≅ A.restrict U.ι) (b : O U.toScheme ≅ B.restrict U.ι) :
    (nativeLinearHomModuleSheaf A B).presheaf.map
      (homOfLE (le_rfl : U≤U)).op (nativeLinearHomFrameSection A B U a b) =
        nativeLinearHomFrameSection A B U a b := by
  rw [show (homOfLE (le_rfl : U≤U) : U ⟶ U) = 𝟙 U from Subsingleton.elim _ _,op_id]
  exact ConcreteCategory.congr_hom ((nativeLinearHomModuleSheaf A B).presheaf.map_id (op U))
    (nativeLinearHomFrameSection A B U a b)

theorem actual_native_siteTensor_common_line_cancel_ambient_coefficients
    {X : Scheme.{u}} (A B L : X.Modules)
    (hA : HasNativeCofinalFrames A) (hB : HasNativeCofinalFrames B) (hL : HasNativeCofinalFrames L)
    (z : siteTensor A L ≅ siteTensor B L) :
    ∃ e : A ≅ B, ∀ (U : X.Opens)
      (a : O U.toScheme ≅ A.restrict U.ι)
      (b : O U.toScheme ≅ B.restrict U.ι)
      (d : O U.toScheme ≅ L.restrict U.ι),
      ambientNativeHomFrameCoefficient e.hom U a b =
        ambientNativeHomFrameCoefficient z.hom U
          (actualNativeOpenTensorPairFrame A L U a d)
          (actualNativeOpenTensorPairFrame B L U b d) := by
  obtain ⟨e,he⟩ := actual_native_siteTensor_common_line_cancel_iso_all_frames A B L hA hB hL z
  refine ⟨e,?_⟩
  intro U a b d
  let r := ambientNativeHomFrameCoefficient e.hom U a b
  let aT := actualNativeOpenTensorPairFrame A L U a d
  let bT := actualNativeOpenTensorPairFrame B L U b d
  have hx := he U a b d U le_rfl r
  have h₀ := actual_native_Hom_restriction_reads_ambient_coefficient A B e.hom U a b
  have h₁ := hx.mp (by rw [native_same_open_frame_id_restriction A B U a b]; exact h₀)
  have h₂ := actual_native_Hom_restriction_reads_ambient_coefficient (siteTensor A L) (siteTensor B L)
    z.hom U aT bT
  apply (native_linearHom_frame_section_is_basis (siteTensor A L) (siteTensor B L) U aT bT U le_rfl).injective
  rw [native_same_open_frame_id_restriction (siteTensor A L) (siteTensor B L) U aT bT]
  rw [native_same_open_frame_id_restriction (siteTensor A L) (siteTensor B L) U aT bT] at h₁
  exact h₁.symm.trans h₂

end
end EPI.ActualNativeLineHomCancellation
