import EPIPaperISexticOriginalCobleDVRSecondActualEveryNativeRowAffineEquations
import EPIPaperISexticOriginalCobleDVRSecondActualWOldIdealSameInclusionFrame

/-! The actual τ-normalized pair of ambient native ideal frames on
every genuine second native row, including the Euler-corrected rows.
Both chosen native included values are literal τ/t and t on that
same actual affine. The image old ideal frame is the same-inclusion
pullback frame, so there is no free c compatibility hypothesis. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Opposite BiranII Scheme.Modules
open EPIPaperI.CobleSecondBlowupChart EPI.ActualOpenModuleFrame
open EPI.ActualIdealRegularFrame EPI.ActualNativePulledIdealGeneratorFrameBasis
open EPI.ActualNativeRegularProductNormalLine EPI.ActualSiteTensorSection EPI.ActualPullbackOpenFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := OriginalCobleDVRSecondGlobalRees K v
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev I (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev j := originalCobleDVRSecondGlobalWToSecond K v
private abbrev J := (j K v).ker
private abbrev D := originalCobleDVRSecondActualOldAmbientIdeal K v
private abbrev S := (originalCobleDVRSecondCentralGammaToW K v).ker
private abbrev V := originalCobleDVRSecondActualEveryNativeRowAffine K v
private abbrev u := originalCobleDVRSecondActualEveryNativeRowExceptionalGenerator K v
private abbrev z := originalCobleDVRSecondActualEveryNativeRowOldGenerator K v
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
private abbrev h (U : (F K v).affineOpens) (t tτ : actualReesIndex (I K v U))
    (hτ : tτ.val=originalCobleDVRSecondAffineTau K v U) :=
  original_actual_every_native_row_affine_equations K v U t tτ hτ

def originalCobleDVRSecondActualEveryNativeRowOldFrame
    (U : (F K v).affineOpens) (t tτ : actualReesIndex (I K v U))
    (hτ : tτ.val=originalCobleDVRSecondAffineTau K v U) :
    O (V K v U t).val.toScheme ≅ (D K v).sheaf.restrict (V K v U t).val.ι :=
  generatorOpenIso (D K v) (V K v U t) (z K v U t tτ)
    (h K v U t tτ hτ).2.2.1.left (h K v U t tτ hτ).1 _ le_rfl

def originalCobleDVRSecondActualEveryNativeRowExceptionalFrame
    (U : (F K v).affineOpens) (t tτ : actualReesIndex (I K v U))
    (hτ : tτ.val=originalCobleDVRSecondAffineTau K v U) :
    O (V K v U t).val.toScheme ≅ (J K v).sheaf.restrict (V K v U t).val.ι :=
  generatorOpenIso (J K v) (V K v U t) (u K v U t)
    (h K v U t tτ hτ).2.2.2.1.left (h K v U t tτ hτ).2.1 _ le_rfl

theorem original_actual_every_native_row_ambient_frame_included_values
    (U : (F K v).affineOpens) (t tτ : actualReesIndex (I K v U))
    (hτ : tτ.val=originalCobleDVRSecondAffineTau K v U) :
    let A := (V K v U t).val
    let a := originalCobleDVRSecondActualEveryNativeRowOldFrame K v U t tτ hτ
    let b := originalCobleDVRSecondActualEveryNativeRowExceptionalFrame K v U t tτ hτ
    (D K v).sheafι.app A (ambientCompatibleFrameSection (D K v).sheaf A a)=z K v U t tτ ∧
      (J K v).sheafι.app A (ambientCompatibleFrameSection (J K v).sheaf A b)=u K v U t := by
  let A := V K v U t
  let Q := h K v U t tτ hτ
  exact ⟨
    (congrArg ((D K v).sheafι.app A.val).hom
      (actual_native_generatorOpenIso_ambient_section_eq (D K v) A (z K v U t tτ)
        Q.2.2.1.left Q.1)).trans ((D K v).sheafι_app_sectionMk _ _),
    (congrArg ((J K v).sheafι.app A.val).hom
      (actual_native_generatorOpenIso_ambient_section_eq (J K v) A (u K v U t)
        Q.2.2.2.1.left Q.2.1)).trans ((J K v).sheafι_app_sectionMk _ _)⟩

theorem original_actual_every_native_row_ambient_normal_product
    (U : (F K v).affineOpens) (t tτ : actualReesIndex (I K v U))
    (hτ : tτ.val=originalCobleDVRSecondAffineTau K v U) :
    let A := (V K v U t).val
    let a := originalCobleDVRSecondActualEveryNativeRowOldFrame K v U t tτ hτ
    let b := originalCobleDVRSecondActualEveryNativeRowExceptionalFrame K v U t tτ hτ
    actualNativeIncludedIdealValue (D K v) A (ambientCompatibleFrameSection (D K v).sheaf A a) *
      actualNativeIncludedIdealValue (J K v) A (ambientCompatibleFrameSection (J K v).sheaf A b) =
        (Y K v).presheaf.map A.leTop.op (originalCobleDVRSecondGlobalParameter K v) := by
  let A := (V K v U t).val
  let a := originalCobleDVRSecondActualEveryNativeRowOldFrame K v U t tτ hτ
  let b := originalCobleDVRSecondActualEveryNativeRowExceptionalFrame K v U t tτ hτ
  have H := original_actual_every_native_row_ambient_frame_included_values K v U t tτ hτ
  have hD : actualNativeIncludedIdealValue (D K v) A (ambientCompatibleFrameSection (D K v).sheaf A a)=
      z K v U t tτ := H.1
  have hJ : actualNativeIncludedIdealValue (J K v) A (ambientCompatibleFrameSection (J K v).sheaf A b)=
      u K v U t := H.2
  exact (congrArg₂ (fun x y : Γ(Y K v,A) => x*y) hD hJ).trans
    (h K v U t tτ hτ).2.2.2.2

theorem original_actual_every_native_row_W_old_image_frame_included_value
    (U : (F K v).affineOpens) (t tτ : actualReesIndex (I K v U))
    (hτ : tτ.val=originalCobleDVRSecondAffineTau K v U) :
    let A := (V K v U t).val
    let a := originalCobleDVRSecondActualEveryNativeRowOldFrame K v U t tτ hτ
    let c := originalActualWOldIdealImageFrame K v A a
    (S K v).sheafι.app ((j K v)⁻¹ᵁ A)
      (ambientCompatibleFrameSection (S K v).sheaf ((j K v)⁻¹ᵁ A) c)=
      (j K v).app A (z K v U t tτ) :=
  (original_actual_W_old_ideal_image_frame_inclusion K v _ _).trans
    (congrArg ((j K v).app ((V K v U t).val)).hom
      (original_actual_every_native_row_ambient_frame_included_values K v U t tτ hτ).1)

end EPIPaperISexticProj.E0AlgebraicSpecialization
