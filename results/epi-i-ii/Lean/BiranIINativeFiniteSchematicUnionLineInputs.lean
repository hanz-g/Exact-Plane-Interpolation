import BiranIINativeClosedLineFramedRestriction
import BiranIINativeSimultaneousPulledSectionFrame
import BiranIINativeCofinalSiteTensorFrame
import BiranIINativeOpenImmersionUnitSectionBijection

/-! Cohomological degree zero of a genuine finite schematic union:
sections of the original native line are uniquely recovered from
the actual main and labelled closed components and their intersections.
No independent model of the ambient scheme or of the restriction
morphisms is used. -/
namespace BiranII.NativeFiniteSchematicUnionLineSectionsInputs
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame
open BiranII.NativeClosedLineDiagram BiranII.NativeClosedLineFramedRestriction
open BiranII.NativePulledSectionBasis
open BiranII.NativeCofinalSiteTensorFrame BiranII.NativeOpenImmersionUnitSectionBijection
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

theorem actual_closed_native_unit_app_bijective_of_zero
    {X : Scheme.{u}} (J : X.IdealSheafData) (hJ : J = ⊥)
    (M : X.Modules) (U : X.Opens) :
    Function.Bijective ((nativePushPullLineUnit J.subschemeι M).app U) := by
  let f := J.subschemeι
  let _ : IsIso f := (Scheme.isIso_subschemeι_iff_eq_bot J).mpr hJ
  exact actual_native_openImmersion_unit_section_bijective f U
    (le_top.trans (Scheme.Hom.opensRange_of_isIso f).symm.le) M

theorem actual_native_cofinal_closed_frame_inputs
    {X : Scheme.{u}} (M : X.Modules) (hM : HasNativeCofinalFrames M)
    (W : X.Opens) (z : W) :
    ∃ V : X.affineOpens, V.val ≤ W ∧ z.val ∈ V.val ∧
      ∃ s : Γ(M,V.val), ∀ J' : X.IdealSheafData,
        Function.Bijective (actualClosedLineFramedValue J' M V s) := by
  obtain ⟨V,hVW,hz,⟨eV⟩⟩ := actual_affine_cofinal_native_frames M hM W z.val z.property
  obtain ⟨s,hs⟩ := actual_native_open_frame_has_simultaneous_pulled_basis V.val M eV
  exact ⟨V,hVW,hz,s,fun J' => hs J'.subschemeι⟩

theorem actual_closed_native_restriction_app_unit
    {X : Scheme.{u}} {J K : X.IdealSheafData} (h : J ≤ K)
    (M : X.Modules) (U : X.Opens) (s : Γ(M,U)) :
    (actualClosedLineRestriction h M).app U ((nativePushPullLineUnit J.subschemeι M).app U s) =
      (nativePushPullLineUnit K.subschemeι M).app U s :=
  congrArg (fun f : M ⟶ nativePushPullLine K.subschemeι M => f.app U s)
    (actualClosedLineRestriction_unit h M)

end
end BiranII.NativeFiniteSchematicUnionLineSectionsInputs
