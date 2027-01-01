import BiranIINativeCentralMultiSeam
import BiranIINativeCentralSameSeamCoefficientSquare
import BiranIINativeFixedOldAttachingLayerMap

/-! The exact fixed old global-section restriction map used in the
corner theorem. Its definition involves ONLY the original strict
surface and its fixed attaching curve and line; the real central
second-family map is transported to it by the actual closed seam iso. -/
namespace BiranII.NativeCentralFixedOuterLayerMap
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open BiranII BiranII.NativeClosedLineDiagram BiranII.NativePushforwardGlobalSectionsCokernel
open BiranII.NativeIsoGroundGlobalSections BiranII.NativeCentralFixedSeamTrace
open BiranII.NativeCentralSameSeamCoefficientSquare BiranII.NativePullbackTraceSectionsIso
open BiranII.NativeAttachingTraceTopLayerRange BiranII.NativeAttachingBinaryProjectiveFractions
open BiranII.NativeCentralMultiSeam
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u v
variable (k : Type u) [Field k] [Infinite k]
local notation "GL" => (attachingGrading k)

set_option maxRecDepth 2048 in
theorem actual_native_central_fixed_outer_layer_map
    {X X₀ R₀ : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
    {ι : Type v} (I : X.IdealSheafData) (J : ι → X.IdealSheafData) (M : X.Modules)
    [I.subscheme.Over (Spec (CommRingCat.of k))] [I.subschemeι.IsOver (Spec (CommRingCat.of k))]
    [X₀.Over (Spec (CommRingCat.of k))] [R₀.Over (Spec (CommRingCat.of k))]
    (i : ι) [(I ⊔ J i).subscheme.Over (Spec (CommRingCat.of k))]
    [(I ⊔ J i).subschemeι.IsOver (Spec (CommRingCat.of k))]
    (eX : I.subscheme ≅ X₀) [eX.hom.IsOver (Spec (CommRingCat.of k))]
    (eR : (I ⊔ J i).subscheme ≅ R₀)
    (j₀ : R₀ ⟶ X₀) [j₀.IsOver (Spec (CommRingCat.of k))]
    (h : Scheme.IdealSheafData.inclusion (show I ≤ I ⊔ J i from le_sup_left) ≫ eX.hom =
      eR.hom ≫ j₀)
    (M₀ : X₀.Modules) (eM : (pullback I.subschemeι).obj M ≅ (pullback eX.hom).obj M₀)
    (d : ℕ) (w₀ : R₀ ≅ Proj GL)
    (hW : w₀.hom ≫ Proj.toSpecCoeff (R := k) GL = (R₀ ↘ Spec (CommRingCat.of k)))
    (hR : (eR ≪≫ w₀).hom ≫ Proj.toSpecCoeff (R := k) GL =
      ((I ⊔ J i).subscheme ↘ Spec (CommRingCat.of k)))
    (e₀ : (pullback j₀).obj M₀ ≅
      (pullback w₀.hom).obj (Proj.twistingSheaf GL (d : ℤ))) :
    let _ : (Proj GL).Over (Spec (CommRingCat.of k)) := ⟨Proj.toSpecCoeff (R := k) GL⟩
    let _ : w₀.hom.IsOver (Spec (CommRingCat.of k)) := ⟨hW⟩
    let _ : (eR ≪≫ w₀).hom.IsOver (Spec (CommRingCat.of k)) := ⟨hR⟩
    let T := Proj.twistingSheaf GL (d : ℤ)
    let C := nativeCentralFixedOuterSeamIso I (J i) M eX eR j₀ h M₀ eM w₀ T e₀
    let E := (nativeActualIsoPullbackGroundSections k eX M₀).trans
      (nativeActualModuleIsoGroundSections k eM.symm)
    let V := E.trans (nativeActualPushforwardGlobalSectionsEquiv k I.subschemeι
      ((pullback I.subschemeι).obj M)).symm
    let U := nativeActualPushforwardGlobalSectionsEquiv k (I ⊔ J i).subschemeι
      ((pullback (I ⊔ J i).subschemeι).obj M)
    let G := nativePullbackTraceSectionsIso k (eR ≪≫ w₀) T C
    let eT := (U.trans G).trans (nativeAttachingTraceBinaryLayerIso k d)
    ∀ x : Γ(M₀,⊤),
      eT (nativeCentralStrictMap k I J M i (V x)) =
        nativeFixedOldAttachingLayerMap k j₀ M₀ d w₀ hW e₀ x := by
  intro overP overW overR T C E V U G eT x
  let _ : (Proj GL).Over (Spec (CommRingCat.of k)) := overP
  let _ : w₀.hom.IsOver (Spec (CommRingCat.of k)) := overW
  let _ : (eR ≪≫ w₀).hom.IsOver (Spec (CommRingCat.of k)) := overR
  let F := nativePullbackTraceSectionsIso k w₀ T e₀
  let P := nativeAttachingTraceBinaryLayerIso k d
  have hSq := actual_native_central_fixed_outer_coefficient_square k I (J i) M eX eR j₀ h M₀ eM w₀ T e₀ x
  change P (G ((actualClosedLineRestriction (show I ≤ I ⊔ J i from le_sup_left) M).app ⊤ (E x))) =
    P (F (EPI.ActualNativePullbackSections.actualNativePullSection j₀ M₀ ⊤ x))
  exact congrArg P hSq

end
end BiranII.NativeCentralFixedOuterLayerMap
