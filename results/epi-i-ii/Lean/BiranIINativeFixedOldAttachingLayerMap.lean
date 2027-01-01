import BiranIINativeRetainedBinaryFormEquiv
import BiranIINativePullbackTraceSectionsIso
import BiranIINativeClosedLineDiagram

/-! The exact old attaching coefficient and fixed old restriction map.
These two definitions are independent of every moved marked family and
of every new vertical image proof. Their original qualified names
are preserved. Defining them here keeps the quantifier order of the
old restriction before the simultaneous direction choice explicit. -/
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open BiranII BiranII.NativeClosedLineDiagram BiranII.NativePushforwardGlobalSectionsCokernel
open BiranII.NativeIsoGroundGlobalSections BiranII.NativePullbackTraceSectionsIso
open BiranII.NativeAttachingBinaryProjectiveFractions BiranII.NativeAttachingBinaryProjectiveGroundSections
open BiranII.NativeRetainedBinaryFormEquiv
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k] [Infinite k]
local notation "GL" => (attachingGrading k)

namespace BiranII.NativeAttachingTraceTopLayerRange
def nativeAttachingTraceBinaryLayerIso (d : ℕ) :
    let _ : (Proj GL).Over (Spec (CommRingCat.of k)) := ⟨Proj.toSpecCoeff (R := k) GL⟩
    Γ(Proj.twistingSheaf GL (d : ℤ),⊤) ≃ₗ[k] Layer k d :=
  (actualNativeAttachingHomogeneousGroundSections k d).symm.trans
    (nativeRetainedBinaryFormEquiv k d).symm

end BiranII.NativeAttachingTraceTopLayerRange

open BiranII.NativeAttachingTraceTopLayerRange
namespace BiranII.NativeCentralFixedOuterLayerMap
def nativeFixedOldAttachingLayerMap {X₀ R₀ : Scheme.{u}}
    [X₀.Over (Spec (CommRingCat.of k))] [R₀.Over (Spec (CommRingCat.of k))]
    (j₀ : R₀ ⟶ X₀) [j₀.IsOver (Spec (CommRingCat.of k))]
    (M₀ : X₀.Modules) (d : ℕ) (w₀ : R₀ ≅ Proj GL)
    (hW : w₀.hom ≫ Proj.toSpecCoeff (R := k) GL = (R₀ ↘ Spec (CommRingCat.of k)))
    (e₀ : (pullback j₀).obj M₀ ≅
      (pullback w₀.hom).obj (Proj.twistingSheaf GL (d : ℤ))) :
    Γ(M₀,⊤) →ₗ[k] Layer k d := by
  let _ : (Proj GL).Over (Spec (CommRingCat.of k)) := ⟨Proj.toSpecCoeff (R := k) GL⟩
  let _ : w₀.hom.IsOver (Spec (CommRingCat.of k)) := ⟨hW⟩
  let T := Proj.twistingSheaf GL (d : ℤ)
  let U := nativeActualPushforwardGlobalSectionsEquiv k j₀ ((pullback j₀).obj M₀)
  let F := nativePullbackTraceSectionsIso k w₀ T e₀
  let P := nativeAttachingTraceBinaryLayerIso k d
  exact ((U.trans F).trans P).toLinearMap.comp
    (nativeActualGroundSectionsMap k (nativePushPullLineUnit j₀ M₀))

end BiranII.NativeCentralFixedOuterLayerMap
end
