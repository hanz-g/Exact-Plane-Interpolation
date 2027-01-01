import EPISchemeNativeRightTransportPreservesOne

/-! Freeze the typed native right application and its unit law at
abstract schemes. A concrete caller need only package its four arrows;
it never re-elaborates the transported Γ carriers or the proof of (1↦1). -/
namespace EPISchemeStructuralRightFramePackaged
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open EPIPaperI.CriticalNativeUnitPullbackStructural
open EPISchemeNativeRightTransportPreservesOne
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

structure StructuralRightFrameData (Z : Scheme.{u}) where
  source : Z.Opens
  target : Z.Opens
  applyOnSections : Γ(Z, source) →+ Γ(Z, target)
  one : applyOnSections 1 = 1

def structuralRightFrameData {Z L Y X : Scheme.{u}}
    (f : Z ⟶ L) (g : L ⟶ X) (i : Z ⟶ Y) (π : Y ⟶ X)
    (h : f ≫ g = i ≫ π) (U : X.Opens) : StructuralRightFrameData Z where
  source := f ⁻¹ᵁ (g ⁻¹ᵁ U)
  target := i ⁻¹ᵁ (π ⁻¹ᵁ U)
  applyOnSections :=
    let N := nativeUnit Z
    (((pushforwardComp f g).hom.app N ≫ (pushforwardCongr h).hom.app N ≫
      (pushforwardComp i π).inv.app N).app U).hom
  one := transport_comp_nativeUnit_app_one f g i π h U

theorem structuralRightFrameData_literal {Z L Y X : Scheme.{u}}
    (f : Z ⟶ L) (g : L ⟶ X) (i : Z ⟶ Y) (π : Y ⟶ X)
    (h : f ≫ g = i ≫ π) (U : X.Opens) (s : Γ(Z, f ⁻¹ᵁ (g ⁻¹ᵁ U))) :
    let N := nativeUnit Z
    (structuralRightFrameData f g i π h U).applyOnSections s =
      (((pushforwardComp f g).hom.app N ≫ (pushforwardCongr h).hom.app N ≫
        (pushforwardComp i π).inv.app N).app U).hom s := rfl

end
end EPISchemeStructuralRightFramePackaged
