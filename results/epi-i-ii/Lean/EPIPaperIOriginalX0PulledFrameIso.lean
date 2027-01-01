import EPIPaperIOriginalX0BaseFrameIso
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.CategoryTheory.Adjunction.Unique

/-! On the true X₀ inverse-image open of the given morphism π, use
the actual native pullback of the same base frame. -/

open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPIPaperI.OriginalX0PulledFrameIso

open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.OriginalX0BaseFrameModule EPIPaperI.OriginalX0BaseFrameIso

universe u
noncomputable section
variable {K : Type u} [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra
variable {Y : Scheme.{u}} (π : Y ⟶ originalPlane K)

abbrev W := π ⁻¹ᵁ originalOpen K

/-- The original morphism restricted to the actual inverse-image open. -/
def originalOpenFactor : (W π).toScheme ⟶ (originalOpen K).toScheme :=
  π.resLE (originalOpen K) (W π) le_rfl

theorem originalOpenFactor_comp :
    originalOpenFactor π ≫ (originalOpen K).ι = (W π).ι ≫ π := by
  rw [originalOpenFactor, Scheme.Hom.resLE_comp_ι]

/-- Mate of the native pushforward comparison for the actual open square. -/
def originalOpenPullbackComparison :
    Scheme.Modules.pullback π ⋙ restrictFunctor (W π).ι ≅
      restrictFunctor (originalOpen K).ι ⋙ Scheme.Modules.pullback (originalOpenFactor π) := by
  let u := (originalOpen K).ι
  let j := (W π).ι
  let f := originalOpenFactor π
  let R : pushforward f ⋙ pushforward u ≅ pushforward j ⋙ pushforward π :=
    pushforwardComp f u ≪≫ pushforwardCongr (originalOpenFactor_comp π) ≪≫ (pushforwardComp j π).symm
  let A := (pullbackPushforwardAdjunction π).comp (restrictAdjunction j)
  let B := (restrictAdjunction u).comp (pullbackPushforwardAdjunction f)
  let B' : (restrictFunctor u ⋙ Scheme.Modules.pullback f) ⊣ (pushforward j ⋙ pushforward π) :=
    B.ofNatIsoRight R
  exact A.leftAdjointUniq B'

/-- Use the ringed-site comparison on the same actual morphism, with the
instance from that scheme's native adjunction. -/
private def pullbackOfUnitIso {S T : Scheme.{u}} (f : S ⟶ T) :
    (Scheme.Modules.pullback f).obj (SheafOfModules.unit T.ringCatSheaf) ≅
      (SheafOfModules.unit S.ringCatSheaf : S.Modules) := by
  let _ : (SheafOfModules.pushforward.{u} f.toRingCatSheafHom).IsRightAdjoint := by
    change (Scheme.Modules.pushforward f).IsRightAdjoint
    exact (Scheme.Modules.pullbackPushforwardAdjunction f).isRightAdjoint
  let _ : (Opens.map f.base).Final := inferInstance
  let h : (Scheme.Modules.pullback f).obj (SheafOfModules.unit T.ringCatSheaf) ⟶
      (SheafOfModules.unit S.ringCatSheaf : S.Modules) :=
    SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom
  let _ : IsIso h := by
    change IsIso (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom)
    infer_instance
  exact asIso h

/-- The true pulled-back O(D), restricted to the original inverse image
of D₊X₀, with trivialization obtained from exactly the base X₀ᴰ frame. -/
def actualPulledX₀FrameIso (D : ℕ) :
    ((Scheme.Modules.pullback π).obj (Proj.twistingSheaf (grade K) (D : ℤ))).restrict (W π).ι ≅
      (SheafOfModules.unit (W π).toScheme.ringCatSheaf : (W π).toScheme.Modules) :=
  (originalOpenPullbackComparison π).app (Proj.twistingSheaf (grade K) (D : ℤ)) ≪≫
    (Scheme.Modules.pullback (originalOpenFactor π)).mapIso (chartFrameIso K D) ≪≫
    pullbackOfUnitIso (originalOpenFactor π)

end
end EPIPaperI.OriginalX0PulledFrameIso
