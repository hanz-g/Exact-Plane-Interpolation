import EPIPaperICommonLiftReadPlane

/-! The chosen equation restricts to zero in its own bundle on the divisor. -/
namespace EPI.Incidence.Coble.TwoWeights.Lift
noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Marked hiding X
open ProjectiveMarks BlowCenter Hartogs BinaryFrame Bridge
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeTwistFrame
open EPIPaperI.CriticalOriginalProperAmbientH0FatPointJets
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open Proj.twistingSheaf
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u


open CategoryTheory.MonoidalCategory BiranII.NativeClosedLineDiagram
open EPI.ActualNormalConnecting EPI.ActualNormalConnecting.Realized
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  {M : X.Modules} (C : Realized K M)


theorem own_zero [IsIntegral X] :
    C.ideal.subschemeι.pullbackSections M ⊤ C.section₀ = 0 := by
  obtain ⟨z,_⟩ := C.equation
  let p := nativePushPullLineUnit C.ideal.subschemeι M
  have s : C.equationArrow.app ⊤ (1 : Γ(X,⊤)) = C.section₀ :=
    (M.unitHomEquivTop_symm_val_app C.section₀ ⊤ (1 : Γ(X,⊤))).trans
      ((one_smul Γ(X,⊤) _).trans (ConcreteCategory.congr_hom (M.presheaf.map_id _) C.section₀))
  change p.app ⊤ C.section₀ = 0
  rw [← s]
  exact congrArg (fun f : (𝟙_ X.Modules) ⟶ _ => f.app ⊤ (1 : Γ(X,⊤))) z

end
end EPI.Incidence.Coble.TwoWeights.Lift
