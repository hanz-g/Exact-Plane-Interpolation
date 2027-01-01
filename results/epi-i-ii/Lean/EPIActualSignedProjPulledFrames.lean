import EPIProjSignedNativeChartRatioTransition
import EPIPaperISexticOriginalCobleDVRSecondWGammaHorizontalPullbackFrame

/-! Pull the real signed Proj frame transition to an arbitrary actual
scheme morphism and an identified native module. The scalar is the
actual restriction map applied to the original homogeneous ratio. -/
noncomputable section
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open EPI.ActualNativeFrameCoefficient EPI.ActualHorizontalPullbackFrame
open EPI.ProjSignedHomogeneousShift
open scoped AlgebraicGeometry
set_option autoImplicit false

namespace EPI.ActualSignedProjPulledFrames
universe u v
variable {A : Type u} {σ : Type v} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (G : ℕ → σ) [GradedRing G]

private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

def actualSignedProjPulledFrame {X : Scheme.{u}} (π : X ⟶ Proj G) (M : X.Modules)
    (n : ℤ) (e : M ≅ (pullback π).obj (Proj.twistingSheaf G n))
    {f : A} (hf : f ∈ G 1) (U : (Proj G).Opens) (hU : U ≤ Proj.basicOpen G f) :
    O (π ⁻¹ᵁ U).toScheme ≅ M.restrict (π ⁻¹ᵁ U).ι :=
  comparedPullbackFrame π U (Proj.twistingSheaf G n) M e
    (signedNativeChartFrame G hf U hU n)

/-- On a common test open, both actual pulled frames obey the same
signed-degree transition, through the true scheme coefficient map. -/
theorem actual_signed_Proj_pulled_frame_transition {X : Scheme.{u}}
    (π : X ⟶ Proj G) (M : X.Modules) (n : ℤ)
    (e : M ≅ (pullback π).obj (Proj.twistingSheaf G n))
    {f g : A} (hf : f ∈ G 1) (hg : g ∈ G 1)
    (U : (Proj G).Opens) (hF : U ≤ Proj.basicOpen G f) (hG : U ≤ Proj.basicOpen G g)
    (a : (Γ(Proj G,U))ˣ)
    (ha : (↑a : Γ(Proj G,U)) = signedOrderedRatio G hf hg U hF)
    (ha' : (↑(a⁻¹) : Γ(Proj G,U)) = signedOrderedRatio G hg hf U hG) :
    (actualSignedProjPulledFrame G π M n e hg U hG).hom =
      (O (π ⁻¹ᵁ U).toScheme).globalSectionsSmul
        ((morphismRestrict π U).appTop (U.topIso.inv (↑(a^n) : Γ(Proj G,U)))) ≫
        (actualSignedProjPulledFrame G π M n e hf U hF).hom := by
  apply comparedPullbackFrame_transition
  simp only [signedNativeChartFrame_hom]
  have ht := signedNativeChartGenerator_transition_by_actual_unit G hf hg U hF hG a ha ha' n
  exact (congrArg (EPI.ActualOpenModuleFrame.frameHom (Proj.twistingSheaf G n) U) ht).trans
    (frameHom_scalar_coefficient (Proj.twistingSheaf G n) U
      (Proj.twistingSheaf.epiThinChartGenerator n f hf U hF) (↑(a^n) : Γ(Proj G,U)))

end EPI.ActualSignedProjPulledFrames
