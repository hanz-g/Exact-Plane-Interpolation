import EPIActualSignedProjPulledFrames
import EPIProjSignedActualOrderedRatioUnit

/-! Use the actual ordered homogeneous ratio unit on the inverse
image open. The two fraction values are forced; there is no unit
argument or signed scalar hypothesis to repeat in concrete consumers. -/
noncomputable section
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open EPI.ProjSignedHomogeneousShift
open scoped AlgebraicGeometry
set_option autoImplicit false

namespace EPI.ActualSignedProjPulledFrames
universe u v
variable {A : Type u} {σ : Type v} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (G : ℕ → σ) [GradedRing G]

private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

def actualPulledOrderedRatioUnit {X : Scheme.{u}} (π : X ⟶ Proj G)
    {f g : A} (hf : f ∈ G 1) (hg : g ∈ G 1) (U : (Proj G).Opens)
    (hF : U ≤ Proj.basicOpen G f) (hG : U ≤ Proj.basicOpen G g) :
    (Γ((π ⁻¹ᵁ U).toScheme,⊤))ˣ :=
  let r := (morphismRestrict π U).appTop.hom.comp U.topIso.inv.hom
  Units.map r.toMonoidHom (signedOrderedRatioUnit G hf hg U hF hG)

theorem actualPulledOrderedRatioUnit_pow {X : Scheme.{u}} (π : X ⟶ Proj G)
    {f g : A} (hf : f ∈ G 1) (hg : g ∈ G 1) (U : (Proj G).Opens)
    (hF : U ≤ Proj.basicOpen G f) (hG : U ≤ Proj.basicOpen G g) (n : ℤ) :
    (↑((actualPulledOrderedRatioUnit G π hf hg U hF hG)^n) : Γ((π ⁻¹ᵁ U).toScheme,⊤)) =
      (morphismRestrict π U).appTop (U.topIso.inv
        (↑((signedOrderedRatioUnit G hf hg U hF hG)^n) : Γ(Proj G,U))) := by
  let p := (morphismRestrict π U).appTop.hom.comp U.topIso.inv.hom
  let y := signedOrderedRatioUnit G hf hg U hF hG
  exact congrArg (fun z : (Γ((π ⁻¹ᵁ U).toScheme,⊤))ˣ => (↑z : Γ((π ⁻¹ᵁ U).toScheme,⊤)))
    (map_zpow (Units.map p.toMonoidHom) y n).symm

theorem actual_signed_Proj_pulled_frame_transition_using_ratio {X : Scheme.{u}}
    (π : X ⟶ Proj G) (M : X.Modules) (n : ℤ)
    (e : M ≅ (pullback π).obj (Proj.twistingSheaf G n))
    {f g : A} (hf : f ∈ G 1) (hg : g ∈ G 1)
    (U : (Proj G).Opens) (hF : U ≤ Proj.basicOpen G f) (hG : U ≤ Proj.basicOpen G g) :
    (actualSignedProjPulledFrame G π M n e hg U hG).hom =
      (O (π ⁻¹ᵁ U).toScheme).globalSectionsSmul
        (↑((actualPulledOrderedRatioUnit G π hf hg U hF hG)^n) : Γ((π ⁻¹ᵁ U).toScheme,⊤)) ≫
          (actualSignedProjPulledFrame G π M n e hf U hF).hom := by
  let y := signedOrderedRatioUnit G hf hg U hF hG
  have h := actual_signed_Proj_pulled_frame_transition G π M n e hf hg U hF hG y rfl rfl
  rw [actualPulledOrderedRatioUnit_pow]
  exact h

end EPI.ActualSignedProjPulledFrames
