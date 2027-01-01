import EPIPaperICommonApplicationLiftedWindowAgrees
import EPIPaperISeamLabelling

/-! Compute the image of a point of a normalized affine chart in the exceptional line from its two displacement factors -/
namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.PlaneBlowup
open EPI.Incidence.Coble.ReesChange EPI.Incidence.Coble.RadialChart
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open scoped AlgebraicGeometry Matrix
universe u
variable {K S A : Type u} [Field K] [CommRing S] [Algebra K S] [CommRing A]
variable {v : Fin 2 → K} {φ : Polys K →ₐ[K] S} {ε : S →+* K}
    {D p : S} {y : Fin 2 → S} {i : Fin 2}
variable {W : Ten → Fin 2 → K} {j : Ten}
open PlaneBase (ofRing)
open RulingPoint (compose)
open Scheme.IdealSheafData
variable {e : EPI.Incidence.Marked.FieldOfDefinition →+* K}
open BlowBase
open EPI.Incidence.Marked (FieldOfDefinition)
theorem chart_lift_direction (d : Separated (specialList e))
    (x : SpecOf S ⟶ BlowBase.central e)
    (a : x ≫ down (specialList e) = ofRing φ.toRingHom ≫ front K)
    (h : ((centre (specialList e)).comap (x ≫ down (specialList e))).IsEffectiveCartier)
    (f : BranchFactor (specialList e j) φ ε D p y) (nz : ε (y i) ≠ 0) :
    ofRing ε ≫ x = MarkLine.rationalAt i (ε (y i.rev) / ε (y i)) ≫
      OldNodes.exceptional d j := by
  let L := chooseAll d j
  let Z := Localization.Away (chartDen φ D y i L)
  let α := algebraMap S Z
  obtain ⟨σ,u,l,hσ,w⟩ := f.window nz L
  have : IsOpenImmersion (ofRing α) := by dsimp only [ofRing,α,Z]; infer_instance
  have k := chart_lift_agrees d L x a h α σ hσ
  let z : Fin 2 → K := ![0,ε (y i.rev) / ε (y i)]
  obtain ⟨q,hq,t⟩ := OldNodes.on_ray d j i (show z 0 = 0 from rfl)
  have eq : ofRing u ≫ ofRing σ = q := by
    apply (cancel_mono (within L i)).mp
    rw [hq,Category.assoc]
    change ofRing u ≫ ofRing σ ≫ ofRing (restrictRing L i) = _
    rw [compose,compose,w]
    rfl
  conv_lhs => rw [← l,← compose,Category.assoc,k,← Category.assoc,eq]
  exact t

end
end EPI.Incidence.Coble.TwoWeights.Applications
