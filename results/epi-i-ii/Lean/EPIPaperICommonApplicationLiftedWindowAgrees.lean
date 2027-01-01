import EPIPaperICommonApplicationBranchWindow
import EPIPaperIRulingMaps

/-! The chart computation agrees with any flat pullback of the given lift to the same blowup -/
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
theorem chart_lift_agrees
    (d : Separated W) (L : ProjectiveMarks.Window W j) (x : SpecOf S ⟶ Surface W)
    (p : x ≫ down W = ofRing φ.toRingHom ≫ front K)
    (h : ((centre W).comap (x ≫ down W)).IsEffectiveCartier)
    (α : S →+* A) [Flat (ofRing α)] (σ : RingOf L i →+* A)
    (s : (σ.comp (restrictRing L i)).comp (radial (W j) i) = α.comp φ.toRingHom) :
    ofRing α ≫ x = ofRing σ ≫ entry d L i := by
  have q : ofRing σ ≫ within L i ≫ ofRing (radial (W j) i) =
      ofRing α ≫ ofRing φ.toRingHom := by
    change ofRing σ ≫ ofRing (restrictRing L i) ≫ ofRing (radial (W j) i) = _
    rw [← Category.assoc,compose,compose,s,compose]
  apply (centre W).blowup_hom_ext
  · rw [Category.assoc,Category.assoc,p,entry_down,← Category.assoc (within L i),
      ← Category.assoc (ofRing σ),q,Category.assoc]
  rw [Category.assoc,comap_comp]
  exact h.comap _

end
end EPI.Incidence.Coble.TwoWeights.Applications
