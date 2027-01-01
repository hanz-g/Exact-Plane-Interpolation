import EPIPaperIRulingPoint

/-! Algebraic forms of affine maps useful for comparing projective directions. -/
namespace EPI.Incidence.Coble.RulingPoint
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Coble.Seam EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.SeamFlat EPI.Incidence.Coble.SeamAffine
open EPI.Incidence.Coble.Reconstruct EPI.Incidence.Coble.Overlap
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.ModifiedChart
open EPI.Incidence.Coble.BridgeProduct
open EPI.Incidence.Coble.ProjectiveRows
open EPI.Incidence.Coble.NewtonFrame
open EPI.Incidence.Coble.LabelFrame
open EPI.Incidence.Marked hiding X
open EPIOneMarkedRees
open Polynomial
universe u
variable {K : Type u} [Field K] {m : ℕ} {S : Expansion K m} {i : Face}
variable {A B : Type u} [CommRing A] [CommRing B] {x y z : A}
variable {ρ : Plane K →+* A}

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies
open EPI.Incidence.Coble.BlowCenter (sheaf pull_spec contract Rees)
open Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
open EPI.Incidence.Coble.PlaneBase (ofRing)

variable {L : Type u} [CommRing L]

theorem reverse (g : SpecOf B ⟶ SpecOf A) : ∃ f : A →+* B, ofRing f = g := by
  obtain ⟨p,rfl⟩ := Spec.map_surjective g
  exact ⟨p.hom,rfl⟩

theorem compose (f : A →+* B) (g : B →+* L) :
    ofRing g ≫ ofRing f = ofRing (g.comp f) :=
  (Spec.map_comp (CommRingCat.ofHom f) (CommRingCat.ofHom g)).symm

theorem faithful : Function.Injective (ofRing (R:=A) (S:=B)) := by
  intro f g v
  have b : CommRingCat.ofHom f = CommRingCat.ofHom g := Spec.map_injective v
  exact congrArg (fun p => p.hom) b

theorem from_open {Y : Scheme.{u}} (f : SpecOf A ⟶ Y) (g : SpecOf B ⟶ Y)
    [IsOpenImmersion g] {x : A}
    (s : f ⁻¹ᵁ g.opensRange = (PrimeSpectrum.basicOpen x : (SpecOf A).Opens))
    (p : A →+* L) :
    (∃ q : B →+* L, ofRing p ≫ f = ofRing q ≫ g) ↔ IsUnit (p x) := by
  have w : (ofRing p ≫ f) ⁻¹ᵁ g.opensRange =
      (PrimeSpectrum.basicOpen (p x) : (SpecOf L).Opens) := by
    rw [Scheme.Hom.comp_preimage,s,ofRing,SpecMap_preimage_basicOpen]
    rfl
  have l : Set.range (ofRing p ≫ f) ⊆ Set.range g ↔ IsUnit (p x) := by
    rw [← PrimeSpectrum.basicOpen_eq_top_iff]
    change _ ↔ (PrimeSpectrum.basicOpen (p x) : (SpecOf L).Opens) = ⊤
    rw [← w]
    constructor
    · intro h
      exact top_unique (fun x _ => h ⟨x,rfl⟩)
    intro k
    rintro _ ⟨x,rfl⟩
    have e : x ∈ (ofRing p ≫ f) ⁻¹ᵁ g.opensRange := by rw [k]; trivial
    exact e
  rw [← l]
  constructor
  · rintro ⟨q,u⟩
    rw [u]
    rintro _ ⟨z,rfl⟩
    exact ⟨ofRing q z,rfl⟩
  intro t
  obtain ⟨q,e⟩ := reverse (IsOpenImmersion.lift g (ofRing p ≫ f) t)
  exact ⟨q,by rw [e,IsOpenImmersion.lift_fac]⟩

end
end EPI.Incidence.Coble.RulingPoint
