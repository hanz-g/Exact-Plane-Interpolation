import EPIPaperIRulingStrictTest

/-! A local test scheme fits in one chart as soon as its closed point does. In particular the two directions exhaust all exceptional lifts. -/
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

variable {U Y : Scheme.{u}} {J D : U.IdealSheafData}
variable {p : Y ⟶ U} {q : Y ⟶ SpecOf (Plane K)}
variable {r : Roof J (baseCentre S) p q} {C : Charts S}
variable {w : SpecOf A ⟶ Y} {P : SpecOf A ⟶ J.blowup}

theorem local_range [IsLocalRing A] (u : SpecOf A ⟶ U) (f : Y ⟶ U) [IsOpenImmersion f]
    (h : u (IsLocalRing.closedPoint A) ∈ Set.range f) :
    Set.range u ⊆ Set.range f := by
  rintro _ ⟨x,rfl⟩
  exact (IsLocalRing.specializes_closedPoint x).mem_open (u ⁻¹ᵁ f.opensRange).isOpen h

theorem read_of (r : Roof J (baseCentre S) p q) (C : Charts S)
    {F : SpecOf A ⟶ Rees (baseCentre S)} (l : Through r w P F) (b : w ≫ q = ofRing ρ)
    (i : Face) (s : Set.range F ⊆ Set.range (C i).patch) : ∃ x, Read r C w ρ P i x := by
  obtain ⟨φ,g⟩ := reverse (IsOpenImmersion.lift (C i).patch F s)
  have u : ofRing φ ≫ (C i).patch = F := by rw [g,IsOpenImmersion.lift_fac]
  refine ⟨_,φ,?_,rfl,by rw [u];exact l⟩
  refine faithful (A:=Plane K) (B:=A) ?_
  have v : (C i).patch ≫ contract (baseCentre S) = ofRing (onSurface S i) :=
    (C i).patch_over
  rw [← compose,← v,← Category.assoc,u,l.over.2,b]

theorem covers_lifts [IsLocalRing A] (r : Roof J (baseCentre S) p q) (C : Charts S)
    (b : w ≫ q = ofRing ρ) (h : P ≫ J.blowupToBase = w ≫ p) :
    ∃ i x, Read r C w ρ P i x := by
  obtain ⟨F,l⟩ := to_affine r h
  have v : F (IsLocalRing.closedPoint A) ∈
      (C .old).patch.opensRange ⊔ (C .bridge).patch.opensRange := by
    rw [(ModifiedChart.covers _ _).2]
    trivial
  rcases v with v|v
  · exact ⟨_,read_of r C l b .old (local_range F _ v)⟩
  exact ⟨_,read_of r C l b .bridge (local_range F _ v)⟩

end
end EPI.Incidence.Coble.RulingPoint
