import EPIPaperIRulingLift

/-! Read a normalized exceptional coordinate on the actual modification, functorially in the test ring. -/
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

def Read (r : Roof J (baseCentre S) p q) (C : Charts S)
    (w : SpecOf A ⟶ Y) (ρ : Plane K →+* A) (P : SpecOf A ⟶ J.blowup)
    (i : Face) (x : A) : Prop :=
  ∃ φ : Surface i S →+* A, φ.comp (onSurface S i) = ρ ∧ φ (onFace i S X) = x ∧
    Through r w P (ofRing φ ≫ (C i).patch)

variable {Q : SpecOf A ⟶ J.blowup} {j : Face}

theorem Read.compare (a : Entire S) (u : Read r C w ρ P i x) (v : Read r C w ρ Q j y) :
    P = Q ↔ leftCoord i x * rightCoord j y = rightCoord i x * leftCoord j y := by
  obtain ⟨φ,g,rfl,h⟩ := u
  obtain ⟨ψ,b,rfl,k⟩ := v
  exact (h.iff k).trans (projective a C (g.trans b.symm))

theorem Read.change (u : Read r C w ρ P i x) (σ : A →+* B) :
    Read r C (ofRing σ ≫ w) (σ.comp ρ) (ofRing σ ≫ P) i (σ x) := by
  obtain ⟨φ,rfl,rfl,h⟩ := u
  refine ⟨σ.comp φ,rfl,rfl,?_⟩
  rw [← compose,Category.assoc]
  exact h.change σ

theorem Read.base (u : Read r C w ρ P i x) :
    P ≫ J.blowupToBase = w ≫ p ∧ w ≫ q = ofRing ρ := by
  obtain ⟨φ,rfl,_,h⟩ := u
  refine ⟨h.over.1,h.over.2.symm.trans ?_⟩
  have l : (C i).patch ≫ contract (baseCentre S) = ofRing (onSurface S i) := (C i).patch_over
  rw [Category.assoc,l,compose]

theorem realize (r : Roof J (baseCentre S) p q) (C : Charts S)
    (b : w ≫ q = ofRing ρ) (u : ρ S.base = 0) (v : ρ (stepOnPlane K) = 0)
    (i : Face) (x : A) : ∃ P, Read r C w ρ P i x := by
  let l := Polynomial.eval₂RingHom ρ x
  have g : baseMap l = ρ := RingHom.ext fun _ => Polynomial.eval₂_C _ _
  have y : l X = x := Polynomial.eval₂_X _ _
  have k : l (space i S) = 0 := by
    rw [Reconstruct.equation,g]
    cases i <;> simp only [SeamFlat.scale,other,u,v,zero_mul]
  obtain ⟨φ,e,_⟩ := hypersurface_lift k
  have j : φ.comp (onSurface S i) = ρ := (congrArg baseMap e).trans g
  have h : (C i).patch ≫ contract (baseCentre S) = ofRing (onSurface S i) := (C i).patch_over
  obtain ⟨P,t⟩ := to_global (F:=ofRing φ ≫ (C i).patch) (w:=w) r
    (by rw [Category.assoc,h,compose,j,b])
  exact ⟨P,φ,j,(DFunLike.congr_fun e X).trans y,t⟩

end
end EPI.Incidence.Coble.RulingPoint
