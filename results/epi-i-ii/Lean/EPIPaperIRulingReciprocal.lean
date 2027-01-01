import EPIPaperIRulingInvert

/-! Compute the change of normal coordinate on the genuine open overlap of the two blowup charts. -/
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

variable {j : Face}

theorem downstairs (f : Square S i) (g : Square S j) {p : Surface i S →+* A}
    {q : Surface j S →+* A} (e : ofRing p ≫ f.patch = ofRing q ≫ g.patch) :
    p.comp (onSurface S i) = q.comp (onSurface S j) := by
  have v := congrArg (fun l => l ≫ contract (baseCentre S)) e
  have w : f.patch ≫ contract (baseCentre S) = ofRing (onSurface S i) := f.patch_over
  have u : g.patch ≫ contract (baseCentre S) = ofRing (onSurface S j) := g.patch_over
  rw [Category.assoc (ofRing p) f.patch,w,Category.assoc (ofRing q) g.patch,u,compose,compose] at v
  exact faithful v

theorem reads (p : Surface i S →+* A) :
    p (rad S i) * p (onFace i S X) = p (onSurface S i (other i S)) := by
  rw [← map_mul]
  exact congrArg p ((Reconstruct.equation _ _ _).mp (onFace_zero i S))

theorem reciprocal (a : Entire S) (f : Square S i) (g : Square S (opposite i))
    {p : Surface i S →+* A} {q : Surface (opposite i) S →+* A}
    (e : ofRing p ≫ f.patch = ofRing q ≫ g.patch) :
    p (onFace i S X) * q (onFace (opposite i) S X) = 1 := by
  refine extend_inverse _ _ (ambient_overlap f g) (on_surface a.base i).1 ?_ p q e
  intro R _ l k h w
  have t := downstairs f g h
  have c (x) : l (onSurface S i x) = k (onSurface S (opposite i) x) := DFunLike.congr_fun t x
  have b : other i S = SeamFlat.scale (opposite i) S := by cases i <;> rfl
  have d : SeamFlat.scale i S = other (opposite i) S := by cases i <;> rfl
  apply w
  change l (rad S i) * _ = l (rad S i) * _
  rw [← mul_assoc,reads,c,b,← rad,reads,mul_one,rad,c,d]

end
end EPI.Incidence.Coble.RulingPoint
