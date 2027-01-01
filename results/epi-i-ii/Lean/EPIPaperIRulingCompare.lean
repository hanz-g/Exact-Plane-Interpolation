import EPIPaperIRulingReciprocal

/-! Equality in the ambient modification is exactly equality of the original point and its projective direction. -/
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

theorem surface_ext {p q : Surface i S →+* A}
    (h : p.comp (onSurface S i) = q.comp (onSurface S i))
    (u : p (onFace i S X) = q (onFace i S X)) : p = q := by
  apply Ideal.Quotient.ringHom_ext
  exact Polynomial.ringHom_ext (fun j => DFunLike.congr_fun h j) u

theorem same_face (f : Square S i) {p q : Surface i S →+* A}
    (h : p.comp (onSurface S i) = q.comp (onSurface S i)) :
    ofRing p ≫ f.patch = ofRing q ≫ f.patch ↔ p (onFace i S X) = q (onFace i S X) := by
  rw [cancel_mono]
  exact ⟨fun k => DFunLike.congr_fun (faithful k) _,fun u => congrArg _ (surface_ext h u)⟩

theorem other_face (a : Entire S) (f : Square S i) (g : Square S (opposite i))
    {p : Surface i S →+* A} {q : Surface (opposite i) S →+* A}
    (h : p.comp (onSurface S i) = q.comp (onSurface S (opposite i))) :
    ofRing p ≫ f.patch = ofRing q ≫ g.patch ↔
      p (onFace i S X) * q (onFace (opposite i) S X) = 1 := by
  refine ⟨reciprocal a f g,fun k => ?_⟩
  have u := IsUnit.of_mul_eq_one _ k
  obtain ⟨q',v⟩ := (from_open _ _ (ambient_overlap f g) p).mpr u
  rw [v,same_face g ((downstairs f g v).symm.trans h)]
  exact u.mul_left_cancel ((reciprocal a f g v).trans k.symm)

abbrev Charts (S : Expansion K m) := ∀ i, Square S i

variable {j : Face}
theorem projective (a : Entire S) (C : Charts S)
    {p : Surface i S →+* A} {q : Surface j S →+* A}
    (h : p.comp (onSurface S i) = q.comp (onSurface S j)) :
    ofRing p ≫ (C i).patch = ofRing q ≫ (C j).patch ↔
      leftCoord i (p (onFace i S X)) * rightCoord j (q (onFace j S X)) =
      rightCoord i (p (onFace i S X)) * leftCoord j (q (onFace j S X)) := by
  cases i <;> cases j <;> simp only [leftCoord,rightCoord,one_mul,mul_one]
  · exact (same_face _ h).trans eq_comm
  · exact (other_face a (C .old) (C .bridge) h).trans eq_comm
  · exact other_face a (C .bridge) (C .old) h
  exact same_face _ h

end
end EPI.Incidence.Coble.RulingPoint
