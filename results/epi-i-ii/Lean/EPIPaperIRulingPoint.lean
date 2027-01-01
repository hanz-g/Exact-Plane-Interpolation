import EPIPaperIActualIntersection

/-! The full affine coordinate ring of the proper transform represents a normalized pair, including over the exceptional ideal. -/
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

abbrev slope (S : Expansion K m) (i : Face) := sectionMap S i X

theorem chart_ext {p q : Curve S i →+* A} (h : p.comp (Reconstruct.over S i) = q.comp (Reconstruct.over S i))
    (u : p (slope S i) = q (slope S i)) : p = q := by
  apply Ideal.Quotient.ringHom_ext
  exact Polynomial.ringHom_ext (fun j => DFunLike.congr_fun h j) u

theorem of_chart (p : Curve S i →+* A) :
    ModelPoint S (p.comp (Reconstruct.over S i)) (leftCoord i (p (slope S i))) (rightCoord i (p (slope S i))) :=
  (SeamAffine.represents (p.comp (sectionMap S i)) S i).mp
    ⟨p,rfl,fun _ h => Ideal.Quotient.ringHom_ext h⟩

theorem point_iff (S : Expansion K m) (i : Face) (ρ : Plane K →+* A) (z : A) :
    (∃! p : Curve S i →+* A, p.comp (Reconstruct.over S i) = ρ ∧ p (slope S i) = z) ↔
      ModelPoint S ρ (leftCoord i z) (rightCoord i z) := by
  constructor
  · rintro ⟨p,⟨rfl,rfl⟩,_⟩
    exact of_chart p
  intro h
  let l := Polynomial.eval₂RingHom ρ z
  have b : baseMap l = ρ := RingHom.ext fun _ => Polynomial.eval₂_C _ _
  have d : l X = z := Polynomial.eval₂_X _ _
  rw [← b,← d,← SeamAffine.represents] at h
  obtain ⟨p,u,_⟩ := h
  have k : p.comp (Reconstruct.over S i) = ρ := (congrArg baseMap u).trans b
  have w : p (slope S i) = z := (DFunLike.congr_fun u X).trans d
  exact ⟨p,⟨k,w⟩,fun _ q => chart_ext (q.1.trans k.symm) (q.2.trans w.symm)⟩

end
end EPI.Incidence.Coble.RulingPoint
