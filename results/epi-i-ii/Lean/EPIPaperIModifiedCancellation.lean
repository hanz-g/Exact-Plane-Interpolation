import EPIPaperIBlowupOverlap
import EPIPaperIModifiedResult

/-! On each displayed patch the centre becomes a principal ideal and its local generator is regular on the proper transform. -/
namespace EPI.Incidence.Coble.ModifiedChart
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Coble.Seam EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.SeamFlat EPI.Incidence.Coble.SeamAffine
open EPI.Incidence.Coble.Reconstruct EPI.Incidence.Coble.Overlap
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk
open Polynomial
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open TauCeti.AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {m : ℕ} {S : Expansion K m} {i : Face}
variable {A : Type u} [CommRing A] {x y : A} {I : Ideal A}

open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.Saturation
open EPI.Incidence.Coble.Hypersurface
open EPI.Incidence.Coble.BlowCenter (sheaf pull_spec contract Rees)
open Scheme.IdealSheafData
variable {X₀ Y Z : Scheme.{u}}

abbrev rad (S : Expansion K m) (i : Face) := onSurface S i (scale i S)
abbrev eqn (S : Expansion K m) (i : Face) := onFace i S (divisor i S)

theorem cancels (a : Entire S) (i : Face) : Cancels (rad S i) (eqn S i) := by
  intro z t
  rw [← cut_zero a.base i,map_mul] at t
  rw [← cut_zero a.base i]
  apply (on_curve a i).1
  dsimp only
  rw [mul_zero]
  exact t

theorem two_to_one (h : x ∣ y) : Ideal.span {x,y} = Ideal.span {x} := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro z hz
    change z ∈ Ideal.span {x}
    rw [Ideal.mem_span_singleton]
    rcases hz with (rfl | rfl)
    · exact dvd_rfl
    exact h
  apply Ideal.span_mono
  exact Set.singleton_subset_iff.mpr (Set.mem_insert _ _)

theorem centre_on_face (a : Entire S) (i : Face) :
    Ideal.map (onSurface S i) (baseCentre S) = Ideal.span {rad S i} := by
  rw [← turn S i,pairIdeal,Ideal.map_span,Set.image_insert_eq,Set.image_singleton]
  exact two_to_one (A:=Surface i S) (on_surface a.base i).2

theorem centre_principal (a : Entire S) (i : Face) :
    (sheaf (baseCentre S)).comap (PlaneBase.ofRing (onSurface S i)) = principal (rad S i) := by
  rw [PlaneBase.ofRing,pull_spec,centre_on_face a]
  rfl

end
end EPI.Incidence.Coble.ModifiedChart
