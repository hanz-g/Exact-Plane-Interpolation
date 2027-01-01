import EPIPaperIModifiedCancellation

/-! Total transformed polynomial, exceptional ideal and the kernel of the quotient map viewed on the same affine scheme. -/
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

abbrev faceMap (S : Expansion K m) (i : Face) : SpecOf (Surface i S) ⟶ SpecOf (Plane K) :=
  PlaneBase.ofRing (onSurface S i)

abbrev slice (S : Expansion K m) (i : Face) : SpecOf (Curve S i) ⟶ SpecOf (Surface i S) :=
  PlaneBase.ofRing (cut S i)

theorem factor_face (S : Expansion K m) (i : Face) :
    (principal (whole S)).comap (faceMap S i) = principal (rad S i ^ m * eqn S i) := by
  rw [faceMap,PlaneBase.ofRing,Hypersurface.pull]
  exact congrArg (principal (R:=Surface i S)) (surface_factor S i)

theorem write_kernel {B : Type u} [CommRing B] (p : A →+* B) (a : A)
    (h : ∀ x, p x = 0 ↔ a ∣ x) : p.ker = Ideal.span {a} := by
  ext z
  rw [RingHom.mem_ker,Ideal.mem_span_singleton]
  exact h z

theorem closed_face (a : Entire S) (i : Face) : (slice S i).ker = principal (eqn S i) := by
  have e : (cut S i).ker = Ideal.span {eqn S i} :=
    write_kernel (A:=Surface i S) (B:=Curve S i) (cut S i) (eqn S i) (fun z => cut_zero a.base i z)
  rw [slice,PlaneBase.ofRing,Scheme.Hom.ker_Spec_map,principal,← e]
  rfl

instance slice_closed (S : Expansion K m) (i : Face) : IsClosedImmersion (slice S i) :=
  closed S i

end
end EPI.Incidence.Coble.ModifiedChart
