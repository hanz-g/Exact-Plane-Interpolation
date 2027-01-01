import EPI.SeamProjCanonical
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-! The split projection is finite and étale, proven on the equation cover and the component cover. -/
namespace EPI.Incidence.Coble.ProperBridge
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open scoped AlgebraicGeometry
universe u
open EPI.Incidence.Coble.LineScheme
open EPI.Incidence.Coble.Copies
variable {X Y Z : Scheme.{u}} {n : ℕ}
variable {J : Type u} {p : J → Copies.Patch n Z}
variable (h : Copies.Covers p)
theorem finite_piece (j : J) : IsFinite (Copies.projectionOf (p j)) := by
  unfold projectionOf Copies.projection
  rw [IsFinite.SpecMap_iff]
  apply RingHom.finite_algebraMap.mpr
  exact Module.Finite.of_surjective (p j).splitAlg.symm.toLinearMap (p j).splitAlg.symm.surjective

def base_cover : Z.OpenCover.{u} :=
  Scheme.Cover.mkOfCovers J (fun j => SpecOf (p j).A) (fun j => (p j).toBase) h
    (fun j => (p j).op)

set_option backward.isDefEq.respectTransparency false in
theorem finite_route : IsFinite (route h) := by
  apply IsZariskiLocalAtTarget.of_openCover (P:=@IsFinite) (base_cover h)
  intro j
  change IsFinite (pullback.snd (route h) ((p j).toBase))
  rw [← (fiber_square h j).flip.isoPullback_inv_snd]
  have := finite_piece (p:=p) j
  infer_instance

def sections : (glued h).OpenCover :=
  Scheme.Cover.mkOfCovers (Fin n) (fun _ => Z) (copy h) (copy_cover h)
    (fun j => copy_open h j)

set_option backward.isDefEq.respectTransparency false in
theorem etale_route : Etale (route h) := by
  apply IsZariskiLocalAtSource.of_openCover (P:=@Etale) (sections h)
  intro i
  change Etale (copy h i ≫ route h)
  rw [copy_route]
  infer_instance

end
end EPI.Incidence.Coble.ProperBridge
