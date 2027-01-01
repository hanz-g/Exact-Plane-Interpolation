import EPIPaperITwoAxesRead

/-! Polynomial functions on the two axes glue exactly when their constant terms agree. -/
namespace EPI.Incidence.Coble.TwoBranches
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies
open EPI.Incidence.Marked (FieldOfDefinition)
open Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {n : ℕ}
open MvPolynomial
variable {R : Type u} [CommRing R]

open TauCeti.NodeAlgebra TauCeti

theorem polynomial_glue (x y : Aff K)
    (h : eval (0 : Fin 1 → K) x = eval (0 : Fin 1 → K) y) :
    ∃ z : XY K, restriction K z = (x,y) := by
  rw [← constant,← constant] at h
  obtain ⟨z,g⟩ := (mem_range_branchMap_iff K (toPoly K x,toPoly K y)).mpr h
  refine ⟨z,?_⟩
  change ((toPoly K).symm ((branchMap K z).1),(toPoly K).symm ((branchMap K z).2)) = _
  change branchMap K z = _ at g
  rw [g]
  exact Prod.ext ((toPoly K).symm_apply_apply x) ((toPoly K).symm_apply_apply y)

abbrev closedIdeal (K : Type u) [Field K] : Ideal (XY K) :=
  RingHom.ker (nodeValue K).toRingHom

instance closed_prime (K : Type u) [Field K] : (closedIdeal K).IsPrime :=
  ((nodeValue K).toRingHom.ker_isMaximal_of_surjective fun a =>
    ⟨algebraMap K _ a,(nodeValue K).commutes a⟩).isPrime

end
end EPI.Incidence.Coble.TwoBranches
