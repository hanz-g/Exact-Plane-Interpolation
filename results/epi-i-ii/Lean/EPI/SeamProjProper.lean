import EPI.SeamProjIso
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper

/-! Properness over the coefficient ring via the degree-zero algebra and the proper Proj morphism. -/
namespace EPI.Incidence.Coble.ProjCoordinates
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open TauCeti.MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {R S : Type u} [CommRing R] [CommRing S] {n : ℕ}
variable {i k : Fin (n+1)}
abbrev space (R : Type u) [CommRing R] (n : ℕ) := Proj (graded R n)

abbrev ground (R : Type u) [CommRing R] (n : ℕ) : space R n ⟶ Copies.SpecOf R :=
  Proj.toSpecCoeff (graded R n)

theorem degree_zero (R : Type u) [CommRing R] (n : ℕ) :
    Function.Bijective (algebraMap R (graded R n 0)) := by
  constructor
  · intro a b h
    exact MvPolynomial.C_injective (Fin (n+1)) R (congrArg Subtype.val h : (C a : MvPolynomial (Fin (n+1)) R) = C b)
  · rintro ⟨p,h⟩
    change p ∈ homogeneousSubmodule (Fin (n+1)) R 0 at h
    rw [homogeneousSubmodule_zero,Submodule.mem_one] at h
    obtain ⟨a,t⟩ := h
    exact ⟨a,Subtype.ext t⟩

instance proper (R : Type u) [CommRing R] (n : ℕ) : IsProper (ground R n) := by
  let e := RingEquiv.ofBijective _ (degree_zero R n)
  have : IsScalarTower R (graded R n 0) (MvPolynomial (Fin (n+1)) R) :=
    ⟨fun a b c => show (a • b.val) * c = a • (b.val * c) from smul_mul_assoc a b.val c⟩
  have : Algebra.FiniteType (graded R n 0) (MvPolynomial (Fin (n+1)) R) :=
    Algebra.FiniteType.of_restrictScalars_finiteType R _ _
  exact inferInstanceAs (IsProper (Proj.toSpecZero (graded R n) ≫ (Copies.specIso e).hom))

end
end EPI.Incidence.Coble.ProjCoordinates
