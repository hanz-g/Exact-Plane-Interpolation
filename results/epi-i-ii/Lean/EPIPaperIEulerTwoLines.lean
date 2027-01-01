import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.EulerCharacteristic
import TauCeti.AlgebraicGeometry.Cohomology.Fiber.EulerCharacteristic
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
import EPIPaperIThicknessGeometric

/-! Match the two models of the projective line via the standard basis. -/
namespace EPI.Incidence.Coble.CurveEuler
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
variable {X Y Z U : Scheme.{u}}
open EPI.Incidence.Coble.TwoBranches
open Scheme.Modules

attribute [local instance] MvPolynomial.gradedAlgebra
open EPI.Incidence.Coble.ProjCoordinates (graded ground)

abbrev Sym (K : Type u) [Field K] :=
  TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)

def toBinary (K : Type u) [Field K] : Sym K →+*ᵍ graded K 1 :=
  GradedRingHom.mk (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun K (Fin 2))).toRingHom (by
    intro i x h
    unfold graded
    rw [← TauCeti.SymmetricAlgebra.map_homogeneousSubmodule_equivMvPolynomial
      K _ (Pi.basisFun K (Fin 2))]
    exact ⟨x,h,rfl⟩)

def ofBinary (K : Type u) [Field K] : graded K 1 →+*ᵍ Sym K :=
  GradedRingHom.mk (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun K (Fin 2))).symm.toRingHom
    (fun h => SymmetricAlgebra.equivMvPolynomial_symm_mem_homogeneousSubmodule _ h)

def standard (K : Type u) [Field K] : Line K ≅ projectiveLine K :=
  let e := SymmetricAlgebra.equivMvPolynomial (Pi.basisFun K (Fin 2))
  Proj.mapIso (toBinary K) (ofBinary K) e.apply_symm_apply e.symm_apply_apply

theorem standard_ground (K : Type u) [Field K] :
    (standard K).hom ≫ projectiveLine K ↘ Spec (.of K) = ground K 1 := by
  dsimp only [standard]
  erw [Proj.mapIso_hom,Proj.over_eq_toSpecCoeff_homogeneousSubmodule]
  apply Proj.map_toSpecCoeff
  intro r
  exact Subtype.ext ((SymmetricAlgebra.equivMvPolynomial (Pi.basisFun K (Fin 2))).commutes r)

end
end EPI.Incidence.Coble.CurveEuler
