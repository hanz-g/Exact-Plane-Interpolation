import EPI.SeamProjOne

/-! The two Proj charts meet on precisely the punctured affine line with the reciprocal coordinate change. -/
namespace EPI.Incidence.Coble.ProjCoordinates
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open TauCeti.MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]
theorem standard_overlap :
    standard K 0 ⁻¹ᵁ (standard K 1).opensRange =
      (LineScheme.pull (LineScheme.inc K)).opensRange := by
  rw [standard_range,standard,Scheme.Hom.comp_preimage,preimage]
  have t : (LineScheme.pull (LineScheme.inc K)).opensRange =
      PrimeSpectrum.basicOpen (Polynomial.X : Polynomial K) :=
    Scheme.Hom.opensRange_localizationAway (R:=CommRingCat.of (Polynomial K)) Polynomial.X
  rw [t]
  ext x
  change single K (coords K (0:Fin 2) 1) ∉ x.asIdeal ↔ _
  rw [single_zero]
  rfl

theorem standard_glue :
    LineScheme.pull (LineScheme.inc K) ≫ standard K 0 =
      LineScheme.pull (LineScheme.opposite K) ≫ standard K 1 := by
  rw [standard,standard,← Category.assoc,← Category.assoc,
    ← LineScheme.pull_comp,← LineScheme.pull_comp]
  apply (proportional 0 ((LineScheme.inc K).comp (single K).toAlgHom) 1
    ((LineScheme.opposite K).comp (single K).toAlgHom)).mpr
  refine ⟨(LineScheme.opposite_unit K).unit,fun j => ?_⟩
  change LineScheme.opposite K (single K (coords K (1:Fin 2) j)) =
    LineScheme.opposite K Polynomial.X * LineScheme.inc K (single K (coords K (0:Fin 2) j))
  fin_cases j
  · change LineScheme.opposite K (single K (coords K (1:Fin 2) 0)) =
      _ * LineScheme.inc K (single K (coords K (0:Fin 2) 0))
    rw [single_one,pivot,map_one,map_one,mul_one]
  · change LineScheme.opposite K (single K (coords K (1:Fin 2) 1)) =
      _ * LineScheme.inc K (single K (coords K (0:Fin 2) 1))
    rw [pivot,map_one,map_one,single_zero,LineScheme.opposite_X,mul_comm,LineScheme.inverse]

end
end EPI.Incidence.Coble.ProjCoordinates
