import EPI.SeamRadialChartResult

/-! Coefficient change on projective space and its inverse images of all coordinate opens. -/
namespace EPI.Incidence.Coble.PlaneBase
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open TauCeti.MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
open EPI.Incidence.Coble.ProjCoordinates
open EPI.Incidence.Coble.Copies (SpecOf)
variable {R S : Type u} [CommRing R] [CommRing S] {n : ℕ}
variable {i k : Fin (n+1)}
variable (σ : R →+* S)
def coeff (n : ℕ) : graded R n →+*ᵍ graded S n :=
  GradedRingHom.mk (MvPolynomial.map σ) fun h =>
    (mem_homogeneousSubmodule _ _).mpr (((mem_homogeneousSubmodule _ _).mp h).map σ)

theorem coeff_X (i : Fin (n+1)) : coeff σ n (X i) = X i := MvPolynomial.map_X _ _

theorem admissible (n : ℕ) : HomogeneousIdeal.irrelevant (graded S n) ≤
    (HomogeneousIdeal.irrelevant (graded R n)).map (coeff σ n) := by
  change (HomogeneousIdeal.irrelevant (homogeneousSubmodule (Fin (n+1)) S)).toIdeal ≤
    Ideal.map (coeff σ n).toRingHom
      (HomogeneousIdeal.irrelevant (homogeneousSubmodule (Fin (n+1)) R)).toIdeal
  rw [irrelevant_eq_span_X,irrelevant_eq_span_X,Ideal.map_span]
  apply Ideal.span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨X i,Set.mem_range_self i,coeff_X σ i⟩

def project (n : ℕ) : space S n ⟶ space R n :=
  Proj.map (coeff σ n) (admissible σ n)

theorem standard (i : Fin (n+1)) :
    project σ n ⁻¹ᵁ (inclusion R i).opensRange = (inclusion S i).opensRange := by
  rw [project,inclusion_range,inclusion_range,Proj.map_preimage_basicOpen,coeff_X]

end
end EPI.Incidence.Coble.PlaneBase
