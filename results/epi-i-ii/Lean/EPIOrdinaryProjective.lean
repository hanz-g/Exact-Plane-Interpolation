import EPIOrdinarySurfaceGeometry
import EPIPlaneSectionLinear

/-! Projectivity over the same field and structural morphism as H⁰. -/
namespace EPI.Incidence.Coble.CentreCohomology
open AlgebraicGeometry CategoryTheory
open EPI.Incidence.Marked hiding X
open ProjectiveMarks BlowCenter
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra Hartogs.over
universe u
variable {K : Type u} [Field K]

abbrev overPlane (K : Type u) [Field K] :
    (Plane K).Over (Spec (CommRingCat.of K)) := ⟨base K⟩
attribute [local instance] overPlane

theorem projPlane (K : Type u) [Field K] : (Plane K).IsProjectiveOver K := by
  let G := MvPolynomial.homogeneousSubmodule (Fin 3) K
  refine Scheme.isProjectiveOver_proj_of_subset_adjoin K G rfl
    (Set.finite_range (MvPolynomial.X (R := K) (σ := Fin 3))) ?_ ?_
  · rintro _ ⟨j,rfl⟩
    exact MvPolynomial.X_mem_homogeneousSubmodule _
  · intro i _
    rw [MvPolynomial.adjoin_range_X]
    exact Set.subset_univ _

theorem projective (W : Ten → Fin 2 → K) : (Surface W).IsProjectiveOver K := by
  have := projPlane K
  have : (down W).IsOver (Spec (CommRingCat.of K)) := ⟨rfl⟩
  have := proper_down W
  exact (centre W).isProjectiveOver_blowup K

end
end EPI.Incidence.Coble.CentreCohomology
