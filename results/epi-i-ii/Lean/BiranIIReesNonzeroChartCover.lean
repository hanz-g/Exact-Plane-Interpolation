import TauCeti.RingTheory.ReesAlgebra.Grading
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-! Nonzero-chart indexing does not remove any points of Proj. -/
namespace BiranII
open AlgebraicGeometry
noncomputable section
universe u
variable {A : Type u} [CommRing A] (I : Ideal A)

theorem nonzero_ideal_elements_span :
    Ideal.span (Set.range (fun t : {a : A // a ∈ I ∧ a ≠ 0} => t.val)) = I := by
  refine le_antisymm (Ideal.span_le.mpr ?_) ?_
  · rintro _ ⟨t, rfl⟩
    exact t.property.1
  · intro a ha
    by_cases h : a = 0
    · simp [h]
    · exact Ideal.subset_span ⟨⟨a, ha, h⟩, rfl⟩

theorem nonzero_rees_charts_cover :
    ⨆ t : {a : A // a ∈ I ∧ a ≠ 0},
      Proj.basicOpen (reesAlgebra.grade I) (reesAlgebra.monomialDegreeOne t.property.1) = ⊤ := by
  apply Proj.iSup_basicOpen_eq_top
  exact (reesAlgebra.irrelevant_eq_span_monomialDegreeOne (nonzero_ideal_elements_span I)).le

end
end BiranII
