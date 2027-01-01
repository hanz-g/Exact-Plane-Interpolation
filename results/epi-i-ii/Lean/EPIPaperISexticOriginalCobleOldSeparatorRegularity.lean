import EPIPaperISexticOriginalCobleReesSeparatorContraction

/-! Regularity in the actual separator ring on the real old left chart.
The chart embeds in the original fraction field, and only the genuine
nonzero separator already supplied by the marked cut is inverted. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.ActualPlaneChartZero
open scoped AlgebraicGeometry

universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

theorem originalCobleOldReesSeparator_domain_exception_regular
    (t : actualReesIndex (OriginalCobleOldCoordinateCenter K)) (s : Poly₂ K) (hs : s ≠ 0) :
    let R := OriginalCobleOldReesChartRing K t
    let S := Localization.Away (algebraMap (Poly₂ K) R s)
    IsDomain S ∧ IsRegular (algebraMap R S (originalCobleOldReesChartCoeff K t)) := by
  let J := OriginalCobleOldCoordinateCenter K
  let R := OriginalCobleOldReesChartRing K t
  let φ : Poly₂ K →+* R := algebraMap _ _
  let S := Localization.Away (φ s)
  let α : R →+* S := algebraMap _ _
  let _ : IsDomain R := Function.Injective.isDomain
    (projFieldMap J (FractionRing (Poly₂ K)) t)
    (projFieldMap_injective J (FractionRing (Poly₂ K)) t)
  have hφ : Function.Injective φ := actualReesChart_coeff_injective J t
  have hσ : φ s ≠ 0 := fun h => hs (hφ (h.trans (map_zero φ).symm))
  let _ : IsDomain S := IsLocalization.Away.isDomain S hσ
  have hα : Function.Injective α :=
    IsLocalization.injective S (powers_le_nonZeroDivisors_of_noZeroDivisors hσ)
  have hu : φ t.val ≠ 0 := actualReesChart_generator_ne_zero J t
  refine ⟨inferInstance, IsRegular.of_ne_zero ?_⟩
  change α (φ t.val) ≠ 0
  intro h
  exact hu (hα (h.trans (map_zero α).symm))

end EPIPaperISexticProj.E0AlgebraicSpecialization
