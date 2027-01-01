import EPIPaperISexticOriginalCobleOppositeInversePolynomialLinearMap
import EPIPaperISexticOriginalCobleOppositeSignedInversePolynomial
import EPIProductTwistCoefficientBoxDegree

/-! Original (13.5) gives a genuine K-linear injection from the
old weighted polynomial space into the opposite one, at the exact
arithmetic degree and weight relations. This is a rank bound on the
two literal spaces, not merely a pointwise construction or count. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj EPI.CobleWeightedPolynomialSubspace EPI.ProductTwistCoefficientBox
open EPIPaperI.CobleWBranchSeries
open scoped Polynomial
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev a := originalCobleEulerAllBranchParameter K
theorem original_Coble_actual_inverse_lands_in_opposite_constraint_space
    (h q p t : ℕ) (u₀ : ℤ) (ht : (t : ℤ)=2*(h : ℤ)-u₀) (hN : p+20*t=q+20*h)
    (f : OriginalCobleOldWeightedPolynomialSpace K h q t) :
    ∃ g : OriginalCobleOppositeWeightedPolynomialSpace K h p u₀,
      originalCobleWPolynomialBinaryForm K g.val h p =
        (originalCobleOppositeFractionTransform K h u₀).symm
          (originalCobleWPolynomialBinaryForm K f.val h q) := by
  obtain ⟨hF,hCoe⟩ := (mem_coefficientBox_iff_degree_bounds K h q f.val).mp f.property.1
  obtain ⟨G,hG,hGdeg,hForm,hOpp⟩ :=
    original_Coble_actual_signed_inverse_polynomial_with_opposite_weight K f.val h q p t u₀
      ht hN hF hCoe f.property.2
  have hBox : G ∈ coefficientBox K h p :=
    (mem_coefficientBox_iff_degree_bounds K h p G).mpr ⟨hG,hGdeg⟩
  exact ⟨⟨G,⟨hBox,hOpp⟩⟩,hForm⟩

def originalCobleActualInverseWeightedSpaceLinear
    (h q p t : ℕ) (u₀ : ℤ) (ht : (t : ℤ)=2*(h : ℤ)-u₀) (hN : p+20*t=q+20*h) :
    OriginalCobleOldWeightedPolynomialSpace K h q t →ₗ[K]
      OriginalCobleOppositeWeightedPolynomialSpace K h p u₀ :=
  originalCobleActualOppositeInversePolynomialLinearMap K h q p t u₀
    (original_Coble_actual_inverse_lands_in_opposite_constraint_space K h q p t u₀ ht hN)

theorem original_Coble_old_weighted_finrank_le_opposite_weighted_finrank
    (h q p t : ℕ) (u₀ : ℤ) (ht : (t : ℤ)=2*(h : ℤ)-u₀) (hN : p+20*t=q+20*h) :
    Module.finrank K (OriginalCobleOldWeightedPolynomialSpace K h q t) ≤
      Module.finrank K (OriginalCobleOppositeWeightedPolynomialSpace K h p u₀) := by
  let _ : FiniteDimensional K (OriginalCobleOppositeWeightedPolynomialSpace K h p u₀) :=
    weightedPolynomialSubspace_finite K (fun i : ActualE0BranchIndex => -a K i) h p u₀.toNat
  exact LinearMap.finrank_le_finrank_of_injective
    (f := originalCobleActualInverseWeightedSpaceLinear K h q p t u₀ ht hN)
    (original_Coble_actual_opposite_inverse_polynomial_linear_injective K h q p t u₀
      (original_Coble_actual_inverse_lands_in_opposite_constraint_space K h q p t u₀ ht hN))

end EPIPaperISexticProj.E0AlgebraicSpecialization
