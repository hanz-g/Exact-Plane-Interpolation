import EPIActualQuotientRepresentativeFinrank
import EPIPaperISexticOriginalCobleOppositeActualWeightedSpaceLinear
import EPIPaperISexticOriginalCobleManuscriptConstraintMatrix

/-! The algebraic half of the original rank comparison. Keep the actual
opposite transform and literal manifold constraint matrix, but abstract
only the domain and the already checked quotient representative map.
The same paired row predicate is required; no native geometry or new
rank computation is introduced here. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj
open EPIPaperI.CobleWBranchSeries EPI.CobleWeightedPolynomialSubspace EPI.ProductTwistCoefficientBox
open scoped Polynomial
set_option autoImplicit false
set_option maxRecDepth 4096
universe u v
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
variable {M : Type v} [AddCommGroup M] [Module K M]

theorem original_Coble_quotient_finrank_le_manuscript_matrix_of_weighted_representatives
    (T : Submodule K M) (q : M ⧸ T →ₗ[K] WChartRing K) (r : M → WChartRing K)
    (hq : Function.Injective q) (hRep : ∀ m : M, q (Submodule.Quotient.mk m) = r m)
    (h qD p t w : ℕ) (u₀ : ℤ)
    (ht : (t : ℤ)=2*(h : ℤ)-u₀) (hN : p+20*t=qD+20*h)
    (hNum : (h : ℤ)+2*(p : ℤ)-20*u₀=6*(w : ℤ))
    (hMember : ∀ m : M, r m ∈ OriginalCobleOldWeightedPolynomialSpace K h qD t)
    (hPair : ∀ (m : M) (f : OriginalCobleOldWeightedPolynomialSpace K h qD t),
      f.val = r m →
      originalCobleOppositeManuscriptPairRowsLinear K h p t w u₀
        (originalCobleActualInverseWeightedSpaceLinear K h qD p t u₀ ht hN f).val = 0) :
    Module.finrank K (M ⧸ T) ≤
      Module.finrank K (LinearMap.ker (originalCobleManuscriptConstraintLinear K h p t w u₀)) := by
  let S := OriginalCobleOldWeightedPolynomialSpace K h qD t
  let I := originalCobleActualInverseWeightedSpaceLinear K h qD p t u₀ ht hN
  have hI : Function.Injective I :=
    original_Coble_actual_opposite_inverse_polynomial_linear_injective K h qD p t u₀
      (original_Coble_actual_inverse_lands_in_opposite_constraint_space K h qD p t u₀ ht hN)
  let D := OriginalCobleOppositeWeightedPolynomialSpace K h p u₀
  let J := D.subtype.comp I
  have hJ : Function.Injective J := Subtype.val_injective.comp hI
  let Q := OriginalCoblePairedOppositeSpace K h p t w u₀
  have hFin : FiniteDimensional K (↥Q) := by
    let hD : FiniteDimensional K (↥D) := weightedPolynomialSubspace_finite K
      (fun i : ActualE0BranchIndex => -originalCobleEulerAllBranchParameter K i) h p u₀.toNat
    let hQD : Q ≤ D := inf_le_left
    let inc : Q →ₗ[K] D := Submodule.inclusion hQD
    have hInc : Function.Injective inc := Submodule.inclusion_injective hQD
    exact @FiniteDimensional.of_injective K (↥Q) _ _ _ (↥D) _ _ inc hInc hD
  let _ := hFin
  have hMem (m : M) (f : S) (hf : f.val=r m) : J f ∈ Q :=
    ⟨(I f).property, LinearMap.mem_ker.mpr (hPair m f hf)⟩
  have hRank := EPI.ActualQuotientPredicateTransfer.quotient_finrank_le_composite_submodule_of_representatives
    T q r hq hRep S hMember J hJ Q hMem
  exact hRank.trans (original_Coble_paired_opposite_finrank_le_manuscript_matrix_nullity K h p t w u₀ hNum)

end EPIPaperISexticProj.E0AlgebraicSpecialization
