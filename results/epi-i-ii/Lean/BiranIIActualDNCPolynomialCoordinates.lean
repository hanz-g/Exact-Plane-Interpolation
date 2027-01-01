import BiranIIActualDNCPolynomialChartInjective
import Mathlib.Algebra.Algebra.Equiv

/-! Explicit coordinates on the original first Rees chart. The coefficient map
is the original polynomial coefficient map followed by restriction to the chart. -/
namespace BiranII
open AlgebraicGeometry MvPolynomial
noncomputable section
universe u
variable {R : Type u} [CommRing R] [IsDomain R] (τ : R) (hτ : τ ≠ 0)

def firstDNCActualCoordinates : firstDNCPoly R ≃+* firstDNCActualTauChart τ hτ :=
  RingEquiv.ofBijective (firstDNCActualPolyToChart τ hτ)
    ⟨firstDNCActualPolyToChart_injective τ hτ, firstDNCActualPolyToChart_surjective τ hτ⟩

theorem firstDNCActualCoordinates_toRingHom :
    (firstDNCActualCoordinates τ hτ).toRingHom = firstDNCActualPolyToChart τ hτ := rfl

theorem firstDNCActualCoordinates_apply_C (r : R) :
    firstDNCActualCoordinates τ hτ (C r) =
      algebraMap (firstDNCPoly R) (firstDNCActualTauChart τ hτ) (C r) :=
  firstDNCActualPolyToChart_C τ hτ r

theorem firstDNCActualCoordinates_apply_X (i : Fin 2) :
    firstDNCActualCoordinates τ hτ (X i) = firstDNCActualRatio τ hτ i :=
  firstDNCActualPolyToChart_X τ hτ i

abbrev firstDNCActualTauChartBaseAlgebra : Algebra R (firstDNCActualTauChart τ hτ) :=
  ((algebraMap (firstDNCPoly R) (firstDNCActualTauChart τ hτ)).comp C).toAlgebra

omit [IsDomain R] in
theorem firstDNCActualTauChartBaseAlgebra_map :
    @algebraMap R (firstDNCActualTauChart τ hτ) _ _ (firstDNCActualTauChartBaseAlgebra τ hτ) =
      (algebraMap (firstDNCPoly R) (firstDNCActualTauChart τ hτ)).comp C := rfl

def firstDNCActualCoordinateAlgEquiv :
    letI : Algebra R (firstDNCActualTauChart τ hτ) := firstDNCActualTauChartBaseAlgebra τ hτ
    firstDNCPoly R ≃ₐ[R] firstDNCActualTauChart τ hτ := by
  letI : Algebra R (firstDNCActualTauChart τ hτ) := firstDNCActualTauChartBaseAlgebra τ hτ
  refine AlgEquiv.ofCommutes (firstDNCActualCoordinates τ hτ) ?_
  intro r
  change firstDNCActualCoordinates τ hτ (C r) =
    algebraMap (firstDNCPoly R) (firstDNCActualTauChart τ hτ) (C r)
  exact firstDNCActualCoordinates_apply_C τ hτ r

theorem firstDNCActualCoordinateAlgEquiv_toRingEquiv :
    letI : Algebra R (firstDNCActualTauChart τ hτ) := firstDNCActualTauChartBaseAlgebra τ hτ
    (firstDNCActualCoordinateAlgEquiv τ hτ).toRingEquiv = firstDNCActualCoordinates τ hτ := rfl

end
end BiranII
