import EPIPaperISexticOriginalCobleDVRSecondExtendingHomGenericRank
import EPIProductTwistLaurentBounds
import EPIProductTwistCoefficientBox

/-! The exact specialization of the product coefficient bound to the original W native Hom. The
structure records only the required geometric chart/coefficient comparison, not a dimension
hypothesis. -/
noncomputable section
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules LaurentPolynomial
open EPI.ProductTwistLaurentBounds EPI.ProductTwistCoefficientBox
open scoped AlgebraicGeometry Polynomial

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev A (t : ℕ) := originalCobleDVRSecondExtendingSource K v t
private abbrev B (d : ℕ) := originalCobleDVRSecondExtendingTarget K v d (d/6)
private abbrev AW := pullback (originalCobleDVRSecondCentralToGlobal K v) ⋙
  pullback (originalCobleDVRSecondGlobalWToCentral K v)
private abbrev HW (d t : ℕ) := (AW K v).obj (A K v t) ⟶ (AW K v).obj (B K v d)
private abbrev i := (originalCobleDVRSecondGenericOpen K v).ι
private abbrev G (d t : ℕ) := (A K v t).restrict (i K v) ⟶ (B K v d).restrict (i K v)

/-- The required same-chart data for Paper I §13.3. The degree readback is its h after
substituting t=2q−m; y is inner and z outer. -/
structure OriginalCobleDVRSecondWProductChartReadback (d t h : ℕ) where
  horizontalDegree_readback : (h : ℤ) = 6*(d : ℤ) + 20*(t : ℤ) - 38*((d/6 : ℕ) : ℤ)
  at00 : letI := originalCobleExtensionWHomModule K v d t
    HW K v d t →ₗ[K] (K[X])[X]
  atYInfinity : HW K v d t → (K[X])[X]
  atZInfinity : HW K v d t → (K[X])[X]
  at00_injective : Function.Injective at00
  horizontal_matches : ∀ s : HW K v d t,
    (at00 s).map Polynomial.toLaurent =
      (atYInfinity s).map (inversePolynomialCoordinate K) * Polynomial.C (T (h : ℤ))
  vertical_matches : ∀ s : HW K v d t,
    (at00 s).toLaurent = LaurentPolynomial.invert (atZInfinity s).toLaurent * T ((d/6 : ℕ) : ℤ)

theorem originalCoble_extending_actual_W_finite_and_dimension_bound_of_chart_readback
    (d t h : ℕ) (p : OriginalCobleDVRSecondWProductChartReadback K v d t h) :
    letI := originalCobleExtensionWHomModule K v d t
    FiniteDimensional K (HW K v d t) ∧ Module.finrank K (HW K v d t) ≤ (h+1)*(d/6+1) := by
  let _ := originalCobleExtensionWHomModule K v d t
  exact finite_dim_and_finrank_le_of_injective_chart K h (d/6) p.at00 p.at00_injective
    (fun s _ _ hij => product_twist_coeff_zero_of_outside
      (p.at00 s) (p.atYInfinity s) (p.atZInfinity s) h (d/6)
      (p.horizontal_matches s) (p.vertical_matches s) hij)

theorem originalCoble_extending_generic_Hom_dimension_bound_of_W_product_chart
    (d t h : ℕ) (p : OriginalCobleDVRSecondWProductChartReadback K v d t h) :
    letI := originalCobleExtendingGenericFractionModule K v d (d/6) t
    FiniteDimensional (FractionRing (PowerSeries K)) (G K v d t) ∧
      Module.finrank (FractionRing (PowerSeries K)) (G K v d t) ≤ (h+1)*(d/6+1) := by
  let _ := originalCobleExtendingGenericFractionModule K v d (d/6) t
  let _ := originalCobleExtensionWHomModule K v d t
  have hW := originalCoble_extending_actual_W_finite_and_dimension_bound_of_chart_readback K v d t h p
  have hG := originalCoble_extending_Hom_generic_finrank_le_actual_W K v d t hW.1
  exact ⟨hG.1,hG.2.2.trans hW.2⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
