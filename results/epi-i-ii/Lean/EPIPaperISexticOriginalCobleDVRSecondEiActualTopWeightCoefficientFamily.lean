import EPIPaperISexticOriginalCobleDVRSecondEiWeightedOrderEveryChartActualCubic

/-! The top symbol coefficients on every genuine local chart of the
original labelled E_i exist for the same actual extending morphism.
Their existence is not an additional hypothesis on the coefficients,
since lower order has already been proved with the same cubic. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Scheme.Modules
open EPIPaperI.CobleWeightedCartierLift EPIPaperI.CobleWeightedAssociatedGradedIndependence
open EPIPaperI.CobleWeightedActualCoefficientClasses
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := OriginalCobleDVRSecondGlobalRees K v
private abbrev A (t : ℕ) := originalCobleDVRSecondExtendingSource K v t
private abbrev B (d q : ℕ) := originalCobleDVRSecondExtendingTarget K v d q
private abbrev C (i : Fin 10) (d q t : ℕ) := OriginalCobleActualEiWeightedFramedChart K v i d q t

theorem exists_original_coble_actual_top_weight_coefficient_family
    (i : Fin 10) (d q varpi t : ℕ) (hd : d=varpi+6*q)
    (m : A K v t ⟶ B K v d q) {ι : Type u} (R : ι → C K v i d q t) :
    ∃ b : ∀ j, ℕ → Γ(Y K v,(R j).chart.A.val), ∀ j,
      originalCobleActualEiWeightedLocalCoefficient K v i d q t m (R j) -
        homogeneousWeightLift (R j).chart.radius (R j).chart.oldEquation t (b j) ∈
          weightIdeal (R j).chart.radius (R j).chart.oldEquation (t+1) := by
  classical
  have hc (j : ι) :
      ∃ b : ℕ → Γ(Y K v,(R j).chart.A.val),
        originalCobleActualEiWeightedLocalCoefficient K v i d q t m (R j) -
          homogeneousWeightLift (R j).chart.radius (R j).chart.oldEquation t b ∈
            weightIdeal (R j).chart.radius (R j).chart.oldEquation (t+1) := by
    let s := R j
    let a := originalCobleActualEiWeightedLocalCoefficient K v i d q t m s
    have hW := original_coble_actual_extending_weighted_order_on_every_chart_with_its_own_cubic K v i d q varpi t hd m s
    obtain ⟨_,⟨b,hb,_⟩,_⟩ := actual_weighted_native_coefficients_exist_unique
      s.chart.radius s.chart.oldEquation s.chart.old_regular.left s.chart.radius_mod_old_regular t a hW
    exact ⟨b,hb⟩
  choose b hb using hc
  exact ⟨b,hb⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
