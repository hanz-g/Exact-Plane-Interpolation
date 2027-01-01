import EPIActualNativeFirstHomogeneousZeroCentreParameterForms

namespace EPI.ActualNativeFirstHomogeneousZeroCentre
open AlgebraicGeometry HomogeneousLocalization MvPolynomial
open EPI.ActualNativeProjectiveNormalizedPointIdeal
open EPI.ActualPolynomialProjectiveBaseChange EPI.ActualNativeHomogeneousCenterProductOverlap
set_option autoImplicit false
noncomputable section
universe u w
attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ : Type w} {k : Type (max u w)} [Field k]
variable (a : σ → k) (l b : σ)
local notation "f" => (nativePolynomialProjectiveScalarGradedMap σ k (Polynomial k))

/-- Exact affine ideal of the fixed homogeneous equations in every
native chart, including both the old point forms and the parameter. -/
theorem actual_native_first_zero_centre_chart_ideal :
    Ideal.span ((⇑(nativeCenterChartEval (Polynomial k) b)) '' nativeFirstZeroCentreForms a l) =
      Ideal.map (nativeFirstZeroCentreScalarChartMap (k := k) b)
        (Ideal.span (Set.range (nativePointLinearFormChart a l b))) ⊔
        Ideal.span {nativeFirstZeroCentreParameterChartValue (k := k) b} := by
  have h : (⇑(nativeCenterChartEval (Polynomial k) b)) ''
      Set.range (fun j => f (nativePointLinearForm a l j)) =
      nativeFirstZeroCentreScalarChartMap (k := k) b ''
        Set.range (nativePointLinearFormChart a l b) := by
    ext x
    constructor
    · rintro ⟨_,⟨j,rfl⟩,rfl⟩
      exact ⟨_,⟨j,rfl⟩,native_first_zero_centre_scalar_point_form_chart a l b j⟩
    · rintro ⟨_,⟨j,rfl⟩,rfl⟩
      exact ⟨_,⟨j,rfl⟩,(native_first_zero_centre_scalar_point_form_chart a l b j).symm⟩
  rw [nativeFirstZeroCentreForms, Set.image_union, Ideal.span_union, h,
    ← Ideal.map_span, native_first_zero_centre_parameter_forms_chart]
/-- At an actual point's nonvanishing chart the affine centre is the
extended field kernel plus the parameter. -/
theorem actual_native_first_zero_centre_chart_field_kernel
    (hl : a l = 1) (hb : a b ≠ 0) :
    Ideal.span ((⇑(nativeCenterChartEval (Polynomial k) b)) '' nativeFirstZeroCentreForms a l) =
      Ideal.map (nativeFirstZeroCentreScalarChartMap (k := k) b)
        (RingHom.ker (nativeNormalizedPointChartFieldRead a b).toRingHom) ⊔
        Ideal.span {nativeFirstZeroCentreParameterChartValue (k := k) b} := by
  rw [actual_native_first_zero_centre_chart_ideal,
    native_normalized_point_chart_linear_ideal_eq_ker a l b hl hb]

/-- Where the original point has no chart, its zero-centre has unit ideal. -/
theorem actual_native_first_zero_centre_chart_unit (hb : a b = 0) :
    Ideal.span ((⇑(nativeCenterChartEval (Polynomial k) b)) '' nativeFirstZeroCentreForms a l) = ⊤ := by
  rw [actual_native_first_zero_centre_chart_ideal,
    native_normalized_point_chart_linear_ideal_of_zero a l b hb, Ideal.map_top, top_sup_eq]


end
end EPI.ActualNativeFirstHomogeneousZeroCentre
