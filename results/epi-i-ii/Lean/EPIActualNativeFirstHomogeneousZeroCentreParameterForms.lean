import EPIActualNativeFirstHomogeneousZeroCentreScalarForms

namespace EPI.ActualNativeFirstHomogeneousZeroCentre
open AlgebraicGeometry HomogeneousLocalization MvPolynomial
open EPI.ActualNativeHomogeneousCenterProductOverlap
set_option autoImplicit false
noncomputable section
universe u w
attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ : Type w} {k : Type (max u w)} [Field k]
variable (b : σ)

/-- The coefficient map of the actual chart's native graded algebra.
The precise pinned HomogeneousLocalization.algebra instance is supplied
explicitly, rather than relying on synthesis through an Away alias. -/
def nativeFirstZeroCentreParameterChartCoefficientMap :
    Polynomial k →+* Away (MvPolynomial.homogeneousSubmodule σ (Polynomial k))
      (MvPolynomial.X b : MvPolynomial σ (Polynomial k)) :=
  @algebraMap (Polynomial k)
    (Away (MvPolynomial.homogeneousSubmodule σ (Polynomial k))
      (MvPolynomial.X b : MvPolynomial σ (Polynomial k))) _ _
    (HomogeneousLocalization.algebra
      (MvPolynomial.homogeneousSubmodule σ (Polynomial k))
      (Submonoid.powers (MvPolynomial.X b : MvPolynomial σ (Polynomial k))))

/-- The actual parameter τ in that literal coefficient chart. -/
def nativeFirstZeroCentreParameterChartValue :
    Away (MvPolynomial.homogeneousSubmodule σ (Polynomial k))
      (MvPolynomial.X b : MvPolynomial σ (Polynomial k)) :=
  nativeFirstZeroCentreParameterChartCoefficientMap (k := k) b (Polynomial.X : Polynomial k)

theorem native_first_zero_centre_parameter_chart_value :
    nativeCenterChartEval (Polynomial k) b
        (MvPolynomial.C (Polynomial.X : Polynomial k)) =
      nativeFirstZeroCentreParameterChartValue (k := k) b := by
  unfold nativeCenterChartEval nativeFirstZeroCentreParameterChartValue
    nativeFirstZeroCentreParameterChartCoefficientMap
  exact MvPolynomial.aeval_C (TauCeti.MvPolynomial.awayXRatio (R := Polynomial k) b)
    (Polynomial.X : Polynomial k)

private theorem parameter_form_chart_value (j : σ) :
    nativeCenterChartEval (Polynomial k) b
      (MvPolynomial.C (Polynomial.X : Polynomial k) * MvPolynomial.X j) =
      nativeFirstZeroCentreParameterChartValue (k := k) b *
        TauCeti.MvPolynomial.awayXRatio (R := Polynomial k) b j := by
  simp only [nativeCenterChartEval, nativeFirstZeroCentreParameterChartValue,
    nativeFirstZeroCentreParameterChartCoefficientMap, map_mul,
    MvPolynomial.aeval_C, MvPolynomial.aeval_X]

/-- The literal parameter forms τ X_j generate exactly the parameter
ideal on the same actual standard chart, not a merely radical ideal. -/
theorem native_first_zero_centre_parameter_forms_chart :
    (Ideal.span ((⇑(nativeCenterChartEval (Polynomial k) b)) ''
      Set.range (fun j : σ => MvPolynomial.C (Polynomial.X : Polynomial k) * MvPolynomial.X j)) :
      Ideal (Away (MvPolynomial.homogeneousSubmodule σ (Polynomial k)) (MvPolynomial.X b))) =
      Ideal.span {nativeFirstZeroCentreParameterChartValue (k := k) b} := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
    change nativeCenterChartEval (Polynomial k) b
        (MvPolynomial.C (Polynomial.X : Polynomial k) * MvPolynomial.X j) ∈ _
    rw [parameter_form_chart_value]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
  · rw [Ideal.span_singleton_le_iff_mem]
    have h : nativeCenterChartEval (Polynomial k) b
        (MvPolynomial.C (Polynomial.X : Polynomial k) * MvPolynomial.X b) ∈
        Ideal.span ((⇑(nativeCenterChartEval (Polynomial k) b)) ''
          Set.range (fun j : σ => MvPolynomial.C (Polynomial.X : Polynomial k) * MvPolynomial.X j)) :=
      Ideal.subset_span ⟨_,⟨b,rfl⟩,rfl⟩
    rw [parameter_form_chart_value, TauCeti.MvPolynomial.awayXRatio_self] at h
    let A : Type (max u w) := Away (MvPolynomial.homogeneousSubmodule σ (Polynomial k))
      (MvPolynomial.X b : MvPolynomial σ (Polynomial k))
    let τ : A := nativeFirstZeroCentreParameterChartValue (k := k) b
    let J : Ideal A := Ideal.span ((⇑(nativeCenterChartEval (Polynomial k) b)) ''
      Set.range (fun j : σ => MvPolynomial.C (Polynomial.X : Polynomial k) * MvPolynomial.X j))
    change τ * (1 : A) ∈ J at h
    change τ ∈ J
    have he : τ * (1 : A) = τ :=
      @mul_one A (inferInstanceAs (MulOneClass (Away
        (MvPolynomial.homogeneousSubmodule σ (Polynomial k))
        (MvPolynomial.X b : MvPolynomial σ (Polynomial k))))) τ
    exact (congrArg (fun z : A => z ∈ J) he).mp h


end
end EPI.ActualNativeFirstHomogeneousZeroCentre
