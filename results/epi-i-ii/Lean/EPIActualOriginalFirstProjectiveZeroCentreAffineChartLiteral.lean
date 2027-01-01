import EPIActualOriginalFirstProjectiveZeroCentreAffineChart

open EPI.ActualOriginalFirstProjectiveZeroCentreAffineChart
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization
open BiranII.OriginalSurfaceAffineZeroMark
open EPI.ActualOriginalFirstProjectiveZeroMarkTransport EPI.ActualNativeProjectiveZeroCentreChart
open EPI.ActualNativeHomogeneousCenterProductOverlap
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w
attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ : Type w} (k : Type (max u w)) [Field k] {Y : Scheme.{max u w}}
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable (e : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k))
variable (he : e ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ k) = π)

theorem literal_actual_original_first_zero_centre_affine_chart_generators [IsClosedImmersion e]
    (I : (pullback π (originalParameterProjection k)).IdealSheafData)
    (F : Set (MvPolynomial σ (Polynomial k))) (b : σ)
    (hF : I.comap (pullback.fst (nativeOriginalFirstProjectiveScalarEmbedding k π e he)
        (nativeZeroCentreCoordinateChart k b)) =
      (Scheme.IdealSheafData.ofIdealTop
        ((Ideal.span ((⇑(nativeCenterChartEval (Polynomial k) b)) '' F)).map
          (Scheme.ΓSpecIso (CommRingCat.of
            (Away (MvPolynomial.homogeneousSubmodule σ (Polynomial k))
              (MvPolynomial.X b : MvPolynomial σ (Polynomial k))))).inv.hom)).comap
        (pullback.snd (nativeOriginalFirstProjectiveScalarEmbedding k π e he)
          (nativeZeroCentreCoordinateChart k b))) :
    IsOpenImmersion (pullback.fst (nativeOriginalFirstProjectiveScalarEmbedding k π e he)
      (nativeZeroCentreCoordinateChart k b)) ∧
    IsClosedImmersion (pullback.snd (nativeOriginalFirstProjectiveScalarEmbedding k π e he)
      (nativeZeroCentreCoordinateChart k b)) ∧
    IsAffine (pullback (nativeOriginalFirstProjectiveScalarEmbedding k π e he)
      (nativeZeroCentreCoordinateChart k b)) ∧
    I.comap (pullback.fst (nativeOriginalFirstProjectiveScalarEmbedding k π e he)
        (nativeZeroCentreCoordinateChart k b)) =
      Scheme.IdealSheafData.ofIdealTop
        (Ideal.span (Set.range (nativeOriginalFirstZeroCentrePulledChartGenerator k π e he F b))) :=
  actual_original_first_zero_centre_affine_chart_generators k π e he I F b hF
