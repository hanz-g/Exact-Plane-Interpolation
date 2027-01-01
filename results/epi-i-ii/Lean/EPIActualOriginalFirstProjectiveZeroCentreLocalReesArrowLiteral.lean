import EPIActualOriginalFirstProjectiveZeroCentreLocalReesArrow

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization
open BiranII.OriginalSurfaceAffineZeroMark
open EPI.ActualOriginalFirstProjectiveZeroMarkTransport EPI.ActualNativeProjectiveZeroCentreChart
open EPI.ActualNativeHomogeneousCenterProductOverlap
open EPI.ActualOriginalFirstProjectiveZeroCentreAffineChart
open BiranII.NativeReesHomogeneousCoordinates reesAlgebra
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w
attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ : Type w} (k : Type (max u w)) [Field k] {Y : Scheme.{max u w}}
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable (e : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k))
variable (he : e ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ k) = π)

theorem literal_actual_original_first_zero_centre_local_rees_embedding [IsClosedImmersion e]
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
    IsAffine (nativeOriginalFirstZeroCentrePulledAffineChart k π e he b) ∧
    I.comap (pullback.fst (nativeOriginalFirstProjectiveScalarEmbedding k π e he)
      (nativeZeroCentreCoordinateChart k b)) = Scheme.IdealSheafData.ofIdealTop
        (nativeOriginalFirstZeroCentrePulledChartIdeal k π e he F b) ∧
    IsClosedImmersion (nativeOriginalFirstZeroCentreLocalReesEmbedding k π e he F b) ∧
    nativeOriginalFirstZeroCentreLocalReesEmbedding k π e he F b ≫
      pullback.fst (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule ↥F (Polynomial k)))
        (Spec.map (CommRingCat.ofHom (nativeOriginalFirstZeroCentrePulledChartCoefficientMap k π e he b))) =
      nativeReesProjectiveCoordinates (nativeOriginalFirstZeroCentrePulledChartCoefficientMap k π e he b)
        (nativeOriginalFirstZeroCentrePulledChartIdeal k π e he F b)
        (nativeOriginalFirstZeroCentrePulledChartGenerator k π e he F b)
        (native_original_first_zero_centre_pulled_chart_generator_mem k π e he F b) rfl ∧
    nativeOriginalFirstZeroCentreLocalReesEmbedding k π e he F b ≫
      pullback.snd (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule ↥F (Polynomial k)))
        (Spec.map (CommRingCat.ofHom (nativeOriginalFirstZeroCentrePulledChartCoefficientMap k π e he b))) =
      Proj.toSpecCoeff (reesAlgebra.grade (nativeOriginalFirstZeroCentrePulledChartIdeal k π e he F b)) :=
  actual_original_first_zero_centre_local_rees_embedding k π e he I F b hF
