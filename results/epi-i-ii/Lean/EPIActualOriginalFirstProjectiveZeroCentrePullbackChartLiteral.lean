import EPIActualOriginalFirstProjectiveZeroCentrePullbackChart

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open EPI.ActualOriginalFirstProjectiveZeroMarkTransport EPI.ActualNativeProjectiveZeroCentreChart
open EPI.ActualNativeFirstHomogeneousZeroCentre EPI.ActualNativeHomogeneousCenterProductOverlap
open EPI.ActualOriginalFirstProjectiveZeroCentrePullbackChart
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w v
attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ : Type w} (k : Type (max u w)) [Field k] {Y : Scheme.{max u w}}

theorem literal_actual_original_first_zero_mark_homogeneous_pullback_chart
    (π : Y ⟶ Spec (CommRingCat.of k))
    (e : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k)) [IsClosedImmersion e]
    (he : e ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ k) = π)
    {ι : Type v} (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
    (hp : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k))) (i : ι) :
    ∃ (l : σ) (a : σ → k), a l = 1 ∧
      ∀ b : σ,
        (originalSurfaceZeroRosterMark π p hp i).ker.comap
          (pullback.fst (nativeOriginalFirstProjectiveScalarEmbedding k π e he)
            (Proj.awayι (MvPolynomial.homogeneousSubmodule σ (Polynomial k))
              (MvPolynomial.X b) (MvPolynomial.X_mem_homogeneousSubmodule b) Nat.one_pos)) =
        (Scheme.IdealSheafData.ofIdealTop
          ((Ideal.span ((⇑(nativeCenterChartEval (Polynomial k) b)) ''
            nativeFirstZeroCentreForms a l)).map
            (Scheme.ΓSpecIso (CommRingCat.of
              (Away (MvPolynomial.homogeneousSubmodule σ (Polynomial k))
                (MvPolynomial.X b : MvPolynomial σ (Polynomial k))))).inv.hom)).comap
          (pullback.snd (nativeOriginalFirstProjectiveScalarEmbedding k π e he)
            (Proj.awayι (MvPolynomial.homogeneousSubmodule σ (Polynomial k))
              (MvPolynomial.X b) (MvPolynomial.X_mem_homogeneousSubmodule b) Nat.one_pos)) :=
  actual_original_first_zero_mark_homogeneous_pullback_chart k π e he p hp i
