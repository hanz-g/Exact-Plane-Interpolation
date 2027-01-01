import EPIActualOriginalFirstProjectiveZeroCentreRoster

/-! The one fixed homogeneous list cuts out the actual original
centre on each actual e_A-pullback chart, with its actual arrow.
No chart-dependent re-selection of generators or marks. -/
namespace EPI.ActualOriginalFirstProjectiveZeroCentreRosterPullback
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open EPI.ActualOriginalFirstProjectiveZeroMarkTransport EPI.ActualNativeProjectiveZeroCentreChart
open EPI.ActualNativeHomogeneousCenterProductOverlap EPI.ActualOriginalFirstProjectiveZeroCentreRoster
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w v
attribute [local instance] MvPolynomial.gradedAlgebra

variable {σ : Type w}
variable (k : Type (max u w)) [Field k] {Y : Scheme.{max u w}}
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable (e : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k))
variable (he : e ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ k) = π)
variable {ι : Type v} [Fintype ι] (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hp : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))

theorem actual_original_first_homogeneous_centre_pullback_roster [Finite σ] [Nonempty σ] [IsClosedImmersion e]
    (hd : Function.Injective (fun i => p i (⊥ : PrimeSpectrum k)))
    (I : (pullback π (originalParameterProjection k)).IdealSheafData)
    (hI : I = ⨅ i, (originalSurfaceZeroRosterMark π p hp i).ker) :
    ∃ F : Set (MvPolynomial σ (Polynomial k)), F.Finite ∧
      F ⊆ MvPolynomial.homogeneousSubmodule σ (Polynomial k) (Fintype.card ι) ∧
      I = (⨅ i, (nativeOriginalFirstProjectiveZeroMark k π e he p hp i).ker :
        (Proj (MvPolynomial.homogeneousSubmodule σ (Polynomial k))).IdealSheafData).comap
          (nativeOriginalFirstProjectiveScalarEmbedding k π e he) ∧
      (∀ b : σ,
        I.comap (pullback.fst (nativeOriginalFirstProjectiveScalarEmbedding k π e he)
          (nativeZeroCentreCoordinateChart k b)) =
        (Scheme.IdealSheafData.ofIdealTop
          ((Ideal.span ((⇑(nativeCenterChartEval (Polynomial k) b)) '' F)).map
            (Scheme.ΓSpecIso (CommRingCat.of
              (Away (MvPolynomial.homogeneousSubmodule σ (Polynomial k))
                (MvPolynomial.X b : MvPolynomial σ (Polynomial k))))).inv.hom)).comap
          (pullback.snd (nativeOriginalFirstProjectiveScalarEmbedding k π e he)
            (nativeZeroCentreCoordinateChart k b))) ∧
      ∀ b c : σ, IsUnit (nativeCenterOverlapUnit (Polynomial k) b c) ∧
        ∀ h ∈ F,
          nativeCenterOverlapRight (Polynomial k) b c (nativeCenterChartEval (Polynomial k) c h) =
            nativeCenterOverlapLeft (Polynomial k) b c (nativeCenterChartEval (Polynomial k) b h) *
              (nativeCenterOverlapUnit (Polynomial k) b c) ^ Fintype.card ι := by
  obtain ⟨F,hFin,hDeg,hCentre,hCharts,hOverlap⟩ :=
    actual_original_first_projective_zero_centre_roster k π e he p hp hd I hI
  refine ⟨F,hFin,hDeg,hCentre,?_,hOverlap⟩
  intro b
  rw [hCentre, ← Scheme.IdealSheafData.comap_comp, pullback.condition,
    Scheme.IdealSheafData.comap_comp, hCharts b]

end
end EPI.ActualOriginalFirstProjectiveZeroCentreRosterPullback
