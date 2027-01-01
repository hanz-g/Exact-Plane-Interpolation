import EPIActualNativeProjectiveZeroCentreChart
import EPIActualOriginalFirstProjectiveZeroMarkTransport

/-! Pull the actual homogeneous zero-centre equations back to the
original chosen product Y × A¹. The chart is the literal Cartesian
pullback of the standard Proj chart by the same e_A. -/
namespace EPI.ActualOriginalFirstProjectiveZeroCentrePullbackChart
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open EPI.ActualPolynomialProjectiveBaseChange EPI.ActualOriginalFirstProjectiveZeroMarkTransport
open EPI.ActualNativeProjectiveZeroCentreChart EPI.ActualNativeFirstHomogeneousZeroCentre
open EPI.ActualNativeHomogeneousCenterProductOverlap
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w v
attribute [local instance] MvPolynomial.gradedAlgebra

variable {σ : Type w} (k : Type (max u w)) [Field k] {Y : Scheme.{max u w}}
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable (e : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k))
variable (he : e ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ k) = π)
variable {ι : Type v} (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hp : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))

/-- The same original zero mark is cut out after its actual e_A
chart pullback by the fixed homogeneous list belonging to p_i ≫ e. -/
theorem actual_original_first_zero_mark_homogeneous_pullback_chart [IsClosedImmersion e] (i : ι) :
    ∃ (l : σ) (a : σ → k), a l = 1 ∧
      ∀ b : σ,
        (originalSurfaceZeroRosterMark π p hp i).ker.comap
          (pullback.fst (nativeOriginalFirstProjectiveScalarEmbedding k π e he)
            (nativeZeroCentreCoordinateChart k b)) =
        (Scheme.IdealSheafData.ofIdealTop
          ((Ideal.span ((⇑(nativeCenterChartEval (Polynomial k) b)) ''
            nativeFirstZeroCentreForms a l)).map
            (Scheme.ΓSpecIso (CommRingCat.of
              (Away (MvPolynomial.homogeneousSubmodule σ (Polynomial k))
                (MvPolynomial.X b : MvPolynomial σ (Polynomial k))))).inv.hom)).comap
          (pullback.snd (nativeOriginalFirstProjectiveScalarEmbedding k π e he)
            (nativeZeroCentreCoordinateChart k b)) := by
  have hb : (p i ≫ e) ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ k)
      = 𝟙 (Spec (CommRingCat.of k)) := by
    rw [Category.assoc,he,hp i]
  obtain ⟨l,a,ha,hf⟩ :=
    actual_native_projective_zero_centre_chart_ideal k (p i ≫ e) hb
  refine ⟨l,a,ha,?_⟩
  intro b
  rw [actual_original_first_zero_mark_kernel_pullback k π e he p hp i,
    ← Scheme.IdealSheafData.comap_comp,pullback.condition,
    Scheme.IdealSheafData.comap_comp,hf b]

end
end EPI.ActualOriginalFirstProjectiveZeroCentrePullbackChart
