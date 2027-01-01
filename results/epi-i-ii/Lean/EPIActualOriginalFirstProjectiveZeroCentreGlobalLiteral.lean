import EPIActualOriginalFirstProjectiveZeroCentreGlobal

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open EPI.ActualOriginalFirstProjectiveZeroMarkTransport EPI.ActualOriginalFirstProjectiveZeroCentreGlobal
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w v
attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ : Type w} (k : Type (max u w)) [Field k] {Y : Scheme.{max u w}}

theorem literal_actual_original_first_projective_zero_centre_global
    (π : Y ⟶ Spec (CommRingCat.of k))
    (e : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k)) [IsClosedImmersion e]
    (he : e ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ k) = π)
    {ι : Type v} [Finite ι] (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
    (hp : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
    (hd : Function.Injective (fun i => p i (⊥ : PrimeSpectrum k))) :
    (⨅ i, (originalSurfaceZeroRosterMark π p hp i).ker :
      (pullback π (originalParameterProjection k)).IdealSheafData) =
      (⨅ i, (nativeOriginalFirstProjectiveZeroMark k π e he p hp i).ker :
        (Proj (MvPolynomial.homogeneousSubmodule σ (Polynomial k))).IdealSheafData).comap
          (nativeOriginalFirstProjectiveScalarEmbedding k π e he) :=
  (actual_original_first_projective_zero_centre_global k π e he p hp hd _ rfl).2
