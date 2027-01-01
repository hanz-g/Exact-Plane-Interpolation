import EPIActualNativeReesCoordinateChartSmoothMixed

/-! The true homogeneous Rees chart is smooth of the polynomial relative
dimension over the same coefficient ring. The exact native scalar readback
identifies the ground composition, so the étale comparison is not merely an
unrelated smooth affine model. Applied to the first threefold charts with
σ = Option (Fin 2), and the second centered graph charts with σ = Fin 2. -/
namespace EPI.ActualNativeReesCoordinateChartSmooth
open AlgebraicGeometry CategoryTheory HomogeneousLocalization reesAlgebra
open BiranII.OriginalFirstFixedTensorCoordinateBundle
open BiranII.NativeReesCoordinateTensorNormalized
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_rees_coordinate_chart_smooth_over_ground
    {σ k S : Type u} [Finite σ] [CommRing k] [CommRing S]
    (F : MvPolynomial σ k →+* S) (J : Ideal S)
    (hx : ∀ a : σ, F (MvPolynomial.X a) ∈ J) (a : σ)
    (d : FixedTensorCoordinateChart F
      (algebraMap S (Away (grade J) (monomialDegreeOne (hx a))))
      (TauCeti.coordinateBlowupSubst (R := k) (Set.univ : Set σ) a).toRingHom) :
    SmoothOfRelativeDimension (Nat.card σ)
      (Spec.map (CommRingCat.ofHom
        ((algebraMap S (Away (grade J) (monomialDegreeOne (hx a)))).comp
          (F.comp (MvPolynomial.C : k →+* MvPolynomial σ k))))) :=
  EPI.ActualNativeReesCoordinateChartSmoothMixed.actual_native_rees_coordinate_chart_smooth_over_ground_mixed.{u, u} F J hx a d

end
end EPI.ActualNativeReesCoordinateChartSmooth
