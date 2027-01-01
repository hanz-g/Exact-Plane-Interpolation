import EPIActualBinaryPolynomialChartRatioCoordinates
import EPIActualNativeProjectedSignedRatioChartSection

/-! Literal projected ordered signed unit on an actual polynomial
chart. Its coordinate is forced by the same affine factorization,
and is not an independently chosen Laurent scalar. -/
noncomputable section
namespace EPI.ActualBinaryPolynomialChartRatioCoordinates
open EPIPaperI.CobleSecondBlowupChart
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
open EPI.ActualSignedProjPulledFrames EPI.ActualAffineChartGlobalCoordinates
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [CommRing K]
private abbrev G := MvPolynomial.homogeneousSubmodule (Fin 2) K
private abbrev Xv (i : Fin 2) : MvPolynomial (Fin 2) K := MvPolynomial.X i
private abbrev D (i : Fin 2) := Proj.basicOpen (G K) (Xv K i)

theorem actual_binary_projected_signed_ratio_coordinate
    {Y : Scheme.{u}} (p : Y ⟶ standardBinaryProj K) (i : Fin 2)
    (T : Y.Opens) (hT : T ≤ p ⁻¹ᵁ (D K i ⊓ D K i.rev))
    {R : Type u} [CommRing R] (e : T.toScheme ≅ Spec (CommRingCat.of R))
    (r : K[X] →+* R)
    (hr : e.inv ≫ (T.ι ≫ p) =
      Spec.map (CommRingCat.ofHom r) ≫ standardBinaryPolynomialChartArrow K i) :
    affineChartGlobalCoordinates e
      (↑(nativeProjectedSignedRatioAtTop (G K) p (standardBinaryVar_mem K i)
        (standardBinaryVar_mem K i.rev) (D K i ⊓ D K i.rev) inf_le_left inf_le_right T hT) :
          Γ(T.toScheme,⊤)) = r Polynomial.X := by
  let x := TauCeti.MvPolynomial.awayXRatio (R := K) i i.rev
  have hx := native_projected_signed_ratio_top_coe_chart_section (G K) p
    (standardBinaryVar_mem K i) (standardBinaryVar_mem K i.rev)
    (D K i ⊓ D K i.rev) inf_le_left inf_le_right T hT
  have hcoord := actual_binary_polynomial_chart_section_coordinate K p i T
    (hT.trans (p.preimage_mono inf_le_left)) e r hr x
  exact (congrArg (affineChartGlobalCoordinates e) hx).trans
    (hcoord.trans (congrArg r (standardBinaryDehom_rev K i)))

end EPI.ActualBinaryPolynomialChartRatioCoordinates
