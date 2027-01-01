import EPIPaperICobleStandardBinaryProjAtlas
import EPIPaperICobleStandardBinaryProjDehom
import TauCeti.RingTheory.MvPolynomial.HomogeneousLocalization

/-! True standard binary chart preimage of an arbitrary degree-one linear
form. All coefficients are in the actual quotient coefficient ring. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart
open AlgebraicGeometry HomogeneousLocalization
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (D : Type u) [CommRing D]
private abbrev G := MvPolynomial.homogeneousSubmodule (Fin 2) D
private abbrev X (i : Fin 2) : MvPolynomial (Fin 2) D := MvPolynomial.X i
private abbrev L (i j : Fin 2) (a b : D) :=
  MvPolynomial.C a*X D j+MvPolynomial.C b*X D i
private theorem hX (i : Fin 2) : X D i ∈ G D 1 :=
  (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X D i)
private theorem hL (i j : Fin 2) (a b : D) : (L D i j a b).IsHomogeneous 1 :=
  (MvPolynomial.isHomogeneous_C_mul_X a j).add (MvPolynomial.isHomogeneous_C_mul_X b i)

theorem actual_standard_binary_linear_form_chart_preimage
    (i j : Fin 2) (a b : D) :
    standardBinaryChartArrow D i ⁻¹ᵁ Proj.basicOpen (G D) (L D i j a b) =
      PrimeSpectrum.basicOpen
        (algebraMap D (standardBinaryChartRing D i) a *
          TauCeti.MvPolynomial.awayXRatio (R := D) i j +
          algebraMap D (standardBinaryChartRing D i) b) := by
  let l := L D i j a b
  let hl : l ∈ G D 1 := (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (hL D i j a b)
  let z := algebraMap D (standardBinaryChartRing D i) a *
    TauCeti.MvPolynomial.awayXRatio (R := D) i j +
      algebraMap D (standardBinaryChartRing D i) b
  have hfrac : Away.mk (G D) (hX D i) 1 l
      (by simpa only [one_nsmul] using hl) = z := by
    refine ((hL D i j a b).aeval_awayXRatio i).symm.trans ?_
    simp only [L, X, z, map_add, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      TauCeti.MvPolynomial.awayXRatio_self, mul_one]
  have he : Away.isLocalizationElem (hX D i) hl = z := by
    simpa only [Away.isLocalizationElem, pow_one] using hfrac
  exact (Proj.awayι_preimage_basicOpen (G D) (hX D i) Nat.one_pos hl Nat.one_pos).trans
    (congrArg PrimeSpectrum.basicOpen he)
end EPIPaperI.CobleSecondBlowupChart
