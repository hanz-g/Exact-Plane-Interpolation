import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import EPIPaperIActualPlaneChartZeroRingEquiv

/-! The original D₊(X₀) isomorphism to the spectrum of the original affine
polynomial ring, with both Spec legs and the original inclusion visible. -/
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
open scoped AlgebraicGeometry

namespace EPIPaperI.ActualPlaneChartZero.NativeScheme

open EPIPaperI.ActualPlaneChartZero.Equivalence
open EPIPaperI.ActualPlaneChartZero.Reverse

noncomputable section
universe u
variable (K : Type u) [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev planeX₀ : Poly₃ K := MvPolynomial.X (0 : Fin 3)
abbrev originalPlane := Proj (grade K)
abbrev originalOpen : (originalPlane K).Opens := Proj.basicOpen (grade K) (planeX₀ K)
abbrev affinePlane := Spec (CommRingCat.of (Poly₂ K))

theorem planeX₀_degree : planeX₀ K ∈ grade K (1 : ℕ) :=
  (MvPolynomial.mem_homogeneousSubmodule 1 _).2 (MvPolynomial.isHomogeneous_X K 0)

/-- The actual relative spectrum presentation of the original projective chart. -/
def standardPresentation :
    (originalOpen K).toScheme ≅ Spec (CommRingCat.of (chartRing K)) :=
  Proj.basicOpenIsoSpec (grade K) (planeX₀ K) (planeX₀_degree K) Nat.zero_lt_one

/-- The commutative-ring isomorphism lifted from the exact original chart comparison. -/
def coordinateRingIso : CommRingCat.of (chartRing K) ≅ CommRingCat.of (Poly₂ K) :=
  (chartRingEquiv K).toCommRingCatIso

/-- The isomorphism goes from the original open subscheme to Spec K[u,v].
Contravariance uses the inverse of the opposite ring isomorphism. -/
def originalX₀ChartIso : (originalOpen K).toScheme ≅ affinePlane K :=
  standardPresentation K ≪≫ (Scheme.Spec.mapIso (coordinateRingIso K).op).symm

theorem originalX₀ChartIso_hom :
    (originalX₀ChartIso K).hom =
      (standardPresentation K).hom ≫ Spec.map (CommRingCat.ofHom (toChart K)) :=
  rfl

theorem originalX₀ChartIso_inv :
    (originalX₀ChartIso K).inv =
      Spec.map (CommRingCat.ofHom (dehomogenize K)) ≫ (standardPresentation K).inv :=
  rfl

/-- The actual affine-coordinate map into the spectrum of the original degree-zero ring. -/
def affineToAway : affinePlane K ⟶ Spec (CommRingCat.of (chartRing K)) :=
  Spec.map (CommRingCat.ofHom (dehomogenize K))

/-- The actual affine-coordinate map into the original projective plane. -/
def parameterization : affinePlane K ⟶ originalPlane K :=
  affineToAway K ≫ Proj.awayι (grade K) (planeX₀ K) (planeX₀_degree K) Nat.zero_lt_one

theorem parameterization_eq_inv_comp_ι :
    parameterization K = (originalX₀ChartIso K).inv ≫ (originalOpen K).ι := by
  have hAssoc :
      affineToAway K ≫ ((standardPresentation K).inv ≫ (originalOpen K).ι) =
        (affineToAway K ≫ (standardPresentation K).inv) ≫ (originalOpen K).ι :=
    (Category.assoc (affineToAway K) (standardPresentation K).inv (originalOpen K).ι).symm
  exact hAssoc

theorem coordinateRingIso_hom_ratio (i : Fin 2) :
    (coordinateRingIso K).hom.hom (coordinateRatio K i) = MvPolynomial.X i :=
  chartRingEquiv_coordinateRatio K i

theorem coordinateRingIso_inv_X (i : Fin 2) :
    (coordinateRingIso K).inv.hom (MvPolynomial.X i) = coordinateRatio K i :=
  chartRingEquiv_symm_X K i

end
end EPIPaperI.ActualPlaneChartZero.NativeScheme
