import EPIPaperIActualOriginalTenCenterAffineUPCenter

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open EPIPaperI.ActualPlaneChartZero
open EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.AffineUPCenter

noncomputable section
universe u
variable {K : Type u} [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra

theorem literal_original_affineUP_center_is_full_ideal_sheaf (a b : Fin 10 → K)
    (I : (originalPlane K).IdealSheafData)
    (hI : I = ⨅ i, (originalPointX₀ (a i) (b i)).ker) :
    I.comap (affineToAway K ≫ Proj.awayι (grade K) (planeX₀ K) (planeX₀_degree K)
        Nat.zero_lt_one) =
      Scheme.IdealSheafData.ofIdealTop ((EPI.MarkedCenter.center (fun i : Fin 10 => (a i, b i))).map
        (Scheme.ΓSpecIso (CommRingCat.of (Poly₂ K))).inv.hom) :=
  originalTen_comap_parameterization_eq_affineUPCenter a b I hI
