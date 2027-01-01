import EPIPaperIActualOriginalTenCenterRelativeUPComplement

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open EPIPaperI.ActualPlaneChartZero
open EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenRelativeGlue
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.RelativeUPComplement

noncomputable section
universe u
variable {K : Type u} [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra

theorem literal_original_glued_fibres_over_complement_has_unique_arrow (a b : Fin 10 → K)
    (I : (originalPlane K).IdealSheafData)
    (hI : I = ⨅ i, (originalPointX₀ (a i) (b i)).ker)
    {T : Scheme.{u}} (h : T ⟶ Scheme.Opens.toScheme (X := originalPlane K) I.support.compl) :
    ∃! g : T ⟶ originalTwoOpenGlued a b I hI,
      g ≫ originalTwoOpenProjection a b I hI =
        h ≫ Scheme.Opens.ι (X := originalPlane K) I.support.compl :=
  originalTwoOpen_lift_overComplement_existsUnique a b I hI h
