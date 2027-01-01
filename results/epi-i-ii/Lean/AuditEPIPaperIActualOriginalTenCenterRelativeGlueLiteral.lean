import EPIPaperIActualOriginalTenCenterRelativeGlue

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPIPaperI.ActualPlaneChartZero
open EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenRelativeGlue

noncomputable section
universe u
variable {K : Type u} [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra

theorem literal_original_relative_glue_three_cartesian_arrows (a b : Fin 10 → K)
    (I : (originalPlane K).IdealSheafData)
    (hI : I = ⨅ i, (originalPointX₀ (a i) (b i)).ker) :
    let q := BiranII.reesProjToBaseSpec (EPI.MarkedCenter.center (fun i : Fin 10 => (a i, b i)))
    let V : (originalPlane K).Opens := I.support.compl
    let W := parameterization K ⁻¹ᵁ V
    let p := originalTwoOpenProjection a b I hI
    IsPullback q (originalTwoOpenLeft a b I hI) (parameterization K) p ∧
    IsPullback (𝟙 (Scheme.Opens.toScheme (X := originalPlane K) V)) (originalTwoOpenRight a b I hI)
      (Scheme.Opens.ι (X := originalPlane K) V) p ∧
    IsPullback (morphismRestrict q W) (originalTwoOpenOverlap a b I hI)
      (W.ι ≫ parameterization K) p :=
  ⟨originalTwoOpen_left_cartesian a b I hI, originalTwoOpen_right_cartesian a b I hI,
    originalTwoOpen_overlap_cartesian a b I hI⟩

theorem literal_original_relative_glue_identifies_actual_common_leg (a b : Fin 10 → K)
    (I : (originalPlane K).IdealSheafData)
    (hI : I = ⨅ i, (originalPointX₀ (a i) (b i)).ker) :
    let q := BiranII.reesProjToBaseSpec (EPI.MarkedCenter.center (fun i : Fin 10 => (a i, b i)))
    let V : (originalPlane K).Opens := I.support.compl
    let W := parameterization K ⁻¹ᵁ V
    ((q ⁻¹ᵁ W).ι ≫ originalTwoOpenLeft a b I hI) =
      (morphismRestrict q W ≫ morphismRestrict (parameterization K) V) ≫
        originalTwoOpenRight a b I hI :=
  (originalTwoOpen_overlap_legs_in_glued a b I hI).1.trans
    (originalTwoOpen_overlap_legs_in_glued a b I hI).2.symm
