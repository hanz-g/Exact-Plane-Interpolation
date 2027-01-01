import EPIPaperIActualOriginalTenCenterTwoOpenRees

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open EPIPaperI.ActualPlaneChartZero
open EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenRees

noncomputable section
universe u
variable {K : Type u} [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra

theorem literal_actual_Rees_overlap_projection_and_identity_square (a b : Fin 10 → K)
    (I : (originalPlane K).IdealSheafData)
    (hI : I = ⨅ i, (originalPointX₀ (a i) (b i)).ker) :
    let q := BiranII.reesProjToBaseSpec (EPI.MarkedCenter.center (fun i : Fin 10 => (a i, b i)))
    let V : (originalPlane K).Opens := I.support.compl
    let W := parameterization K ⁻¹ᵁ V
    IsIso (morphismRestrict q W) ∧
      IsPullback (morphismRestrict q W) (q ⁻¹ᵁ W).ι W.ι q ∧
      IsPullback (morphismRestrict q W)
        (morphismRestrict q W ≫ morphismRestrict (parameterization K) V)
        (morphismRestrict (parameterization K) V) (𝟙 (Scheme.Opens.toScheme (X := originalPlane K) V)) :=
  ⟨overlapProjection_isIso a b I hI, sourceOverlapLeft_isPullback a b I,
    sourceOverlapRight_isPullback a b I hI⟩

theorem literal_actual_two_overlap_legs_over_original_plane (a b : Fin 10 → K)
    (I : (originalPlane K).IdealSheafData) :
    let q := BiranII.reesProjToBaseSpec (EPI.MarkedCenter.center (fun i : Fin 10 => (a i, b i)))
    let V : (originalPlane K).Opens := I.support.compl
    let W := parameterization K ⁻¹ᵁ V
    (q ⁻¹ᵁ W).ι ≫ (q ≫ parameterization K) =
      (morphismRestrict q W ≫ morphismRestrict (parameterization K) V) ≫
        Scheme.Opens.ι (X := originalPlane K) V :=
  actualSourceOverlap_over_originalPlane a b I
