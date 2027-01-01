import EPIPaperIActualOriginalTenCenterProjectiveSupportCover

/-! The three *actual* base opens for finite-center projective descent.
The X₀ arm uses its original affine coordinate presentation as an open
immersion, so its overlap with the center complement is a genuine restriction,
not an assumed identification of two abstract affine models. -/
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

namespace EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenBase

open EPIPaperI.ActualPlaneChartZero
open EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.ProjectiveSupportCover

noncomputable section
universe u
variable {K : Type u} [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra

theorem originalX₀CoverParameterization_openImmersion :
    IsOpenImmersion (parameterization K) := by
  rw [parameterization_eq_inv_comp_ι]
  infer_instance

attribute [local instance] originalX₀CoverParameterization_openImmersion

abbrev centerComplement (I : (originalPlane K).IdealSheafData) := I.support.compl

/-- The true intersection with the center complement, expressed on the
original polynomial affine presentation of D₊(X₀). -/
abbrev baseOverlap (I : (originalPlane K).IdealSheafData) : (affinePlane K).Opens :=
  parameterization K ⁻¹ᵁ centerComplement I

abbrev baseOverlapLeft (I : (originalPlane K).IdealSheafData) :=
  (baseOverlap I).ι

abbrev baseOverlapRight (I : (originalPlane K).IdealSheafData) :=
  morphismRestrict (parameterization K) (centerComplement I)

theorem originalX₀CoverParameterization_range :
    (parameterization K).opensRange = originalOpen K := by
  let e := (originalX₀ChartIso K).inv
  let j := (originalOpen K).ι
  let _ : IsIso e := (originalX₀ChartIso K).isIso_inv
  have hI : (e ≫ j).opensRange = originalOpen K :=
    (Scheme.Hom.opensRange_comp_of_isIso e j).trans (originalOpen K).opensRange_ι
  apply TopologicalSpace.Opens.ext
  exact (congrArg (fun f : affinePlane K ⟶ originalPlane K => Set.range f)
    (parameterization_eq_inv_comp_ι K)).trans
    (congrArg (fun O : (originalPlane K).Opens => (O : Set (originalPlane K))) hI)

theorem baseOverlap_isPullback (I : (originalPlane K).IdealSheafData) :
    IsPullback (baseOverlapRight I) (baseOverlapLeft I) (Scheme.Opens.ι (X := originalPlane K) (centerComplement I))
      (parameterization K) :=
  isPullback_morphismRestrict (parameterization K) (centerComplement I)

theorem baseOverlapToPlane_range (I : (originalPlane K).IdealSheafData) :
    (baseOverlapLeft I ≫ parameterization K).opensRange =
      originalOpen K ⊓ centerComplement I := by
  rw [Scheme.Hom.opensRange_comp, (baseOverlap I).opensRange_ι]
  exact ((parameterization K).image_preimage_eq_opensRange_inf (centerComplement I)).trans
    (congrArg (fun O : (originalPlane K).Opens => O ⊓ centerComplement I)
      (originalX₀CoverParameterization_range (K := K)))

theorem originalTwoBaseArms_cover (a b : Fin 10 → K)
    (I : (originalPlane K).IdealSheafData)
    (hI : I = ⨅ i, (originalPointX₀ (a i) (b i)).ker) :
    (parameterization K).opensRange ⊔ (Scheme.Opens.ι (X := originalPlane K) (centerComplement I)).opensRange = ⊤ := by
  rw [originalX₀CoverParameterization_range, Scheme.Opens.opensRange_ι (X := originalPlane K) (centerComplement I)]
  exact originalTen_X₀_sup_centerComplement a b I hI

end
end EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenBase
