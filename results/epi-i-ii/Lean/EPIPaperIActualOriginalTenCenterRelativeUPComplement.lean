import EPIPaperIActualOriginalTenCenterRelativeGlue

/-! Local uniqueness over the genuine center-complement identity arm.
No Cartier condition is needed in this arm and no affine-blowup universal
property is assumed here. -/
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

namespace EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.RelativeUPComplement

open EPIPaperI.ActualPlaneChartZero
open EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0
open TwoOpenBase TwoOpenRelativeGlue

noncomputable section
universe u
variable {K : Type u} [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Every morphism over a supplied arrow to the real center complement is
its composite with the real right-arm inclusion. This is the compatibility
engine on the overlap in the global lifting proof. -/
theorem originalTwoOpen_lift_overComplement_eq (a b : Fin 10 → K)
    (I : (originalPlane K).IdealSheafData)
    (hI : I = ⨅ i, (originalPointX₀ (a i) (b i)).ker)
    {T : Scheme.{u}} (h : T ⟶ (show (originalPlane K).Opens from centerComplement I).toScheme)
    (g : T ⟶ originalTwoOpenGlued a b I hI)
    (hg : g ≫ originalTwoOpenProjection a b I hI = h ≫ (Scheme.Opens.ι (X := originalPlane K) (centerComplement I))) :
    g = h ≫ originalTwoOpenRight a b I hI := by
  let pb := originalTwoOpen_right_cartesian a b I hI
  obtain ⟨l, hl₁, hl₂⟩ := pb.exists_lift h g hg.symm
  have hl : l = h := (Category.comp_id l).symm.trans hl₁
  exact hl₂.symm.trans (congrArg (fun t : T ⟶ (show (originalPlane K).Opens from centerComplement I).toScheme =>
    t ≫ originalTwoOpenRight a b I hI) hl)

theorem originalTwoOpen_lift_overComplement_existsUnique (a b : Fin 10 → K)
    (I : (originalPlane K).IdealSheafData)
    (hI : I = ⨅ i, (originalPointX₀ (a i) (b i)).ker)
    {T : Scheme.{u}} (h : T ⟶ (show (originalPlane K).Opens from centerComplement I).toScheme) :
    ∃! g : T ⟶ originalTwoOpenGlued a b I hI,
      g ≫ originalTwoOpenProjection a b I hI = h ≫ (Scheme.Opens.ι (X := originalPlane K) (centerComplement I)) := by
  let j := originalTwoOpenRight a b I hI
  let pr := originalTwoOpenProjection a b I hI
  let v := Scheme.Opens.ι (X := originalPlane K) (centerComplement I)
  have hj : j ≫ pr = v :=
    (originalTwoOpen_right_cartesian a b I hI).w.symm.trans (Category.id_comp v)
  refine ⟨h ≫ j, ?_, fun g hg => originalTwoOpen_lift_overComplement_eq a b I hI h g hg⟩
  exact (Category.assoc h j pr).trans (congrArg (fun t => h ≫ t) hj)

end
end EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.RelativeUPComplement
