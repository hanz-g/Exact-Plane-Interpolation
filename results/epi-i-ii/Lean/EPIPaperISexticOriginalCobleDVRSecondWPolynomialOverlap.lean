import EPIPaperISexticOriginalCobleDVRSecondGlobalWPolynomialReadback
import EPIActualNativeLaurentChartReadback

/-! Restrict the original W framed polynomial coefficient to the same
actual smaller open, with the literal ring map given by its affine
square. No reparameterization or abstract replacement of W occurs. -/
noncomputable section
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open EPI.ActualAffineChartGlobalCoordinates EPI.ActualNativeLaurentChartReadback
open scoped AlgebraicGeometry Polynomial
universe u

namespace EPIPaperISexticProj.E0AlgebraicSpecialization

attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K v
private abbrev AW := pullback (originalCobleDVRSecondCentralToGlobal K v) ⋙
  pullback (originalCobleDVRSecondGlobalWToCentral K v)
private abbrev A (t : ℕ) := (AW K v).obj (originalCobleDVRSecondExtendingSource K v t)
private abbrev B (d : ℕ) := (AW K v).obj (originalCobleDVRSecondExtendingTarget K v d (d/6))
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem originalCobleActualWPolynomialReadback_of_affine_overlap
    (d t : ℕ) (C : OriginalCobleActualWPolynomialFrameChart K v d t)
    {U : (W K v).Opens} (h : U ≤ C.U) {R : Type u} [CommRing R]
    (e : U.toScheme ≅ Spec (CommRingCat.of R)) (r : (K[X])[X] →+* R)
    (hr : e.inv ≫ (W K v).homOfLE h = Spec.map (CommRingCat.ofHom r) ≫ C.affine.inv)
    (s : A K v t ⟶ B K v d) :
    affineChartGlobalCoordinates e ((O U.toScheme).unitHomEquivTop
      ((nativeDirectSubopenFrame h (A K v t) C.sourceFrame).hom ≫
        (restrictFunctor U.ι).map s ≫ (nativeDirectSubopenFrame h (B K v d) C.targetFrame).inv)) =
      r (originalCobleActualWPolynomialReadback K v d t C s) := by
  let g := (O C.U.toScheme).unitHomEquivTop
    (C.sourceFrame.hom ≫ (restrictFunctor C.U.ι).map s ≫ C.targetFrame.inv)
  have hm := native_direct_subopen_frame_coefficient h s C.sourceFrame C.targetFrame
  have hc := RingHom.congr_fun
    (affineChartGlobalCoordinates_map_of_square ((W K v).homOfLE h) e C.affine r hr) g
  exact (congrArg (affineChartGlobalCoordinates e) hm).trans
    (hc.trans (congrArg r (originalCobleActualWPolynomialReadback_apply K v d t C s).symm))

end EPIPaperISexticProj.E0AlgebraicSpecialization
