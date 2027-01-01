import EPIPaperISexticOriginalCobleDVRSecondGlobalWNativeRestriction
import EPIActualNativeFramedPolynomialCoefficient
import EPIActualAffineChartGlobalCoordinates

/-! Construct the actual chart coefficient map on the original W Hom.
The remaining geometric inputs are an actual nonempty affine chart over
K and its two native line frames. No injectivity or assumed polynomial
carrier is part of the input: they follow from the actual geometry. -/
noncomputable section
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open EPI.ActualSpecGlobalScalar EPI.ActualAffineChartGlobalCoordinates
open EPI.ActualNativeFramedPolynomialCoefficient
open scoped AlgebraicGeometry Polynomial

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K v
private abbrev AW := pullback (originalCobleDVRSecondCentralToGlobal K v) ⋙
  pullback (originalCobleDVRSecondGlobalWToCentral K v)
private abbrev A (t : ℕ) := (AW K v).obj (originalCobleDVRSecondExtendingSource K v t)
private abbrev B (d : ℕ) := (AW K v).obj (originalCobleDVRSecondExtendingTarget K v d (d/6))
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
private abbrev S := (K[X])[X]
private abbrev p := originalCobleSecondWToK K v

/-- Specification of an actual W affine product chart and the frames
of the two genuinely restricted original modules on it. -/
structure OriginalCobleActualWPolynomialFrameChart (d t : ℕ) where
  U : (W K v).Opens
  nonempty : (U : Set (W K v)).Nonempty
  affine : U.toScheme ≅ Spec (CommRingCat.of (S K))
  over_K : affine.inv ≫ (U.ι ≫ p K v) = Spec.map (CommRingCat.ofHom (algebraMap K (S K)))
  sourceFrame : O U.toScheme ≅ (A K v t).restrict U.ι
  targetFrame : O U.toScheme ≅ (B K v d).restrict U.ι

private abbrev kChart (U : (W K v).Opens) :=
  U.ι.appTop.hom.comp (originalActualGlobalFieldScalar K (p K v))

private theorem coefficient_compatibility (d t : ℕ) (C : OriginalCobleActualWPolynomialFrameChart K v d t) :
    (affineChartGlobalCoordinates C.affine).comp (kChart K v C.U) = algebraMap K (S K) :=
  (congrArg (fun f : K →+* Γ(C.U.toScheme,⊤) => (affineChartGlobalCoordinates C.affine).comp f)
    (coefficient_comp_scheme_map C.U.ι (p K v))).trans
    (affineChartGlobalCoordinates_comp_coefficient C.affine (C.U.ι ≫ p K v)
      (algebraMap K (S K)) C.over_K)

private def chartHomToCoefficients (d t : ℕ) (C : OriginalCobleActualWPolynomialFrameChart K v d t) :
    letI := originalCobleActualWOpenNativeHomModule K v d t C.U
    ((A K v t).restrict C.U.ι ⟶ (B K v d).restrict C.U.ι) →ₗ[K] S K :=
  actualFramedCoordinateLinear (kChart K v C.U) (affineChartGlobalCoordinates C.affine)
    (coefficient_compatibility K v d t C) C.sourceFrame C.targetFrame

def originalCobleActualWPolynomialReadback (d t : ℕ) (C : OriginalCobleActualWPolynomialFrameChart K v d t) :
    letI := originalCobleExtensionWHomModule K v d t
    (A K v t ⟶ B K v d) →ₗ[K] S K := by
  let _ := originalCobleExtensionWHomModule K v d t
  let _ := originalCobleActualWOpenNativeHomModule K v d t C.U
  exact (chartHomToCoefficients K v d t C).comp (originalCobleActualWOpenNativeHomRestriction K v d t C.U)

theorem originalCobleActualWPolynomialReadback_apply (d t : ℕ) (C : OriginalCobleActualWPolynomialFrameChart K v d t)
    (a : A K v t ⟶ B K v d) :
    originalCobleActualWPolynomialReadback K v d t C a =
      affineChartGlobalCoordinates C.affine ((O C.U.toScheme).unitHomEquivTop
        (C.sourceFrame.hom ≫ (restrictFunctor C.U.ι).map a ≫ C.targetFrame.inv)) := rfl

theorem originalCobleActualWPolynomialReadback_injective (d t : ℕ)
    (C : OriginalCobleActualWPolynomialFrameChart K v d t) :
    Function.Injective (originalCobleActualWPolynomialReadback K v d t C) :=
  (actualFramedCoordinateLinear_injective (kChart K v C.U) (affineChartGlobalCoordinates C.affine)
    (coefficient_compatibility K v d t C) C.sourceFrame C.targetFrame
    (affineChartGlobalCoordinates_injective C.affine)).comp
      (originalCobleActualWOpenNativeHomRestriction_injective K v d t C.U C.nonempty)

end EPIPaperISexticProj.E0AlgebraicSpecialization
