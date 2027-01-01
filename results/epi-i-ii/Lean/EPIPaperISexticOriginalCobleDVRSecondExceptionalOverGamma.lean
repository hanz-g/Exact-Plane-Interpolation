import EPIPaperISexticOriginalCobleDVRSecondCenterAffineChart
import EPIPaperICobleSecondNativeExceptionalFibre

/-! The actual local second exceptional fibre is over the original
strict Gamma via the very same first-family center chart. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.CobleSecondBlowupChart
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
variable (v : Fin 10 → K × K) (U : (originalCobleDVRFirstGlued K v).affineOpens)

abbrev OriginalCobleDVRSecondExceptionalOnAffine :=
  NativeExceptionalFibre ((originalCobleDVRSecondCenter K v).ideal U)

/-- Local exceptional coefficients map to original Gamma, not merely
to an isomorphic quotient ring with an unidentified center arrow. -/
def originalCobleDVRSecondExceptionalOverGamma :
    OriginalCobleDVRSecondExceptionalOnAffine K v U ⟶ OriginalCobleActualStrictTransform K :=
  nativeExceptionalFibreToCentre ((originalCobleDVRSecondCenter K v).ideal U) ≫
    originalCobleDVRSecondCenterAffineChart K v U

theorem originalCobleDVRSecondExceptionalOverGamma_over_first :
    originalCobleDVRSecondExceptionalOverGamma K v U ≫ originalCobleDVRSecondCenterInclusion K v =
      (nativeExceptionalFibreToProj ((originalCobleDVRSecondCenter K v).ideal U) ≫
        reesProjToBaseSpec ((originalCobleDVRSecondCenter K v).ideal U)) ≫ U.property.fromSpec := by
  let I := (originalCobleDVRSecondCenter K v).ideal U
  let f := nativeExceptionalFibreToCentre I
  let p := nativeExceptionalFibreToProj I
  let c := nativeExceptionalCentreArrow I
  let π := reesProjToBaseSpec I
  let j := originalCobleDVRSecondCenterAffineChart K v U
  let i := originalCobleDVRSecondCenterInclusion K v
  change (f ≫ j) ≫ i = (p ≫ π) ≫ U.property.fromSpec
  calc
    _ = f ≫ (j ≫ i) := Category.assoc _ _ _
    _ = f ≫ (c ≫ U.property.fromSpec) :=
      congrArg (fun k => f ≫ k) (originalCobleDVRSecondCenterAffineChart_over_first K v U)
    _ = (f ≫ c) ≫ U.property.fromSpec := (Category.assoc _ _ _).symm
    _ = _ := congrArg (fun k => k ≫ U.property.fromSpec) (pullback.condition (f := π) (g := c)).symm

theorem originalCobleDVRSecondExceptionalOverGamma_on_chart
    (t : actualReesIndex ((originalCobleDVRSecondCenter K v).ideal U)) :
    nativeExceptionalFibreChart ((originalCobleDVRSecondCenter K v).ideal U) t ≫
      originalCobleDVRSecondExceptionalOverGamma K v U =
    Spec.map (CommRingCat.ofHom
      (nativeExceptionalChartBase ((originalCobleDVRSecondCenter K v).ideal U) t)) ≫
      originalCobleDVRSecondCenterAffineChart K v U := by
  let I := (originalCobleDVRSecondCenter K v).ideal U
  let a := nativeExceptionalFibreChart I t
  let c := nativeExceptionalFibreToCentre I
  let j := originalCobleDVRSecondCenterAffineChart K v U
  change a ≫ (c ≫ j) = _
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (fun k => k ≫ j) (nativeExceptionalFibreChart_centre I t))

end EPIPaperISexticProj.E0AlgebraicSpecialization
