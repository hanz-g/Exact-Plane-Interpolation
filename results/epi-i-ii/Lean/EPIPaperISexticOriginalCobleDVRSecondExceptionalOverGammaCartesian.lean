import EPIPaperISexticOriginalCobleDVRSecondExceptionalOverGamma

/-! On every actual affine chart of the first Coble DVR family, the
second exceptional pullback is exactly the inverse image of original
Gamma under that chart's native Rees projection to the first family.
This is a Cartesian comparison, not only commutativity and not a
claim that the second Rees schemes on different opens have been glued. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
variable (v : Fin 10 → K × K) (U : (originalCobleDVRFirstGlued K v).affineOpens)

theorem originalCobleDVRSecondExceptionalOverGamma_cartesian :
    IsPullback
      (nativeExceptionalFibreToProj ((originalCobleDVRSecondCenter K v).ideal U))
      (originalCobleDVRSecondExceptionalOverGamma K v U)
      (reesProjToBaseSpec ((originalCobleDVRSecondCenter K v).ideal U) ≫ U.property.fromSpec)
      (originalCobleDVRSecondCenterInclusion K v) := by
  let I := (originalCobleDVRSecondCenter K v).ideal U
  have upper : IsPullback (nativeExceptionalFibreToProj I) (nativeExceptionalFibreToCentre I)
      (reesProjToBaseSpec I) (nativeExceptionalCentreArrow I) :=
    IsPullback.of_hasPullback (reesProjToBaseSpec I) (nativeExceptionalCentreArrow I)
  have lower : IsPullback (nativeExceptionalCentreArrow I)
      (originalCobleDVRSecondCenterAffineChart K v U) U.property.fromSpec
      (originalCobleDVRSecondCenterInclusion K v) :=
    originalCobleDVRSecondCenterAffineChart_cartesian K v U
  change IsPullback (nativeExceptionalFibreToProj I)
      (nativeExceptionalFibreToCentre I ≫ originalCobleDVRSecondCenterAffineChart K v U)
      (reesProjToBaseSpec I ≫ U.property.fromSpec) (originalCobleDVRSecondCenterInclusion K v)
  exact upper.paste_vert lower

end EPIPaperISexticProj.E0AlgebraicSpecialization
