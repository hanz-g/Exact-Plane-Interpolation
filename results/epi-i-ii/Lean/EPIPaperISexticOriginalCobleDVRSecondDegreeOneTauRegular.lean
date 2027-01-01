import EPIPaperISexticOriginalCobleDVRSecondGlobalCentralNativeChart
import EPIPaperISexticOriginalCobleDVRFirstEveryOpenTauRegular
import EPIActualReesChartRegularCoefficient

/-! The real coefficient parameter is regular on each *actual*
native degree-one affine chart of the original whole second Rees.
This uses the verified coefficient-arrow readback, not flatness of a blowup. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite BiranII
open EPIPaperI.CobleSecondBlowupChart EPI.ActualPrincipalSpecialization
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev F := originalCobleDVRFirstGlued K v
private abbrev J (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U

/-- The standard chart's genuine ordinary coordinate ring sees exactly
the same uniformizer, and this element is regular. -/
theorem originalCobleDVRSecondNativeDegreeOneCoeff_isRegular
    (U : (F K v).affineOpens) (t : actualReesIndex (J K v U)) :
    IsRegular (originalCobleDVRSecondGlobalDegreeOneCoeff K v U t (PowerSeries.X : PowerSeries K)) := by
  let A := Γ(F K v,U.val)
  let I := J K v U
  let r : A := originalCobleDVRSecondAffineTau K v U
  have hReg : IsRegular r := originalCobleDVRFirst_everyOpen_tau_regular K v U.val
  have h := isRegular_rees_homogeneous_chart_coefficient I (actualReesMonomial I t) r hReg
  change IsRegular (algebraMap A (actualReesChart I t) r)
  have he : algebraMap A (actualReesChart I t) r =
      HomogeneousLocalization.fromZeroRingHom (reesAlgebra.grade I)
        (Submonoid.powers (actualReesMonomial I t)) (reesAlgebra.gradeZeroEquiv I r) := by
    let φ := HomogeneousLocalization.fromZeroRingHom (reesAlgebra.grade I)
      (Submonoid.powers (actualReesMonomial I t))
    change φ (algebraMap A (reesAlgebra.grade I 0) r) = φ (reesAlgebra.gradeZeroEquiv I r)
    exact congrArg φ (reesAlgebra.gradeZeroEquiv_apply I r).symm
  exact he.symm ▸ h

/-- Same assertion after the actual Spec global-section ring isomorphism.
The structure ring map is the already checked original composite arrow. -/
theorem originalCobleDVRSecondNativeDegreeOneAppTop_isRegular
    (U : (F K v).affineOpens) (t : actualReesIndex (J K v U)) :
    IsRegular
      ((originalCobleDVRSecondGlobalDegreeOneArrow K v U t ≫
          (originalCobleDVRSecondGlobalProjection K v ≫ originalCobleDVRFirstCoefficientProjection K v)).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of (PowerSeries K))).inv PowerSeries.X)) := by
  let R := CommRingCat.of (PowerSeries K)
  let B := CommRingCat.of (actualReesChart (J K v U) t)
  let ρ : R ⟶ B := CommRingCat.ofHom (originalCobleDVRSecondGlobalDegreeOneCoeff K v U t)
  let E := (Scheme.ΓSpecIso B).commRingCatIsoToRingEquiv
  let a : Γ(Spec R,⊤) := (Scheme.ΓSpecIso R).inv PowerSeries.X
  have hbase : IsRegular (ρ (PowerSeries.X : PowerSeries K)) :=
    originalCobleDVRSecondNativeDegreeOneCoeff_isRegular K v U t
  have hNat : (Spec.map ρ).appTop a = E.symm (ρ (PowerSeries.X : PowerSeries K)) :=
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality ρ) (PowerSeries.X : PowerSeries K)).symm
  have hRead := congrArg (fun f : Spec B ⟶ Spec R => f.appTop a)
    (originalCobleDVRSecondGlobalDegreeOneArrow_over_coeff K v U t)
  exact (hRead.trans hNat).symm ▸ EPIPaperISexticProj.E0AlgebraicSpecialization.regular_ringEquiv_image E.symm hbase

end EPIPaperISexticProj.E0AlgebraicSpecialization
