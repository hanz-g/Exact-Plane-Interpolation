import EPIPaperISexticOriginalCobleDVRSecondGlobalDegreeOneCover
import EPIPaperISexticOriginalCobleDVRSecondDegreeOneTauRegular
import EPIPaperISexticOriginalCobleDVRSecondActualPrincipalFibre
import EPIActualAffineCoverScalarRegularity

/-! Regularity on every open of the original whole second Rees.
The cover and all its charts are the same native degree-one charts used
for the original scheme-theoretic central fibre. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite BiranII
open EPIPaperI.CobleSecondBlowupChart EPI.ActualPrincipalSpecialization
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev F := originalCobleDVRFirstGlued K v
private abbrev J (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U

/-- The genuine coefficient parameter is regular in sections on every
actual open of the fixed whole second Rees scheme. -/
theorem originalCobleDVRSecond_everyOpen_tau_regular
    (U : (OriginalCobleDVRSecondGlobalRees K v).Opens) :
    IsRegular (((OriginalCobleDVRSecondGlobalRees K v).presheaf.map U.leTop.op)
      (originalCobleDVRSecondGlobalParameter K v)) := by
  let C := originalCobleDVRSecondGlobalDegreeOneOpenCover K v
  let p := originalCobleDVRSecondCoefficientProjection K v
  let a : Γ(Spec (CommRingCat.of (PowerSeries K)),⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of (PowerSeries K))).inv PowerSeries.X
  have hAff (i : C.I₀) : IsAffine (C.X i) := by
    change (Σ V : (F K v).affineOpens, actualReesIndex (J K v V)) at i
    obtain ⟨V,t⟩ := i
    change IsAffine (Spec (CommRingCat.of (actualReesChart (J K v V) t)))
    infer_instance
  have hChart (i : C.I₀) : IsRegular ((C.f i ≫ p).appTop a) := by
    change (Σ V : (F K v).affineOpens, actualReesIndex (J K v V)) at i
    obtain ⟨V,t⟩ := i
    exact originalCobleDVRSecondNativeDegreeOneAppTop_isRegular K v V t
  exact isRegular_pulled_global_of_affine_open_cover p C hAff a hChart U

end EPIPaperISexticProj.E0AlgebraicSpecialization
