import EPIPaperISexticOriginalCobleDVRSecondGenericFibre
import EPIPaperISexticOriginalCobleDVRSecondExtendingHomTorsionFree
import EPIActualSpecGlobalScalar
import EPIActualNativeHomRestrictLinear

/-! The exact coefficient map of the original generic fibre extends the
exact DVR scalars of the original native Hom. This compares the
fraction-field coefficient arrow, not a ring chosen by isomorphism. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open EPI.ActualSpecGlobalScalar EPI.ActualNativeHomScalar
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev R := PowerSeries K
private abbrev L := FractionRing (PowerSeries K)
private abbrev U := originalCobleDVRSecondGenericOpen K v
private abbrev X := OriginalCobleDVRSecondGlobalRees K v
private abbrev r := originalCobleDVRSecondGlobalParameter K v

abbrev originalCobleSecondGenericFieldScalars : L K →+* Γ((U K v).toScheme,⊤) :=
  coefficient (originalCobleDVRSecondGenericCoefficient K v)

theorem originalCobleSecondGenericFieldScalars_extends_DVR :
    (U K v).ι.appTop.hom.comp (originalCobleSecondDVRScalars K v) =
      (originalCobleSecondGenericFieldScalars K v).comp (algebraMap (R K) (L K)) := by
  let p := originalCobleDVRSecondCoefficientProjection K v
  let q := originalCobleDVRSecondGenericCoefficient K v
  let i := (U K v).ι
  let a := originalCobleDVRFractionArrow K
  have h : q ≫ a = i ≫ p := (originalCobleDVRSecond_generic_fibre_cartesian K v).w
  have h₁ : i.appTop.hom.comp (originalCobleSecondDVRScalars K v) = coefficient (i ≫ p) :=
    RingHom.ext fun _ => rfl
  have h₂ : coefficient (i ≫ p) = coefficient (q ≫ a) :=
    congrArg (fun f : (U K v).toScheme ⟶ Spec (CommRingCat.of (R K)) => coefficient f) h.symm
  exact h₁.trans (h₂.trans (coefficient_comp q (algebraMap (R K) (L K))).symm)

theorem originalCobleSecondGenericFieldScalars_on_tau :
    (U K v).topIso.inv ((X K v).presheaf.map (U K v).leTop.op (r K v)) =
      originalCobleSecondGenericFieldScalars K v (algebraMap (R K) (L K) (PowerSeries.X : R K)) :=
  (actual_open_ι_appTop_readback (U K v) (r K v)).symm.trans
    (RingHom.congr_fun (originalCobleSecondGenericFieldScalars_extends_DVR K v) PowerSeries.X)

end EPIPaperISexticProj.E0AlgebraicSpecialization
