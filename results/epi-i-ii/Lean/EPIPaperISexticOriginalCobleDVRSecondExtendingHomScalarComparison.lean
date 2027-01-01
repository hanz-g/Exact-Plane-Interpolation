import EPIPaperISexticOriginalCobleDVRSecondNativeOneTwistLinearQuotient
import EPIPaperISexticOriginalCobleDVRSecondExtendingHomTorsionFree
import EPIActualSpecGlobalScalar

/-! Compare the actual K scalar already used on the W quotient with
the same element as a constant series in the actual R = K[[X]] action. -/
noncomputable section
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open EPI.ActualNativeHomScalar
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev X := OriginalCobleDVRSecondGlobalRees K v
private abbrev A (t : ℕ) := originalCobleDVRSecondExtendingSource K v t
private abbrev B (d : ℕ) := originalCobleDVRSecondExtendingTarget K v d (d/6)

theorem originalCobleSecondDVRScalars_comp_C :
    (originalCobleSecondDVRScalars K v).comp (PowerSeries.C : K →+* PowerSeries K) =
      originalActualGlobalFieldScalar K (originalCobleSecondFamilyToK K v) := by
  let P : X K v ⟶ Spec (CommRingCat.of (PowerSeries K)) :=
    originalCobleDVRSecondGlobalProjection K v ≫ originalCobleDVRFirstCoefficientProjection K v
  exact EPI.ActualSpecGlobalScalar.coefficient_comp
    (R := K) (S := PowerSeries K) P (PowerSeries.C : K →+* PowerSeries K)

theorem originalCoble_extending_Hom_const_scalar (d t : ℕ)
    (c : K) (a : A K v t ⟶ B K v d) :
    letI := originalCobleExtensionHomModule K v d t
    letI := originalCobleExtendingHomDVRModule K v d (d/6) t
    PowerSeries.C c • a = c • a := by
  let _ := originalCobleExtensionHomModule K v d t
  let _ := originalCobleExtendingHomDVRModule K v d (d/6) t
  let r := originalCobleSecondDVRScalars K v
  let k := originalActualGlobalFieldScalar K (originalCobleSecondFamilyToK K v)
  exact (actual_nativeHom_smul r (PowerSeries.C c) a).trans
    ((congrArg (fun s : Γ(X K v,⊤) => a ≫ (B K v d).globalSectionsSmul s)
      (RingHom.congr_fun (originalCobleSecondDVRScalars_comp_C K v) c)).trans
        (actual_nativeHom_smul k c a).symm)

theorem originalCoble_extending_Hom_X_scalar (d t : ℕ) (a : A K v t ⟶ B K v d) :
    letI := originalCobleExtensionHomModule K v d t
    letI := originalCobleExtendingHomDVRModule K v d (d/6) t
    (PowerSeries.X : PowerSeries K) • a = originalCobleExtensionHomTauLinear K v d t a :=
  rfl

end EPIPaperISexticProj.E0AlgebraicSpecialization
