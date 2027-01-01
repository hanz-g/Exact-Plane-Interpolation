import EPIActualNativeHomScalar
import EPIActualPrincipalScalarGluing
import EPIPaperISexticOriginalCobleDVRSecondEveryOpenTauRegular
import EPIPaperISexticOriginalCobleDVRSecondNativeExtendingTargetFrames
import Mathlib.RingTheory.PowerSeries.Inverse

/-! The genuine extending Hom has no nonzero DVR torsion. Finiteness
and generic-fibre comparison are separate hypotheses, not claimed here. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open EPI.ActualNativeHomScalar EPI.ActualPrincipalSpecialization
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev X := OriginalCobleDVRSecondGlobalRees K v
private abbrev A (t : ℕ) := originalCobleDVRSecondExtendingSource K v t
private abbrev B (d q : ℕ) := originalCobleDVRSecondExtendingTarget K v d q
private abbrev τ := originalCobleDVRSecondGlobalParameter K v

abbrev originalCobleSecondDVRScalars : PowerSeries K →+* Γ(X K v,⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of (PowerSeries K))).inv ≫
    (originalCobleDVRSecondGlobalProjection K v ≫ originalCobleDVRFirstCoefficientProjection K v).appTop).hom

abbrev originalCobleExtendingHomDVRModule (d q t : ℕ) : Module (PowerSeries K) (A K v t ⟶ B K v d q) :=
  actualNativeHomModule (originalCobleSecondDVRScalars K v) (A K v t) (B K v d q)

theorem originalCoble_extending_Hom_tau_injective (d q t : ℕ) :
    Function.Injective (fun a : A K v t ⟶ B K v d q =>
      a ≫ (B K v d q).globalSectionsSmul (τ K v)) := by
  let M := B K v d q
  have hR (U : (X K v).affineOpens) :
      IsRegular ((X K v).presheaf.map U.val.leTop.op (τ K v)) :=
    originalCobleDVRSecond_everyOpen_tau_regular K v U.val
  have hM := originalCobleDVRSecondExtendingTarget_hasNativeCofinalFrames K v d q
  intro a b h
  refine Scheme.Modules.hom_ext a b fun U => ?_
  ext s
  apply native_scalar_app_injective M hM (τ K v) hR U
  exact congrArg (fun m : A K v t ⟶ M => Scheme.Modules.Hom.app (X := X K v) m U s) h

theorem originalCoble_extending_Hom_nonzero_DVR_scalar_injective (d q t : ℕ)
    (r : PowerSeries K) (hr : r ≠ 0) :
    letI := originalCobleExtendingHomDVRModule K v d q t
    Function.Injective (fun a : A K v t ⟶ B K v d q => r • a) := by
  let _ := originalCobleExtendingHomDVRModule K v d q t
  let J := A K v t ⟶ B K v d q
  have hX : Function.Injective (fun a : J => (PowerSeries.X : PowerSeries K) • a) := by
    intro a b h
    apply originalCoble_extending_Hom_tau_injective K v d q t
    exact (actual_nativeHom_smul (originalCobleSecondDVRScalars K v) PowerSeries.X a).symm.trans
      (h.trans (actual_nativeHom_smul (originalCobleSecondDVRScalars K v) PowerSeries.X b))
  have hPow (n : ℕ) : Function.Injective (fun a : J => (PowerSeries.X : PowerSeries K)^n • a) := by
    induction n with
    | zero =>
      intro a b h
      simpa only [pow_zero,one_smul] using h
    | succ n hn =>
      intro a b h
      exact hn (hX (by simpa only [pow_succ',mul_smul] using h))
  let u : (PowerSeries K)ˣ := PowerSeries.Unit_of_divided_by_X_pow_order r
  have he : (PowerSeries.X : PowerSeries K)^r.order.toNat * (u : PowerSeries K) = r :=
    (congrArg (fun z => (PowerSeries.X : PowerSeries K)^r.order.toNat * z)
      (PowerSeries.Unit_of_divided_by_X_pow_order_nonzero hr)).trans
      (PowerSeries.X_pow_order_mul_divXPowOrder (f := r))
  have hu : Function.Injective (fun a : J => (u : PowerSeries K) • a) := by
    intro a b h
    have h' := congrArg (fun z : J => (↑u⁻¹ : PowerSeries K) • z) h
    simpa only [← mul_smul,Units.inv_mul,one_smul] using h'
  intro a b h
  rw [← he] at h
  simp only [mul_smul] at h
  exact hu (hPow _ h)

end EPIPaperISexticProj.E0AlgebraicSpecialization
