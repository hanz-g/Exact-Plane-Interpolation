import EPIPaperISexticOriginalCobleActualWSourceOldGammaGenerator
import EPIPaperISexticOriginalCobleActualWOldGammaToSignedGenerator

/-! The actual canonical signed source iso composition through the
same canonical signed source iso used by the polynomial charts.
No extra scalar. This combines two exact previously split native
module value computations on the same W open. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualNativePullbackSections
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K

theorem original_Coble_actual_W_signed_source_iso_split (t : ℕ) :
    originalCobleDVRSecondWNativeSourceSignedIso K (v K) t =
      originalCobleDVRSecondWSourceIso_from_Gamma K (v K) t ≪≫
        originalCobleActualWOldGammaToSignedSourceIso K t := by
  let a := originalCobleDVRSecondWSourceIso_from_Gamma K (v K) t
  let b := originalCobleDVRSecondW_pullback_old_via_binary_Gamma K (v K)
    ((originalCobleOldExceptionalIdeal K)^t).sheaf
  let c := (pullback (originalCobleDVRSecondWToBinaryGamma K (v K))).mapIso
    (Classical.choose (originalCobleGammaBinaryNativeOldJPowerIso_actual_atlas K t))
  let d := (pullback (originalCobleDVRSecondWToBinaryGamma K (v K))).mapIso
    (Classical.choose (actual_original_Coble_binary_J_power_is_negative_twist_over_structure K t)).symm
  exact (Iso.trans_assoc a (b ≪≫ c) d).trans
    (congrArg (fun e => a ≪≫ e) (Iso.trans_assoc b c d))

theorem actual_W_source_composed_iso_app_value
    {X : Scheme.{u}} {M N P : X.Modules} (U : X.Opens)
    (e : M ≅ P) (a : M ≅ N) (b : N ≅ P) (h : e=a ≪≫ b)
    (x : Γ(M,U)) (y : Γ(N,U)) (z : Γ(P,U))
    (h₁ : a.hom.app U x=y) (h₂ : b.hom.app U y=z) :
    e.hom.app U x=z := by
  subst e
  exact (congrArg (b.hom.app U).hom h₁).trans h₂
end EPIPaperISexticProj.E0AlgebraicSpecialization
