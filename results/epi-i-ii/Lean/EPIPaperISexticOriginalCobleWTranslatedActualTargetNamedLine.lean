import EPIPaperISexticOriginalCobleDVRSecondWTargetNativePulledPowerFactor
import EPIPaperISexticOriginalCobleDVRSecondTranslatedWExceptionalPowerNamedLine
import EPIPaperISexticOriginalCobleDVRSecondWAmbientSignedComparison
import EPIPaperISexticOriginalCobleWNamedHorizontalPullbackTensorUnit
/-! Actual W extending target object is O(6d−38q,q) for all d,q,
by literal pulled ideal power and original old ambient line. This
does not assert equality of independently chosen native frames. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualSiteTensorSection
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualTranslatedEulerCechArc K (1 : K)
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K)
private abbrev D := OriginalCobleDVRActualGammaATranslatedEulerFrameData K
variable (A : D K) (Q : OriginalCobleDVRActualGammaATranslatedReferenceOrderedData K A)
variable (hm : OriginalCobleDVRActualTranslatedEulerMixedReferenceAgreement K A Q)
private abbrev pz := originalCobleDVRActualTranslatedEulerProjection K A Q hm
private abbrev w := originalCobleDVRSecondGlobalWToCentral K (v K)
private abbrev c := originalCobleDVRSecondCentralToGlobal K (v K)
private abbrev BW (d q : ℕ) := (pullback (w K)).obj ((pullback (c K)).obj
  (originalCobleDVRSecondExtendingTarget K (v K) d q))
private abbrev MW (d q : ℕ) := (pullback (w K)).obj ((pullback (c K)).obj
  (originalCobleDVRSecondExtendingAmbient K (v K) d q))
private abbrev Dn (n : ℤ) (q : ℕ) := originalCobleWNamedBidegreeLine K (v K) (pz K A Q hm) n q
private abbrev n (d q : ℕ) := ((6*d : ℕ) : ℤ)-((40*q : ℕ) : ℤ)
private abbrev b (d q : ℕ) := ((6*d : ℕ) : ℤ)-((38*q : ℕ) : ℤ)

private def ambientNamed (d q : ℕ) : MW K d q ≅ Dn K A Q hm (n d q) 0 :=
  originalCobleDVRSecondWNativeAmbientSignedIso K (v K) d q ≪≫
    originalCobleWNamedHorizontalPullbackIso K (v K) (pz K A Q hm) (n d q)

theorem original_Coble_translated_actual_extending_target_named_positive (d q : ℕ) :
    Nonempty (BW K d (q+1) ≅ Dn K A Q hm (b d (q+1)) (q+1)) := by
  let r := q+1
  obtain ⟨ep⟩ := original_coble_actual_W_extending_target_pulled_power_factor K (v K) d r
  obtain ⟨eN⟩ := original_translated_actual_W_exceptional_power_named_positive K A Q hm q
  let eA := ambientNamed K A Q hm d r
  let e₀ := TauCeti.SheafOfModules.tensorProductCongrLeft (W K).sheaf (N := MW K d r) eN
  let e₁ := TauCeti.SheafOfModules.tensorProductCongrRight (W K).sheaf
    (M := Dn K A Q hm (2*(r:ℤ)) r) eA
  let e₂ := originalCobleWNamedBidegreeTensorIso K (v K) (pz K A Q hm) (2*(r:ℤ)) r (n d r) 0
  have hd : 2*(r:ℤ)+n d r=b d r := by
    dsimp only [n,b]
    omega
  let e₃ : Dn K A Q hm (2*(r:ℤ)+n d r) (r+0) ≅ Dn K A Q hm (b d r) r :=
    eqToIso (congrArg (fun k : ℤ => Dn K A Q hm k r) hd)
  exact ⟨ep ≪≫ e₀ ≪≫ e₁ ≪≫ e₂ ≪≫ e₃⟩

/-- The manuscript's four small-case geometry has h=t=0, d=19w and q=3w.
The same proof gives this line identity for all positive w, independent
of any finite numerical certificates. -/
theorem original_Coble_translated_actual_small_strip_target (w₀ : ℕ) (hw : 0<w₀) :
    Nonempty (BW K (19*w₀) (3*w₀) ≅ Dn K A Q hm 0 (3*w₀)) := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (show 3*w₀≠0 by omega)
  have h : b (19*w₀) (r+1)=0 := by
    dsimp only [b]
    omega
  obtain ⟨e⟩ := original_Coble_translated_actual_extending_target_named_positive K A Q hm (19*w₀) r
  exact ⟨(eqToIso (congrArg (BW K (19*w₀)) hr)) ≪≫ e ≪≫
    (eqToIso (congrArg (fun n : ℤ => Dn K A Q hm n (r+1)) h)) ≪≫
    eqToIso (congrArg (Dn K A Q hm 0) hr.symm)⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
