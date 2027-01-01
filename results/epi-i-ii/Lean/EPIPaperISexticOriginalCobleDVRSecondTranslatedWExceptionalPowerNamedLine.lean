import EPIPaperISexticOriginalCobleDVRSecondTranslatedActualWExceptionalLineO21
import EPIPaperISexticOriginalCobleWNamedBidegreeTensorIso
import EPIActualNativeRegularIdealSiteTensorProductIso

/-! The actual ambient exceptional ideal power restricted as a
module to the original W is the literal named O(2q,q). This object
comparison is independent of the chosen physical frame calibration. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory TopologicalSpace Scheme.Modules
open EPI.ActualNativeRegularIdealPullback EPI.ActualNativeRegularIdealProductSameInsertion
open EPI.ActualNativeRegularProductPullback EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open EPI.ActualNativeFrameTransport
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualTranslatedEulerCechArc K (1 : K)
private abbrev D := OriginalCobleDVRActualGammaATranslatedEulerFrameData K
variable (A : D K) (Q : OriginalCobleDVRActualGammaATranslatedReferenceOrderedData K A)
variable (hm : OriginalCobleDVRActualTranslatedEulerMixedReferenceAgreement K A Q)
private abbrev z := originalCobleDVRActualTranslatedEulerProjection K A Q hm
private abbrev W₀ := OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K)
private abbrev Y := OriginalCobleDVRSecondGlobalRees K (v K)
private abbrev j := originalCobleDVRSecondGlobalWToSecond K (v K)
private abbrev J := (j K).ker
private abbrev N (q : ℕ) := (pullback (j K)).obj ((J K)^q).sheaf
private abbrev L (q : ℕ) := originalCobleWNamedBidegreeLine K (v K) (z K A Q hm) (2*(q:ℤ)) q
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

private theorem regular_power (q : ℕ) : RegularPrincipalAroundEveryPoint ((J K)^q) :=
  (congrArg (fun I : (Y K).IdealSheafData => RegularPrincipalAroundEveryPoint (I^q))
    (originalCobleDVRSecondGlobalW_same_kernel K (v K))).mpr
    (originalCobleDVRSecondGlobalExceptionalPower_regularPrincipal_everywhere K (v K) q)

theorem original_translated_actual_W_exceptional_power_named_positive (q : ℕ) :
    Nonempty (N K (q+1) ≅ L K A Q hm (q+1)) := by
  induction q with
  | zero =>
    obtain ⟨e⟩ := original_Coble_translated_actual_W_exceptional_ideal_module_is_named_O21 K A Q hm
    let f : N K 1 ≅ (pullback (j K)).obj (J K).sheaf :=
      eqToIso (congrArg (fun D : (Y K).IdealSheafData => (pullback (j K)).obj D.sheaf) (pow_one (J K)))
    let g : originalCobleWNamedBidegreeLine K (v K) (z K A Q hm) 2 1 ≅ L K A Q hm 1 :=
      eqToIso (congrArg (fun h : ℤ => originalCobleWNamedBidegreeLine K (v K) (z K A Q hm) h 1)
        (by decide : (2:ℤ)=2*((1:ℕ):ℤ)))
    exact ⟨f ≪≫ e ≪≫ g⟩
  | succ n ih =>
    obtain ⟨e⟩ := ih
    obtain ⟨e₁⟩ := original_Coble_translated_actual_W_exceptional_ideal_module_is_named_O21 K A Q hm
    let I := (J K)^(n+1)
    have hJ : RegularPrincipalAroundEveryPoint (J K) := by
      simpa only [pow_one] using regular_power K 1
    obtain ⟨m,_⟩ := exists_actual_native_regular_ideal_site_tensor_product_iso I (J K)
      (regular_power K (n+1)) hJ
    let m' : siteTensor I.sheaf (J K).sheaf ≅ ((J K)^(n+1+1)).sheaf :=
      m ≪≫ eqToIso (congrArg (fun D : (Y K).IdealSheafData => D.sheaf) (pow_succ (J K) (n+1)).symm)
    obtain ⟨f⟩ := actual_native_pullback_tensor_iso_of_cofinal_frames (j K) I.sheaf (J K).sheaf
      (ideal_hasNativeCofinalFrames I (regular_power K (n+1))) (ideal_hasNativeCofinalFrames (J K) hJ)
    let eL := TauCeti.SheafOfModules.tensorProductCongrLeft (W₀ K).sheaf
      (N := (pullback (j K)).obj (J K).sheaf) e
    let eR := TauCeti.SheafOfModules.tensorProductCongrRight (W₀ K).sheaf (M := L K A Q hm (n+1)) e₁
    have g : siteTensor (L K A Q hm (n+1)) (originalCobleWNamedBidegreeLine K (v K) (z K A Q hm) 2 1) ≅
        L K A Q hm (n+1+1) := by
      have h : 2*((n+1:ℕ):ℤ)+2=2*((n+1+1:ℕ):ℤ) := by omega
      exact originalCobleWNamedBidegreeTensorIso K (v K) (z K A Q hm) (2*((n+1:ℕ):ℤ)) (n+1) 2 1 ≪≫
        eqToIso (congrArg (fun h' : ℤ => originalCobleWNamedBidegreeLine K (v K) (z K A Q hm) h' (n+1+1)) h)
    exact ⟨((pullback (j K)).mapIso m').symm ≪≫ f ≪≫ eL ≪≫ eR ≪≫ g⟩


end EPIPaperISexticProj.E0AlgebraicSpecialization
