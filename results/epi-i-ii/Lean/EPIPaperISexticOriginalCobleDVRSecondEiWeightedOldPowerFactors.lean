import EPIPaperISexticOriginalCobleDVRSecondEiOldNormalEqualsExceptionalSquare
import EPIPaperISexticOriginalCobleDVRSecondPulledFirstExceptionalPowerModule
import EPIPaperISexticOriginalCobleDVRSecondEiWeightedNativeCoefficientFrame
import EPIActualNativePulledIdealPowerTensorSum

/-! Actual closed weighted ideal powers on the original E_i.
Weight one is the pullback of J_old^r; weight two is the pullback
of the genuine J_old^(2k), via the actual old-component normal
line and the same Coble cubic trivialization. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules
open EPI.ActualNativeRegularIdealPullback EPI.ActualNativeRegularIdealTensorPower
open EPI.ActualNativeSiteTensorTrivialFactors EPI.ActualNativeFrameTransport EPI.ActualOpenDualFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev S := OriginalCobleGluedOldArm K
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev p (i : Fin 10) := Limits.pullback.fst (originalCobleGluedOldProjection K)
  (originalCobleGluedOldMarkedPlaneFieldPoint K (originalCobleFinTenOrder i))
private abbrev j := originalCobleDVRSecondActualOldAmbientInclusion K v
private abbrev f (i : Fin 10) := originalCobleActualEiToSecond K v i
private abbrev J := originalCobleOldExceptionalIdeal K
private abbrev J₂ := originalCobleDVRSecondPulledFirstExceptionalIdeal K v
private abbrev V := originalCobleDVRSecondActualOldAmbientIdeal K v
private abbrev D (i : Fin 10) := originalCobleOldGammaTwiceExceptionalIdeal K i
private abbrev Z (i : Fin 10) := originalCobleOldGammaExceptionalUnion K i
private abbrev z (i : Fin 10) := originalCobleOldGammaExceptionalUnionInclusion K i
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem original_coble_actual_Ei_weight_one_power_module (i : Fin 10) (r : ℕ) :
    Nonempty ((Scheme.Modules.pullback (f K v i)).obj ((J₂ K v)^r).sheaf ≅
      (Scheme.Modules.pullback (p K i)).obj ((J K)^r).sheaf) := by
  obtain ⟨e,_⟩ := original_coble_actual_second_first_exceptional_power_on_old_native_module K v r
  exact ⟨((pullbackComp (p K i) (j K v)).app ((J₂ K v)^r).sheaf).symm ≪≫
    (Scheme.Modules.pullback (p K i)).mapIso e⟩

theorem original_coble_actual_Ei_weight_two_power_module (i : Fin 10) (k : ℕ)
    (eZ : O (Z K i) ≅ (Scheme.Modules.pullback (z K i)).obj (D K i).sheaf) :
    Nonempty ((Scheme.Modules.pullback (f K v i)).obj ((V K v)^k).sheaf ≅
      (Scheme.Modules.pullback (p K i)).obj ((J K)^(2*k)).sheaf) := by
  let P := Scheme.Modules.pullback (p K i)
  let N₀ := (Scheme.Modules.pullback (j K v)).obj (V K v).sheaf
  let N := P.obj N₀
  let J₂' := P.obj ((J K)^2).sheaf
  have hV := original_coble_actual_old_ambient_ideal_regular_principal_everywhere K v
  have hN₀ : HasNativeCofinalFrames N₀ :=
    pullback_hasNativeCofinalFrames (j K v) (V K v).sheaf (ideal_hasNativeCofinalFrames (V K v) hV)
  have hJ : RegularPrincipalAroundEveryPoint ((J K)^2) := by
    intro x
    obtain ⟨U,hU,a,ha⟩ := originalCobleOldExceptionalPowers_regular_principal_on_ambient K x
    exact ⟨U,hU,a^2,(Commute.isRegular_iff (fun r => mul_comm (a^2) r)).mpr (ha 2).1,(ha 2).2⟩
  obtain ⟨eN⟩ := original_coble_actual_old_component_normal_line_on_Ei_equals_exceptional_square K v i eZ
  obtain ⟨e₀⟩ := actual_native_pullback_of_regular_ideal_power_is_tensor_power (j K v) (V K v) hV k
  obtain ⟨e₁⟩ := actual_native_siteTensorPower_pullback_iso (p K i) N₀ hN₀ k
  obtain ⟨e₂⟩ := actual_native_pullback_of_regular_ideal_power_is_tensor_power (p K i) ((J K)^2) hJ k
  let pComp := (pullbackComp (p K i) (j K v)).app ((V K v)^k).sheaf
  let eCongr : nativeSiteTensorPower (E K i) N k ≅ nativeSiteTensorPower (E K i) J₂' k :=
    nativeSiteTensorPowerCongr eN k
  let ePow : (((J K)^2)^k).sheaf ≅ ((J K)^(2*k)).sheaf :=
    eqToIso (congrArg (fun H : (S K).IdealSheafData => H.sheaf) (pow_mul (J K) 2 k).symm)
  exact ⟨pComp.symm ≪≫ P.mapIso e₀ ≪≫ e₁ ≪≫ eCongr ≪≫ e₂.symm ≪≫ P.mapIso ePow⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
