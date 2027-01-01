import EPIPaperISexticOriginalCobleDVRSecondEiWeightedNativeLinePowerComparison
import EPIPaperISexticOriginalCobleWholeOldEiOwnPulledPowerHomNegative
import EPIActualNativeLineTensorHomZero

/-! The literal native Hom coefficient module of the actual
extending section has no global sections at weight l<t.
This is the original old exceptional fibre and the actual
weight-one/two ideal module powers; no assumed comparison with
an external O(l-t) is present. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules
open EPI.ActualNativeFrameTransport EPI.ActualNativeRegularIdealPullback
open EPI.ActualNativeRegularIdealTensorPower EPI.ActualSiteTensorSection
open EPI.ActualOpenDualFrame EPI.ActualNativeLineHomCancellation
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev S := OriginalCobleGluedOldArm K
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev p (i : Fin 10) := Limits.pullback.fst (originalCobleGluedOldProjection K)
  (originalCobleGluedOldMarkedPlaneFieldPoint K (originalCobleFinTenOrder i))
private abbrev J := originalCobleOldExceptionalIdeal K
private abbrev I (i : Fin 10) := originalCobleOldIndividualExceptionalIdeal K i
private abbrev D (i : Fin 10) := originalCobleOldGammaTwiceExceptionalIdeal K i
private abbrev Z (i : Fin 10) := originalCobleOldGammaExceptionalUnion K i
private abbrev z (i : Fin 10) := originalCobleOldGammaExceptionalUnionInclusion K i
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem original_coble_actual_weighted_total_coefficient_Hom_zero_below_t
    (i : Fin 10) (d q varpi t l k : ℕ) (hd : d = varpi+6*q) (hk : 2*k ≤ l) (hl : l < t)
    (eZ : O (Z K i) ≅ (Scheme.Modules.pullback (z K i)).obj (D K i).sheaf)
    (m : originalCobleExtendingWeightedNativeSourceOnEi K v i t ⟶
      originalCobleExtendingWeightedNativeTargetOnEi K v i d q l k) : m = 0 := by
  let P := Scheme.Modules.pullback (p K i)
  let A₀ := P.obj ((J K)^(t-l)).sheaf
  let L := P.obj ((J K)^l).sheaf
  let Q := O (E K i)
  have hJ : RegularPrincipalAroundEveryPoint (J K) := by
    intro y
    obtain ⟨U,hU,a,ha⟩ := originalCobleOldExceptionalPowers_regular_principal_on_ambient K y
    obtain ⟨hr,hh⟩ := ha 1
    exact ⟨U,hU,a^1,(Commute.isRegular_iff (fun z => mul_comm (a^1) z)).mpr hr,
      by simpa only [pow_one] using hh⟩
  let u := P.map (((J K)^(t-l)).sheafHomOfLE
    (originalCobleOld_total_exceptional_power_le_individual K i (t-l)))
  let _ : IsIso u := originalCobleOld_Ei_pulled_total_power_to_own_power_isIso K i (t-l)
  let eOwn : A₀ ≅ P.obj ((I K i)^(t-l)).sheaf := asIso u
  have hzero (n : A₀ ⟶ Q) : n = 0 := by
    have h := original_coble_whole_old_Ei_own_pulled_power_Hom_zero K i (t-l)
      (Nat.sub_pos_of_lt hl) (eOwn.inv ≫ n)
    apply (cancel_epi eOwn.inv).mp
    simpa only [comp_zero] using h
  have hA₀ : HasNativeCofinalFrames A₀ :=
    pullback_hasNativeCofinalFrames (p K i) ((J K)^(t-l)).sheaf
      (ideal_hasNativeCofinalFrames _ (regular_principal_atlas_pow (J K) hJ (t-l)))
  have hL : HasNativeCofinalFrames L :=
    pullback_hasNativeCofinalFrames (p K i) ((J K)^l).sheaf
      (ideal_hasNativeCofinalFrames _ (regular_principal_atlas_pow (J K) hJ l))
  have hQ : HasNativeCofinalFrames Q := by
    intro U y hy
    exact ⟨U,le_rfl,hy,⟨(restrictUnitIso U.ι).symm⟩⟩
  obtain ⟨eA⟩ := original_coble_actual_Ei_weighted_native_source_old_power K v i t
  obtain ⟨eT⟩ := original_coble_actual_Ei_weighted_native_target_old_power K v i d q varpi l k hd hk eZ
  obtain ⟨eSum⟩ := actual_native_pulled_regular_ideal_powers_tensor_sum (p K i) (J K) hJ (t-l) l
  let e₀ : originalCobleExtendingWeightedNativeSourceOnEi K v i t ≅ siteTensor A₀ L :=
    eA ≪≫ eqToIso (congrArg (fun n : ℕ => P.obj ((J K)^n).sheaf) (Nat.sub_add_cancel hl.le).symm) ≪≫ eSum.symm
  let e₁ : originalCobleExtendingWeightedNativeTargetOnEi K v i d q l k ≅ siteTensor Q L :=
    eT ≪≫ (TauCeti.SheafOfModules.tensorProductUnitIsoLeft (E K i).sheaf L).symm
  have hh : e₀.inv ≫ m ≫ e₁.hom = 0 :=
    actual_native_Hom_tensor_common_line_zero A₀ Q L hA₀ hQ hL hzero (e₀.inv ≫ m ≫ e₁.hom)
  apply (cancel_epi e₀.inv).mp
  apply (cancel_mono e₁.hom).mp
  simpa only [comp_zero,zero_comp,Category.assoc] using hh

end EPIPaperISexticProj.E0AlgebraicSpecialization
