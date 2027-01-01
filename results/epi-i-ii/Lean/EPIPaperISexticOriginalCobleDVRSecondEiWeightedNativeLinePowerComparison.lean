import EPIPaperISexticOriginalCobleDVRSecondExtendingSourceOldIso
import EPIPaperISexticOriginalCobleDVRSecondExtendingTargetOldIso
import EPIPaperISexticOriginalCobleDVRSecondEiWeightedOldPowerFactors
import EPIPaperISexticOriginalCobleWholeOldEiPlaneTwistCanonicalFrame

/-! Identify the source and target of the actual weighted coefficient
native Hom on the actual E_i, using original eA and eB. The target
has the true J_old^l power, because the weight-two line uses the
same actual cubic and the old normal τ product. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules
open EPI.ActualNativeRegularIdealPullback EPI.ActualNativeRegularIdealTensorPower EPI.ActualSiteTensorSection
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev S := OriginalCobleGluedOldArm K
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev p (i : Fin 10) := Limits.pullback.fst (originalCobleGluedOldProjection K)
  (originalCobleGluedOldMarkedPlaneFieldPoint K (originalCobleFinTenOrder i))
private abbrev x := originalCobleDVRSecondCentralOldInclusion K v
private abbrev c := originalCobleDVRSecondCentralToGlobal K v
private abbrev j := x K v ≫ c K v
private abbrev f (i : Fin 10) := originalCobleActualEiToSecond K v i
private abbrev A (t : ℕ) := originalCobleDVRSecondExtendingSource K v t
private abbrev B (d q : ℕ) := originalCobleDVRSecondExtendingTarget K v d q
private abbrev J := originalCobleOldExceptionalIdeal K
private abbrev J₂ := originalCobleDVRSecondPulledFirstExceptionalIdeal K v
private abbrev V := originalCobleDVRSecondActualOldAmbientIdeal K v
private abbrev D (i : Fin 10) := originalCobleOldGammaTwiceExceptionalIdeal K i
private abbrev Z (i : Fin 10) := originalCobleOldGammaExceptionalUnion K i
private abbrev z (i : Fin 10) := originalCobleOldGammaExceptionalUnionInclusion K i
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem original_coble_actual_Ei_weighted_native_source_old_power (i : Fin 10) (t : ℕ) :
    Nonempty (originalCobleExtendingWeightedNativeSourceOnEi K v i t ≅
      (Scheme.Modules.pullback (p K i)).obj ((J K)^t).sheaf) := by
  obtain ⟨e⟩ := originalCobleDVRSecondExtendingSource_actual_old_iso K v t
  let P := Scheme.Modules.pullback (p K i)
  let e₀ := ((pullbackComp (p K i) (j K v)).app (A K v t)).symm
  let e₁ := ((pullbackComp (x K v) (c K v)).app (A K v t)).symm
  exact ⟨e₀ ≪≫ P.mapIso (e₁ ≪≫ e)⟩

theorem original_coble_actual_Ei_extending_target_trivial (i : Fin 10) (d q varpi : ℕ)
    (hd : d = varpi+6*q) :
    Nonempty ((Scheme.Modules.pullback (f K v i)).obj (B K v d q) ≅ O (E K i)) := by
  obtain ⟨e⟩ := originalCobleDVRSecondExtendingTarget_actual_old_iso K v d q varpi hd
  obtain ⟨_,_,eP,_⟩ := original_coble_whole_old_Ei_plane_twist_same_original_A_frame K i (varpi : ℤ)
  let P := Scheme.Modules.pullback (p K i)
  let e₀ := ((pullbackComp (p K i) (j K v)).app (B K v d q)).symm
  let e₁ := ((pullbackComp (x K v) (c K v)).app (B K v d q)).symm
  exact ⟨e₀ ≪≫ P.mapIso (e₁ ≪≫ e) ≪≫ eP.symm⟩

theorem original_coble_actual_Ei_weighted_native_target_old_power
    (i : Fin 10) (d q varpi l k : ℕ) (hd : d = varpi+6*q) (hk : 2*k ≤ l)
    (eZ : O (Z K i) ≅ (Scheme.Modules.pullback (z K i)).obj (D K i).sheaf) :
    Nonempty (originalCobleExtendingWeightedNativeTargetOnEi K v i d q l k ≅
      (Scheme.Modules.pullback (p K i)).obj ((J K)^l).sheaf) := by
  let P := Scheme.Modules.pullback (p K i)
  let Q := Scheme.Modules.pullback (f K v i)
  let M := Q.obj (B K v d q)
  let R := Q.obj ((J₂ K v)^(l-2*k)).sheaf
  let N := Q.obj ((V K v)^k).sheaf
  let R' := P.obj ((J K)^(l-2*k)).sheaf
  let N' := P.obj ((J K)^(2*k)).sheaf
  obtain ⟨eB⟩ := original_coble_actual_Ei_extending_target_trivial K v i d q varpi hd
  obtain ⟨eR⟩ := original_coble_actual_Ei_weight_one_power_module K v i (l-2*k)
  obtain ⟨eN⟩ := original_coble_actual_Ei_weight_two_power_module K v i k eZ
  let eMid : siteTensor M R ≅ R' :=
    TauCeti.SheafOfModules.tensorProductCongrLeft (E K i).sheaf (N := R) eB ≪≫
      TauCeti.SheafOfModules.tensorProductUnitIsoLeft (E K i).sheaf R ≪≫ eR
  let ePieces : siteTensor (siteTensor M R) N ≅ siteTensor R' N' :=
    TauCeti.SheafOfModules.tensorProductCongrLeft (E K i).sheaf (N := N) eMid ≪≫
      TauCeti.SheafOfModules.tensorProductCongrRight (E K i).sheaf (M := R') eN
  have hJ : RegularPrincipalAroundEveryPoint (J K) := by
    intro y
    obtain ⟨U,hU,a,ha⟩ := originalCobleOldExceptionalPowers_regular_principal_on_ambient K y
    obtain ⟨hr,hh⟩ := ha 1
    exact ⟨U,hU,a^1,(Commute.isRegular_iff (fun z => mul_comm (a^1) z)).mpr hr,
      by simpa only [pow_one] using hh⟩
  obtain ⟨eSum⟩ := actual_native_pulled_regular_ideal_powers_tensor_sum (p K i) (J K) hJ (l-2*k) (2*k)
  exact ⟨ePieces ≪≫ eSum ≪≫ eqToIso
    (congrArg (fun n : ℕ => P.obj ((J K)^n).sheaf) (Nat.sub_add_cancel hk))⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
