import EPIPaperISexticOriginalCobleDVRSecondWTargetNativePulledPowerFactor
import EPIPaperISexticOriginalCobleDVRSecondActualWExceptionalPowerNamedLine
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
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K)
private abbrev pz := originalCobleDVRSecondActualEulerProjection K
private abbrev w := originalCobleDVRSecondGlobalWToCentral K (v K)
private abbrev c := originalCobleDVRSecondCentralToGlobal K (v K)
private abbrev BW (d q : ℕ) := (pullback (w K)).obj ((pullback (c K)).obj
  (originalCobleDVRSecondExtendingTarget K (v K) d q))
private abbrev MW (d q : ℕ) := (pullback (w K)).obj ((pullback (c K)).obj
  (originalCobleDVRSecondExtendingAmbient K (v K) d q))
private abbrev Dn (n : ℤ) (q : ℕ) := originalCobleWNamedBidegreeLine K (v K) (pz K) n q
private abbrev n (d q : ℕ) := ((6*d : ℕ) : ℤ)-((40*q : ℕ) : ℤ)
private abbrev b (d q : ℕ) := ((6*d : ℕ) : ℤ)-((38*q : ℕ) : ℤ)

private def ambientNamed (d q : ℕ) : MW K d q ≅ Dn K (n d q) 0 :=
  originalCobleDVRSecondWNativeAmbientSignedIso K (v K) d q ≪≫
    originalCobleWNamedHorizontalPullbackIso K (v K) (pz K) (n d q)

private theorem actual_target_named_positive (d q : ℕ) :
    Nonempty (BW K d (q+1) ≅ Dn K (b d (q+1)) (q+1)) := by
  let r := q+1
  obtain ⟨ep⟩ := original_coble_actual_W_extending_target_pulled_power_factor K (v K) d r
  obtain ⟨eN⟩ := original_actual_W_exceptional_power_named_positive K q
  let eA := ambientNamed K d r
  let e₀ := TauCeti.SheafOfModules.tensorProductCongrLeft (W K).sheaf (N := MW K d r) eN
  let e₁ := TauCeti.SheafOfModules.tensorProductCongrRight (W K).sheaf
    (M := Dn K (2*(r:ℤ)) r) eA
  let e₂ := originalCobleWNamedBidegreeTensorIso K (v K) (pz K) (2*(r:ℤ)) r (n d r) 0
  have hd : 2*(r:ℤ)+n d r=b d r := by
    dsimp only [n,b]
    omega
  let e₃ : Dn K (2*(r:ℤ)+n d r) (r+0) ≅ Dn K (b d r) r :=
    eqToIso (congrArg (fun k : ℤ => Dn K k r) hd)
  exact ⟨ep ≪≫ e₀ ≪≫ e₁ ≪≫ e₂ ≪≫ e₃⟩

private theorem actual_target_named_zero (d : ℕ) :
    Nonempty (BW K d 0 ≅ Dn K (b d 0) 0) := by
  obtain ⟨ep⟩ := original_coble_actual_W_extending_target_pulled_power_factor K (v K) d 0
  obtain ⟨eN⟩ := original_actual_W_exceptional_power_zero_module_unit K
  let e₀ := TauCeti.SheafOfModules.tensorProductCongrLeft (W K).sheaf (N := MW K d 0) eN
  let e₁ := TauCeti.SheafOfModules.tensorProductUnitIsoLeft (W K).sheaf (MW K d 0)
  let eA := ambientNamed K d 0
  have hd : n d 0=b d 0 := by simp [n,b]
  exact ⟨ep ≪≫ e₀ ≪≫ e₁ ≪≫ eA ≪≫ eqToIso (congrArg (fun k : ℤ => Dn K k 0) hd)⟩

theorem original_Coble_W_actual_extending_target_named_line (d q : ℕ) :
    Nonempty (BW K d q ≅ Dn K (b d q) q) := by
  cases q with
  | zero => exact actual_target_named_zero K d
  | succ q => exact actual_target_named_positive K d q
end EPIPaperISexticProj.E0AlgebraicSpecialization
