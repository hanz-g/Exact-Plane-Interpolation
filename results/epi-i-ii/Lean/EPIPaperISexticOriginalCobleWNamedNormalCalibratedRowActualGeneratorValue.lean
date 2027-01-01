import EPIPaperISexticOriginalCobleWNamedNormalCalibratedRowRestrictedValue
import EPIActualNativeRegularGeneratorSamePulledSection
import EPIActualNativePulledIdealTensorPowerAllFrames

/-! Isolate the actual local first normal comparison value on the exact
regular generator section consumed by the one chosen all-frame ideal
power comparison. Same physical ambient row, actual inclusion, and
literal graph equality. This is only the source-frame identification,
not a new seam graph or power theorem. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry AlgebraicGeometry CategoryTheory Opposite BiranII Scheme.Modules
open EPIPaperI.CobleSecondBlowupChart
open EPI.ActualNativeRegularIdealPullback EPI.ActualNativeRegularIdealTensorPower
open EPI.ActualNativePulledIdealGeneratorFrameBasis EPI.ActualIdealRegularFrame
open EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame
open EPI.ActualSiteTensorSection EPI.ActualNativeSiteTensorTrivialFactors
open EPI.SchemeNativeCoverFrameCocycle
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev W₀ := W K (v K)
private abbrev Y := OriginalCobleDVRSecondGlobalRees K (v K)
private abbrev j := originalCobleDVRSecondGlobalWToSecond K (v K)
private abbrev J := (j K).ker
private abbrev N := (pullback (j K)).obj (J K).sheaf
private abbrev L := originalActualEulerSeamPositiveLine K
private abbrev pz := originalCobleDVRSecondActualEulerProjection K
private abbrev nf := originalCobleWNamedBidegreeDegreeSectionFrames K (v K) (pz K)
private abbrev F := originalCobleDVRFirstGlued K (v K)
private abbrev I (U : (F K).affineOpens) := (originalCobleDVRSecondCenter K (v K)).ideal U
private abbrev V := originalCobleDVRSecondActualEveryNativeRowAffine K (v K)
private abbrev g := originalCobleDVRSecondActualEveryNativeRowExceptionalGenerator K (v K)
private abbrev z := originalCobleDVRSecondActualEveryNativeRowOldGenerator K (v K)
private abbrev cell (i k : Fin 2) := originalActualEulerSeamCellOpen K i k
private abbrev eqs (U : (F K).affineOpens) (t tτ : actualReesIndex (I K U))
    (hτ : tτ.val=originalCobleDVRSecondAffineTau K (v K) U) :=
  original_actual_every_native_row_affine_equations K (v K) U t tτ hτ

set_option maxRecDepth 1600 in
theorem original_Coble_W_named_normal_calibrated_row_actual_generator_restricted_value
    (i k : Fin 2) (U : (F K).affineOpens) (t tτ : actualReesIndex (I K U))
    (hτ : tτ.val=originalCobleDVRSecondAffineTau K (v K) U)
    (T : (W₀ K).affineOpens) (h₀ : T.val≤cell K i k)
    (h₁ : T.val≤(j K)⁻¹ᵁ (V K U t).val)
    (hEq : (W₀ K).presheaf.map (homOfLE h₁).op ((j K).app (V K U t).val (z K U t tτ)) =
      (W₀ K).presheaf.map (homOfLE h₀).op (originalActualEulerSeamCanonicalGenerator K i k)) :
    let A := V K U t
    let a := g K U t
    let ha := (eqs K U t tτ hτ).2.2.2.1
    let hA := (eqs K U t tτ hτ).2.1
    Scheme.Modules.Hom.app (X := W₀ K) (originalActualWNamedNormalPairComparison K).hom T.val
      ((N K).presheaf.map (homOfLE h₁).op
        (actualNativePulledIdealGeneratorSection (j K) (J K) A a ha hA)) =
      (nf K 2 1).on (ULift.up i,ULift.up k) T.val h₀ := by
  let A := V K U t
  let a := g K U t
  let ha := (eqs K U t tτ hτ).2.2.2.1
  let hA := (eqs K U t tτ hτ).2.1
  let H := (j K)⁻¹ᵁ A.val
  let f : T.val ⟶ H := homOfLE h₁
  let b := originalCobleDVRSecondActualEveryNativeRowExceptionalFrame K (v K) U t tτ hτ
  let s := actualNativePulledIdealGeneratorSection (j K) (J K) A a ha hA
  let s₀ := ambientCompatibleFrameSection (N K) H
    (pullbackOpenFrame (j K) A.val (J K).sheaf b)
  let E := originalActualWNamedNormalPairComparison K
  have hb : (J K).sheafι.app A.val
      (ambientCompatibleFrameSection (J K).sheaf A.val b)=a :=
    (original_actual_every_native_row_ambient_frame_included_values K (v K) U t tτ hτ).2
  have hs : s₀=s :=
    actual_native_regular_generator_frame_same_pulled_section (j K) (J K) A a ha hA b hb
  exact (congrArg (fun w : Γ(N K,H) => E.hom.app T.val ((N K).presheaf.map f.op w)) hs.symm).trans
    (original_Coble_W_named_normal_calibrated_row_restricted_value K i k U t tτ hτ T h₀ h₁ hEq)

end EPIPaperISexticProj.E0AlgebraicSpecialization
