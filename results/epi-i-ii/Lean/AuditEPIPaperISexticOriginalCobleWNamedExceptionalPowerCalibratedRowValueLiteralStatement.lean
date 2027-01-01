import EPIPaperISexticOriginalCobleWNamedExceptionalPowerComparisonData
import EPIPaperISexticOriginalCobleWNamedNormalCalibratedRowActualGeneratorValue
/-! Independent full original row proposition, constructed from original
literal source before the row proof. Same original actual
geometric binders plus field/instances and exact hEq, no raw theorem copy. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization.Literal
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
private abbrev P (n : ℕ) := (pullback (j K)).obj ((J K)^n).sheaf
private abbrev L := originalActualEulerSeamPositiveLine K
private abbrev pz := originalCobleDVRSecondActualEulerProjection K
private abbrev Qn (n : ℕ) := originalCobleWNamedBidegreeLine K (v K) (pz K) (2*(n:ℤ)) n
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
set_option linter.unusedVariables false in
def literal_original_Coble_W_named_exceptional_power_calibrated_row_restricted_value_statement
    (n : ℕ) (i k : Fin 2) (U : (F K).affineOpens) (t tτ : actualReesIndex (I K U))
    (hτ : tτ.val=originalCobleDVRSecondAffineTau K (v K) U)
    (T : (W₀ K).affineOpens) (h₀ : T.val≤cell K i k)
    (h₁ : T.val≤(j K)⁻¹ᵁ (V K U t).val)
    (hEq : (W₀ K).presheaf.map (homOfLE h₁).op ((j K).app (V K U t).val (z K U t tτ)) =
      (W₀ K).presheaf.map (homOfLE h₀).op (originalActualEulerSeamCanonicalGenerator K i k)) : Prop :=
    let A := V K U t
    let a := g K U t
    let ha := (eqs K U t tτ hτ).2.2.2.1
    let hA := (eqs K U t tτ hτ).2.1
    (originalActualWNamedExceptionalPowerComparison K n).hom.app T.val
      ((P K n).presheaf.map (homOfLE h₁).op
        (actualNativePulledIdealPowerGeneratorSection (j K) (J K) A a ha hA n)) =
      (nf K (2*(n:ℤ)) n).on (ULift.up i,ULift.up k) T.val h₀

end EPIPaperISexticProj.E0AlgebraicSpecialization.Literal
