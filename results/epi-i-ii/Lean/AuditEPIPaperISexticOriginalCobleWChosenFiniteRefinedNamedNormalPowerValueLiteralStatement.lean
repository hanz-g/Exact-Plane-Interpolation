import EPIPaperISexticOriginalCobleWNamedExceptionalPowerCalibratedRowValue
import EPIPaperISexticOriginalCobleWChosenFiniteRefinedCanonicalGraph

/-! Independent original finite literal proposition, no final proof. Same actual chosen Q.s/Q.t and all original finite domains. -/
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
private abbrev A₀ := originalCobleDVRActualEulerChosenFrame K
private abbrev Q := originalCobleDVRActualEulerChosenFiniteOrdered K
private abbrev U₀ := originalCobleDVRActualGammaAFrameUnitOpen K (A₀ K)
private abbrev r {U : (F K).affineOpens} (h : U≤U₀ K) (x : F K) (hx : x∈U.val)
    (t : actualReesIndex (I K (U₀ K))) := originalCobleDVRSecondNativeRestrictedIndex K (v K) h x hx t
private theorem ht {U : (F K).affineOpens} (h : U≤U₀ K) (x : F K) (hx : x∈U.val) :
    (r K h x hx (Q K).t).val=originalCobleDVRSecondAffineTau K (v K) U :=
  original_Coble_W_native_refined_row_tau_index K (v K) h x hx (Q K).t (Q K).ht

set_option maxRecDepth 1600 in
set_option linter.unusedVariables false in
def literal_original_Coble_W_chosen_finite_refined_named_normal_power_value_statement
    (n : ℕ) (i : ActualE0BranchIndex) {U : (F K).affineOpens}
    (h : U≤U₀ K) (x : F K) (hx : x∈U.val)
    (T : (W₀ K).affineOpens) (h₀ : T.val≤cell K 1 0)
    (h₁ : T.val≤(j K)⁻¹ᵁ (V K U (r K h x hx (Q K).s)).val) : Prop :=
    let t := r K h x hx (Q K).s
    let tτ := r K h x hx (Q K).t
    let A := V K U t
    let a := g K U t
    let ha := (eqs K U t tτ (ht K h x hx)).2.2.2.1
    let hA := (eqs K U t tτ (ht K h x hx)).2.1
    (originalActualWNamedExceptionalPowerComparison K n).hom.app T.val
      ((P K n).presheaf.map (homOfLE h₁).op
        (actualNativePulledIdealPowerGeneratorSection (j K) (J K) A a ha hA n)) =
      (nf K (2*(n:ℤ)) n).on (ULift.up (1:Fin 2),ULift.up (0:Fin 2)) T.val h₀

end EPIPaperISexticProj.E0AlgebraicSpecialization.Literal
