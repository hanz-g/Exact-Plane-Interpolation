import EPIPaperISexticOriginalCobleWActualOffARowRestrictedPencil
import EPIPaperISexticOriginalCobleWActualMixedAxisDeltaLift
import EPIPaperISexticOriginalCobleDVRSecondEulerActualMixedAxisConormal

/-! An arbitrary actual off-A native row on the true same smaller
first-affine is precisely the Γ_A normalized Euler pencil class.
The three coefficient lifts are actual, and the original mixed
coframe equality on that physical affine is consumed literally. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev Y := originalCobleDVRFirstGlued K (v K)
private abbrev A := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (F : A K) := originalCobleDVRActualGammaAFrameUnitOpen K F
private abbrev D (V : (Y K).affineOpens) := OriginalCobleDVRSecondCentreAffineRing K (v K) V
private abbrev I (V : (Y K).affineOpens) := (originalCobleDVRSecondCenter K (v K)).ideal V
private abbrev q (V : (Y K).affineOpens) := Ideal.Quotient.mk (I K V)
private abbrev ρ {U V : (Y K).affineOpens} (h : V≤U) := (originalCobleDVRSecondAffineRestriction K (v K) h).hom
private abbrev φ {U V : (Y K).affineOpens} (h : V≤U) := originalCobleDVRSecondNativeCentreRestriction K (v K) h
private abbrev T (b : Bool) := OriginalCobleDVRSecondPhysicalAxisChosenData K (v K) b
private abbrev W (b : Bool) := originalCobleDVRSecondEulerActualCommonBinaryOpen K b
private abbrev f (V : (Y K).affineOpens) := originalCobleDVRSecondAxisNativeToBinary K (v K) V
private abbrev k (b : Bool) : Fin 2 := if b then 0 else 1
private abbrev L (F : A K) (V : (Y K).affineOpens) (h₀ : V≤U K F) :=
  originalCobleDVRActualGammaAFrameCommonSection K F V h₀
private abbrev τ := originalCobleDVRActualGammaAFrameNativeTau K
private abbrev g (F : A K) := F.α*F.g+F.b*τ K
private abbrev c (b : Bool) (S : T K b) := (originalCobleDVRSecondPhysicalAxisChosenRead K (v K) b S)
  (originalCobleDVRSecondAxisEulerNumerator K b)*(↑(S.d⁻¹) : D K S.r.U)

abbrev originalCobleWActualGammaACommonResidual (F : A K) (b : Bool) (V : (Y K).affineOpens)
    (h₀ : V≤U K F) : Γ(Y K,V.val) :=
  if b then L K F V h₀ (F.y^4*g K F+F.y^2*τ K) else L K F V h₀ (g K F)

abbrev originalCobleWActualGammaACommonPencil (F : A K) (b : Bool) (i : Fin 2)
    (V : (Y K).affineOpens) (h₀ : V≤U K F) : Γ(Y K,V.val) :=
  nativeEulerNormalizedPencilRow b i (originalCobleDVRSecondAffineTau K (v K) V)
    (originalCobleWActualGammaACommonResidual K F b V h₀) 1 0
    (originalCobleWActualMixedAxisDeltaLift K F b V h₀)

set_option maxRecDepth 1600 in
theorem original_Coble_W_actual_offA_row_same_GammaA_common_pencil
    (F : A K) (b : Bool) (S : T K b) (i : Fin 2) (R : OriginalCobleWActualOffARow K b S i)
    (V : (Y K).affineOpens) (h₀ : V≤U K F) (h₁ : V≤S.r.U)
    (hW : ⊤≤(f K V)⁻¹ᵁ W K b)
    (hT : V.val≤(originalCobleDVRFirstProjection K (v K))⁻¹ᵁ originalCobleDVRSecondEulerActualCommonPlaneOpen K b) :
    ρ K h₁ R.index.val-originalCobleWActualGammaACommonPencil K F b i V h₀∈(I K V)^2 := by
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (φ K h₁ (S.a : D K S.r.U))
  obtain ⟨c',hc⟩ := Ideal.Quotient.mk_surjective (φ K h₁ (c K b S))
  let δ := originalCobleWActualMixedAxisDeltaLift K F b V h₀
  let t := originalCobleDVRSecondAffineTau K (v K) V
  let s := ρ K h₁ S.r.tg.val
  let G := originalCobleWActualGammaACommonResidual K F b V h₀
  have hδ := original_Coble_W_actual_mixed_axis_delta_lift_read K F b S V h₀ h₁ hW
  have ht : ρ K h₁ S.r.tτ.val=t :=
    (congrArg (ρ K h₁) S.r.tau_eq).trans (originalCobleDVRSecondAffineTau_actual_restriction K (v K) h₁)
  have h₁' := original_Coble_W_actual_offA_row_restricted_normalized_pencil K b S i R V h₁ a c' δ ha hc hδ
  have hR : ρ K h₁ R.index.val-nativeEulerNormalizedPencilRow b i t s a c' δ∈(I K V)^2 :=
    (congrArg (fun z => ρ K h₁ R.index.val-nativeEulerNormalizedPencilRow b i z s a c' δ∈(I K V)^2) ht).mp h₁'
  have hc' := (originalCobleDVRSecondPhysicalAxis_restricted_correction_and_coordinate K (v K) b S V h₁
    (W K b) hW (commonBinaryOpen_le_axis K b)).1
  have hCG : G-(a*s-c'*t)∈(I K V)^2 :=
    originalCobleDVRSecondEuler_actual_mixed_axis_conormal K F b S V h₀ h₁ hW hT a c' ha (hc.trans hc')
  have hG : (a*s-c'*t)-G∈(I K V)^2 := by
    have he : (a*s-c'*t)-G=-(G-(a*s-c'*t)) := by ring
    rw [he]
    exact ((I K V)^2).neg_mem hCG
  have hp := actual_native_Euler_pencil_conormal_replacement (I K V) b i t s a c' δ G hG
  have he : ρ K h₁ R.index.val-nativeEulerNormalizedPencilRow b i t G 1 0 δ =
      (ρ K h₁ R.index.val-nativeEulerNormalizedPencilRow b i t s a c' δ)+
        (nativeEulerNormalizedPencilRow b i t s a c' δ-nativeEulerNormalizedPencilRow b i t G 1 0 δ) := by ring
  change ρ K h₁ R.index.val-nativeEulerNormalizedPencilRow b i t G 1 0 δ∈(I K V)^2
  rw [he]
  exact ((I K V)^2).add_mem hR hp
end EPIPaperISexticProj.E0AlgebraicSpecialization
