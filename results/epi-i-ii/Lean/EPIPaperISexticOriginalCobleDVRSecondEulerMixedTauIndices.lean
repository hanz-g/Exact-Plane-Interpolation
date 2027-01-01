import EPIPaperISexticOriginalCobleDVRActualGammaAReciprocalEulerOrderedData
import EPIPaperISexticOriginalCobleDVRSecondPhysicalAxisChosen
import EPIPaperISexticOriginalCobleDVRActualGammaAFrameCommonDefsTau
import EPIPaperISexticOriginalCobleDVRSecondNativeRestrictedIndex

/-! On one actual nonempty common first affine, choose the τ index
from the physical axis pair, and restrict the actual finite and
reciprocal Γ_A indices and physical axis fixed F. Both τ's have
literally the same restriction, without any change of denominator. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory BiranII
open scoped AlgebraicGeometry
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev Y := originalCobleDVRFirstGlued K (v K)
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev I (V : (Y K).affineOpens) := (originalCobleDVRSecondCenter K (v K)).ideal V
private abbrev ρ {U V : (Y K).affineOpens} (h : V≤U) :=
  (originalCobleDVRSecondAffineRestriction K (v K) h).hom
private abbrev τ := originalCobleDVRActualGammaAFrameNativeTau K
private abbrev g (A : D K) := A.α*A.g+A.b*τ K
private abbrev L (A : D K) (V : (Y K).affineOpens) (h : V≤U K A) :=
  originalCobleDVRActualGammaAFrameCommonSection K A V h
private abbrev G := OriginalCobleActualStrictTransform K
private abbrev i := originalCobleDVRSecondCenterInclusion K (v K)

variable (A : D K) (Q : OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A)
variable (P : OriginalCobleDVRActualGammaAReciprocalEulerOrderedData K A Q)
variable (b : Bool) (T : OriginalCobleDVRSecondPhysicalAxisChosenData K (v K) b)
variable (V : (Y K).affineOpens) (h₀ : V≤U K A) (h₁ : V≤T.r.U)
variable (x : G K) (hx : i K x∈V.val)

abbrev originalCobleDVRSecondEulerMixedTauIndex : actualReesIndex (I K V) :=
  originalCobleDVRSecondNativeRestrictedIndex K (v K) h₁ (i K x) hx T.r.tτ
abbrev originalCobleDVRSecondEulerMixedFiniteIndex : actualReesIndex (I K V) :=
  originalCobleDVRSecondNativeRestrictedIndex K (v K) h₀ (i K x) hx Q.s
abbrev originalCobleDVRSecondEulerMixedReciprocalIndex : actualReesIndex (I K V) :=
  originalCobleDVRSecondNativeRestrictedIndex K (v K) h₀ (i K x) hx P.s
abbrev originalCobleDVRSecondEulerMixedAxisIndex : actualReesIndex (I K V) :=
  originalCobleDVRSecondNativeRestrictedIndex K (v K) h₁ (i K x) hx T.r.tg

theorem originalCobleDVRSecondEulerMixedTauIndex_read :
    (originalCobleDVRSecondEulerMixedTauIndex K b T V h₁ x hx).val=
      originalCobleDVRSecondAffineTau K (v K) V :=
  (congrArg (ρ K h₁) T.r.tau_eq).trans
    (originalCobleDVRSecondAffineTau_actual_restriction K (v K) h₁)

theorem originalCobleDVRSecondEulerMixedTauIndex_reference :
    ρ K h₀ Q.t.val=(originalCobleDVRSecondEulerMixedTauIndex K b T V h₁ x hx).val :=
  (congrArg (ρ K h₀) Q.ht).trans
    ((originalCobleDVRSecondAffineTau_actual_restriction K (v K) h₀).trans
      (originalCobleDVRSecondEulerMixedTauIndex_read K b T V h₁ x hx).symm)

theorem originalCobleDVRSecondEulerMixedTauIndex_frame :
    (originalCobleDVRSecondEulerMixedTauIndex K b T V h₁ x hx).val=L K A V h₀ (τ K) :=
  (originalCobleDVRSecondEulerMixedTauIndex_read K b T V h₁ x hx).trans
    (originalCobleDVRActualGammaAFrameCommon_actual_tau_read K A V h₀).symm

theorem originalCobleDVRSecondEulerMixedFiniteIndex_frame :
    (originalCobleDVRSecondEulerMixedFiniteIndex K A Q V h₀ x hx).val=L K A V h₀ (g K A) :=
  congrArg (ρ K h₀) Q.hs

theorem originalCobleDVRSecondEulerMixedReciprocalIndex_frame :
    (originalCobleDVRSecondEulerMixedReciprocalIndex K A Q P V h₀ x hx).val=
      L K A V h₀ (A.y^4*g K A+A.y^2*τ K) :=
  congrArg (ρ K h₀) P.hs

end EPIPaperISexticProj.E0AlgebraicSpecialization
