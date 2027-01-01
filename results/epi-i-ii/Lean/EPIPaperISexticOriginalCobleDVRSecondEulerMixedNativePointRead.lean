import EPIPaperISexticOriginalCobleDVRSecondEulerMixedNativeLocalization
import EPIPaperISexticOriginalCobleDVRSecondWOrderedCommonTauRingRead

/-! Both actual larger ordered binary chart ring reads land in the
literal common native τ ring. This retains the actual relative
coefficient, normalization unit, Euler shift, and K scalar. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev Y := originalCobleDVRFirstGlued K (v K)
private abbrev G := OriginalCobleActualStrictTransform K
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev I (V : (Y K).affineOpens) := (originalCobleDVRSecondCenter K (v K)).ideal V
private abbrev B (V : (Y K).affineOpens) := OriginalCobleDVRSecondCentreAffineRing K (v K) V
private abbrev H (V : (Y K).affineOpens) := standardBinaryChartRing (B K V) 0
private abbrev q (V : (Y K).affineOpens) := Ideal.Quotient.mk (I K V)
private abbrev i := originalCobleDVRSecondCenterInclusion K (v K)
private abbrev W (b : Bool) := originalCobleDVRSecondEulerActualCommonBinaryOpen K b
private abbrev f (V : (Y K).affineOpens) := originalCobleDVRSecondAxisNativeToBinary K (v K) V
private abbrev k (b : Bool) : Fin 2 := if b then 0 else 1
private abbrev z (V : (Y K).affineOpens) : H K V :=
  TauCeti.MvPolynomial.awayXRatio (R := B K V) 0 1
variable (A : D K) (Q : OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A)
variable (b : Bool) (T : OriginalCobleDVRSecondPhysicalAxisChosenData K (v K) b)
variable (V : (Y K).affineOpens) (h₀ : V≤U K A) (h₁ : V≤T.r.U)
variable (x : G K) (hx : i K x∈V.val) (hW : ⊤≤(f K V)⁻¹ᵁ W K b)
private abbrev t := originalCobleDVRSecondEulerMixedTauIndex K b T V h₁ x hx
private abbrev s := originalCobleDVRSecondEulerMixedFiniteIndex K A Q V h₀ x hx
private abbrev F := originalCobleDVRSecondEulerMixedAxisIndex K b T V h₁ x hx
private abbrev N := nativeExceptionalChartRing (I K V) (t K b T V h₁ x hx)
private abbrev e := nativeExceptionalChartBase (I K V) (t K b T V h₁ x hx)
private abbrev ht := originalCobleDVRSecondEulerMixedTauIndex_reference K A Q b T V h₀ h₁ x hx

abbrev originalCobleDVRSecondEulerMixedReferenceRingRead : H K (U K A) →+* N K b T V h₁ x hx :=
  originalCobleDVRSecondWOrderedCommonTauRingRead K (v K) h₀ Q.t Q.s Q.R (t K b T V h₁ x hx)
    (ht K A Q b T V h₀ h₁ x hx)

abbrev originalCobleDVRSecondEulerMixedAxisRingRead : H K T.r.U →+* N K b T V h₁ x hx :=
  originalCobleDVRSecondWOrderedCommonTauRingRead K (v K) h₁ T.r.tτ T.r.tg T.R (t K b T V h₁ x hx) rfl

private abbrev k₀ := originalCobleDVRSecondEulerMixedReferenceRingRead K A Q b T V h₀ h₁ x hx
private abbrev k₁ := originalCobleDVRSecondEulerMixedAxisRingRead K b T V h₁ x hx

theorem originalCobleDVRSecondEulerMixedReferenceRingRead_ratio :
    k₀ K A Q b T V h₀ h₁ x hx (z K (U K A)) =
      originalCobleDVRSecondEulerMixedReferenceRatio K A Q b T V h₀ h₁ x hx :=
  originalCobleDVRSecondWOrderedCommonTauRingRead_ratio K (v K) h₀ Q.t Q.s Q.R (t K b T V h₁ x hx)
    (ht K A Q b T V h₀ h₁ x hx) (s K A Q V h₀ x hx) rfl

theorem originalCobleDVRSecondEulerMixedRingRead_same_K (c : K) :
    k₁ K b T V h₁ x hx (algebraMap (B K T.r.U) (H K T.r.U)
      (originalCobleDVRSecondCentreActualKRing K (v K) T.r.U c)) =
    k₀ K A Q b T V h₀ h₁ x hx (algebraMap (B K (U K A)) (H K (U K A))
      (originalCobleDVRSecondCentreActualKRing K (v K) (U K A) c)) :=
  (originalCobleDVRSecondWOrderedCommonTauRingRead_K K (v K) h₁ T.r.tτ T.r.tg T.R
    (t K b T V h₁ x hx) rfl c).trans
    (originalCobleDVRSecondWOrderedCommonTauRingRead_K K (v K) h₀ Q.t Q.s Q.R
      (t K b T V h₁ x hx) (ht K A Q b T V h₀ h₁ x hx) c).symm

abbrev originalCobleDVRSecondPhysicalAxisChosenCorrection :=
  (originalCobleDVRSecondPhysicalAxisChosenRead K (v K) b T)
    (originalCobleDVRSecondAxisEulerNumerator K b)*(↑(T.d⁻¹) : B K T.r.U)

abbrev originalCobleDVRSecondPhysicalAxisChosenShift :=
  ((originalCobleDVRSecondPhysicalAxisChosenRead K (v K) b T) Polynomial.X)^2

theorem originalCobleDVRSecondEulerMixedAxisRingRead_normalized_ratio :
    k₁ K b T V h₁ x hx (algebraMap (B K T.r.U) (H K T.r.U) (T.a : B K T.r.U))*
      k₁ K b T V h₁ x hx (z K T.r.U) -
      k₁ K b T V h₁ x hx (algebraMap (B K T.r.U) (H K T.r.U)
        (originalCobleDVRSecondPhysicalAxisChosenCorrection K b T)) =
      originalCobleDVRSecondEulerMixedAxisNormalizedRatio K b T V h₁ x hx hW := by
  let t' := t K b T V h₁ x hx
  have hC (c : B K T.r.U) := originalCobleDVRSecondWOrderedCommonTauRingRead_coeff K (v K) h₁
    T.r.tτ T.r.tg T.R t' rfl c
  have hr := originalCobleDVRSecondWOrderedCommonTauRingRead_ratio K (v K) h₁
    T.r.tτ T.r.tg T.R t' rfl (F K b T V h₁ x hx) rfl
  obtain ⟨hc,_⟩ := originalCobleDVRSecondPhysicalAxis_restricted_correction_and_coordinate K (v K)
    b T V h₁ (W K b) hW (commonBinaryOpen_le_axis K b)
  change k₁ K b T V h₁ x hx (algebraMap (B K T.r.U) (H K T.r.U) (T.a : B K T.r.U))*
    k₁ K b T V h₁ x hx (z K T.r.U)-
    k₁ K b T V h₁ x hx (algebraMap (B K T.r.U) (H K T.r.U)
      (originalCobleDVRSecondPhysicalAxisChosenCorrection K b T))=_
  exact congrArg₂ (· - ·) (congrArg₂ (· * ·) (hC _) hr)
    ((hC _).trans (congrArg (e K b T V h₁ x hx) hc))

theorem originalCobleDVRSecondEulerMixedAxisRingRead_shift :
    k₁ K b T V h₁ x hx (algebraMap (B K T.r.U) (H K T.r.U)
      (originalCobleDVRSecondPhysicalAxisChosenShift K b T)) =
      (e K b T V h₁ x hx (originalCobleDVRSecondAxisNativePolyRead K (v K) V (W K b) hW (k b) (commonBinaryOpen_le_axis K b)
        Polynomial.X))^2 := by
  obtain ⟨_,hδ⟩ := originalCobleDVRSecondPhysicalAxis_restricted_correction_and_coordinate K (v K)
    b T V h₁ (W K b) hW (commonBinaryOpen_le_axis K b)
  let β := e K b T V h₁ x hx
  exact (originalCobleDVRSecondWOrderedCommonTauRingRead_coeff K (v K) h₁
    T.r.tτ T.r.tg T.R (t K b T V h₁ x hx) rfl _).trans
      ((congrArg β hδ).trans (map_pow β _ _))

theorem originalCobleDVRSecondEulerMixedReferenceRingRead_shift :
    k₀ K A Q b T V h₀ h₁ x hx (algebraMap (B K (U K A)) (H K (U K A))
      (originalCobleDVRActualGammaAFiniteEulerDelta K A)) =
      (e K b T V h₁ x hx (originalCobleDVRSecondAxisNativePolyRead K (v K) V (W K b) hW 1
        (originalCobleDVRSecondEulerActualCommonBinaryOpen_le_Z K b) Polynomial.X))^2 := by
  obtain ⟨_,_,hy,_,_,_⟩ := originalCobleDVRActualGammaA_same_frame_common_euler_rows K A V h₀ (W K b) hW
    (originalCobleDVRSecondEulerActualCommonBinaryOpen_le_X K b)
    (originalCobleDVRSecondEulerActualCommonBinaryOpen_le_Z K b)
  let β := e K b T V h₁ x hx
  let ρ := (originalCobleDVRSecondAffineRestriction K (v K) h₀).hom
  let y := originalCobleDVRActualGammaAFrameUnitSection K A A.y
  let Y := originalCobleDVRSecondAxisNativePolyRead K (v K) V (W K b) hW 1
    (originalCobleDVRSecondEulerActualCommonBinaryOpen_le_Z K b) Polynomial.X
  have hδ : originalCobleDVRSecondNativeCentreRestriction K (v K) h₀
      (originalCobleDVRActualGammaAFiniteEulerDelta K A)=Y^2 :=
    (originalCobleDVRSecondNativeCentreRestriction_mk K (v K) h₀ (y^2)).trans
      ((congrArg (q K V) (map_pow ρ y 2)).trans
        ((map_pow (q K V) (ρ y) 2).trans (congrArg (·^2) hy)))
  exact (originalCobleDVRSecondWOrderedCommonTauRingRead_coeff K (v K) h₀ Q.t Q.s Q.R
    (t K b T V h₁ x hx) (ht K A Q b T V h₀ h₁ x hx) _).trans
      ((congrArg β hδ).trans (map_pow β _ _))

end EPIPaperISexticProj.E0AlgebraicSpecialization
