import EPIPaperISexticOriginalCobleDVRSecondEulerMixedNativePointRead

/-! Actual common localized point reads on the nonempty principal open
of the original mixed native τ chart. Native row equality and the
actual K scalar survive this *same* localization. -/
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
private abbrev i := originalCobleDVRSecondCenterInclusion K (v K)
private abbrev W (b : Bool) := originalCobleDVRSecondEulerActualCommonBinaryOpen K b
private abbrev T₀ (b : Bool) := originalCobleDVRSecondEulerActualCommonPlaneOpen K b
private abbrev f (V : (Y K).affineOpens) := originalCobleDVRSecondAxisNativeToBinary K (v K) V
private abbrev π := originalCobleDVRFirstProjection K (v K)
private abbrev k (b : Bool) : Fin 2 := if b then 0 else 1
private abbrev z (V : (Y K).affineOpens) : H K V :=
  TauCeti.MvPolynomial.awayXRatio (R := B K V) 0 1
variable (A : D K) (Q : OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A)
variable (P : OriginalCobleDVRActualGammaAReciprocalEulerOrderedData K A Q)
variable (b : Bool) (T : OriginalCobleDVRSecondPhysicalAxisChosenData K (v K) b)
variable (V : (Y K).affineOpens) (h₀ : V≤U K A) (h₁ : V≤T.r.U)
variable (x : G K) (hx : i K x∈V.val)
variable (hW : ⊤≤(f K V)⁻¹ᵁ W K b) (hT : V.val≤(π K)⁻¹ᵁ T₀ K b)
private abbrev t := originalCobleDVRSecondEulerMixedTauIndex K b T V h₁ x hx
private abbrev N := nativeExceptionalChartRing (I K V) (t K b T V h₁ x hx)
private abbrev e := nativeExceptionalChartBase (I K V) (t K b T V h₁ x hx)
private abbrev L := OriginalCobleDVRSecondEulerMixedReferenceLocalization K A Q b T V h₀ h₁ x hx
private abbrev ℓ : N K b T V h₁ x hx →+* L K A Q b T V h₀ h₁ x hx := algebraMap _ _
private abbrev k₀ := originalCobleDVRSecondEulerMixedReferenceRingRead K A Q b T V h₀ h₁ x hx
private abbrev k₁ := originalCobleDVRSecondEulerMixedAxisRingRead K b T V h₁ x hx
private abbrev w := originalCobleDVRSecondEulerMixedReferenceRatio K A Q b T V h₀ h₁ x hx
private abbrev r := originalCobleDVRSecondEulerMixedAxisNormalizedRatio K b T V h₁ x hx hW

abbrev originalCobleDVRSecondEulerMixedReferencePointRingRead :=
  (ℓ K A Q b T V h₀ h₁ x hx).comp (k₀ K A Q b T V h₀ h₁ x hx)
abbrev originalCobleDVRSecondEulerMixedAxisPointRingRead :=
  (ℓ K A Q b T V h₀ h₁ x hx).comp (k₁ K b T V h₁ x hx)

include P hW hT in
theorem originalCobleDVRSecondEulerMixedLocalizedPointData :
    let m₀ := originalCobleDVRSecondEulerMixedReferencePointRingRead K A Q b T V h₀ h₁ x hx
    let m₁ := originalCobleDVRSecondEulerMixedAxisPointRingRead K A Q b T V h₀ h₁ x hx
    let w₀ := m₀ (z K (U K A))
    let r₁ := m₁ (algebraMap (B K T.r.U) (H K T.r.U) (T.a : B K T.r.U))*m₁ (z K T.r.U)-
      m₁ (algebraMap (B K T.r.U) (H K T.r.U) (originalCobleDVRSecondPhysicalAxisChosenCorrection K b T))
    let δ₀ := m₀ (algebraMap (B K (U K A)) (H K (U K A)) (originalCobleDVRActualGammaAFiniteEulerDelta K A))
    let δ₁ := m₁ (algebraMap (B K T.r.U) (H K T.r.U) (originalCobleDVRSecondPhysicalAxisChosenShift K b T))
    IsUnit w₀ ∧
    (∀ c : K, m₁ (algebraMap (B K T.r.U) (H K T.r.U) (originalCobleDVRSecondCentreActualKRing K (v K) T.r.U c)) =
      m₀ (algebraMap (B K (U K A)) (H K (U K A)) (originalCobleDVRSecondCentreActualKRing K (v K) (U K A) c))) ∧
    (if b then ∃ u : (L K A Q b T V h₀ h₁ x hx)ˣ,
      δ₁*r₁-1=(u : L K A Q b T V h₀ h₁ x hx)*w₀ ∧
      r₁=(u : L K A Q b T V h₀ h₁ x hx)*(1+δ₀*w₀) else r₁=w₀ ∧ δ₁=δ₀) := by
  let m := ℓ K A Q b T V h₀ h₁ x hx
  let m₀ := originalCobleDVRSecondEulerMixedReferencePointRingRead K A Q b T V h₀ h₁ x hx
  let m₁ := originalCobleDVRSecondEulerMixedAxisPointRingRead K A Q b T V h₀ h₁ x hx
  let w₀ := m₀ (z K (U K A))
  let r₁ := m₁ (algebraMap (B K T.r.U) (H K T.r.U) (T.a : B K T.r.U))*m₁ (z K T.r.U)-
      m₁ (algebraMap (B K T.r.U) (H K T.r.U) (originalCobleDVRSecondPhysicalAxisChosenCorrection K b T))
  let δ₀ := m₀ (algebraMap (B K (U K A)) (H K (U K A)) (originalCobleDVRActualGammaAFiniteEulerDelta K A))
  let δ₁ := m₁ (algebraMap (B K T.r.U) (H K T.r.U) (originalCobleDVRSecondPhysicalAxisChosenShift K b T))
  let Y := e K b T V h₁ x hx (originalCobleDVRSecondAxisNativePolyRead K (v K) V (W K b) hW 1
      (originalCobleDVRSecondEulerActualCommonBinaryOpen_le_Z K b) Polynomial.X)
  let X := e K b T V h₁ x hx (originalCobleDVRSecondAxisNativePolyRead K (v K) V (W K b) hW 0
      (originalCobleDVRSecondEulerActualCommonBinaryOpen_le_X K b) Polynomial.X)
  have hw : w₀=m (w K A Q b T V h₀ h₁ x hx) :=
    congrArg m (originalCobleDVRSecondEulerMixedReferenceRingRead_ratio K A Q b T V h₀ h₁ x hx)
  have hr : r₁=m (r K b T V h₁ x hx hW) := by
    let k := k₁ K b T V h₁ x hx
    let a := k (algebraMap (B K T.r.U) (H K T.r.U) (T.a : B K T.r.U))
    let z₁ := k (z K T.r.U)
    let c := k (algebraMap (B K T.r.U) (H K T.r.U) (originalCobleDVRSecondPhysicalAxisChosenCorrection K b T))
    have h : a*z₁-c=r K b T V h₁ x hx hW :=
      originalCobleDVRSecondEulerMixedAxisRingRead_normalized_ratio K b T V h₁ x hx hW
    change m a*m z₁-m c=m (r K b T V h₁ x hx hW)
    exact (congrArg (fun t => t-m c) (map_mul m a z₁).symm).trans
      ((map_sub m (a*z₁) c).symm.trans (congrArg m h))
  have hd₀ : δ₀=m (Y^2) :=
    congrArg m (originalCobleDVRSecondEulerMixedReferenceRingRead_shift K A Q b T V h₀ h₁ x hx hW)
  have hd₁ : δ₁=m (if b then X^2 else Y^2) := by
    have h := congrArg m (originalCobleDVRSecondEulerMixedAxisRingRead_shift K b T V h₁ x hx hW)
    cases b
    · exact h
    · exact h
  have hC (c : K) := congrArg m (originalCobleDVRSecondEulerMixedRingRead_same_K K A Q b T V h₀ h₁ x hx c)
  have hU : IsUnit w₀ := (congrArg IsUnit hw).mpr
    (IsLocalization.Away.algebraMap_isUnit (S := L K A Q b T V h₀ h₁ x hx) (w K A Q b T V h₀ h₁ x hx))
  have H := originalCobleDVRSecondEulerMixedNativeRows K A Q P b T V h₀ h₁ x hx hW hT
  refine ⟨hU,hC,?_⟩
  cases b
  · change r K false T V h₁ x hx hW=w K A Q false T V h₀ h₁ x hx at H
    exact ⟨hr.trans ((congrArg m H).trans hw.symm),hd₁.trans hd₀.symm⟩
  · have hScale : IsUnit (m (Y^2)) := H.2.2.map m
    let u := hScale.unit
    have hu : (u : L K A Q true T V h₀ h₁ x hx)=m (Y^2) := hScale.unit_spec
    have hw₀ : X^2*r K true T V h₁ x hx hW-1=Y^2*w K A Q true T V h₀ h₁ x hx := H.1
    have hr₁ : r K true T V h₁ x hx hW=Y^2*(1+Y^2*w K A Q true T V h₀ h₁ x hx) := H.2.1
    refine ⟨u,?_,?_⟩
    · change δ₁*r₁-1=(u : L K A Q true T V h₀ h₁ x hx)*w₀
      have hd : δ₁=m (X^2) := hd₁
      calc
        _ = m (X^2)*m (r K true T V h₁ x hx hW)-1 :=
          congrArg (fun z => z-1) (congrArg₂ (·*·) hd hr)
        _ = m (X^2*r K true T V h₁ x hx hW-1) :=
          ((map_sub m (X^2*r K true T V h₁ x hx hW) 1).trans
            (congrArg₂ (·-·) (map_mul m (X^2) (r K true T V h₁ x hx hW)) (map_one m))).symm
        _ = m (Y^2*w K A Q true T V h₀ h₁ x hx) := congrArg m hw₀
        _ = _ := (map_mul m _ _).trans (congrArg₂ (·*·) hu.symm hw.symm)
    · change r₁=(u : L K A Q true T V h₀ h₁ x hx)*(1+δ₀*w₀)
      calc
        _ = m (r K true T V h₁ x hx hW) := hr
        _ = m (Y^2*(1+Y^2*w K A Q true T V h₀ h₁ x hx)) := congrArg m hr₁
        _ = m (Y^2)*(1+m (Y^2)*m (w K A Q true T V h₀ h₁ x hx)) := by
          rw [map_mul,map_add,map_one,map_mul]
        _ = _ := congrArg₂ (·*·) hu.symm
          (congrArg (fun z => 1+z) (congrArg₂ (·*·) hd₀.symm hw.symm))

end EPIPaperISexticProj.E0AlgebraicSpecialization
