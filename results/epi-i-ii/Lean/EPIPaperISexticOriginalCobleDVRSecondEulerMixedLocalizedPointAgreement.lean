import EPIPaperISexticOriginalCobleDVRSecondEulerMixedLocalizedPointData
import EPIPaperICobleStandardBinaryEulerPointComparison
import EPIPaperICobleStandardBinaryAffineNormalizeIdentity

/-! The two actual point maps on the original mixed nonempty localized
τ-chart are the same morphism to the literal binary Proj. On finite
axis use identical rows; on reciprocal axis use the actual common
unit and inverse coordinate rows. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev Y := originalCobleDVRFirstGlued K (v K)
private abbrev G := OriginalCobleActualStrictTransform K
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev B (V : (Y K).affineOpens) := OriginalCobleDVRSecondCentreAffineRing K (v K) V
private abbrev H (V : (Y K).affineOpens) := standardBinaryChartRing (B K V) 0
private abbrev i := originalCobleDVRSecondCenterInclusion K (v K)
private abbrev W (b : Bool) := originalCobleDVRSecondEulerActualCommonBinaryOpen K b
private abbrev T₀ (b : Bool) := originalCobleDVRSecondEulerActualCommonPlaneOpen K b
private abbrev f (V : (Y K).affineOpens) := originalCobleDVRSecondAxisNativeToBinary K (v K) V
private abbrev π := originalCobleDVRFirstProjection K (v K)
private abbrev z (V : (Y K).affineOpens) : H K V :=
  TauCeti.MvPolynomial.awayXRatio (R := B K V) 0 1
variable (A : D K) (Q : OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A)
variable (P : OriginalCobleDVRActualGammaAReciprocalEulerOrderedData K A Q)
variable (b : Bool) (T : OriginalCobleDVRSecondPhysicalAxisChosenData K (v K) b)
variable (V : (Y K).affineOpens) (h₀ : V≤U K A) (h₁ : V≤T.r.U)
variable (x : G K) (hx : i K x∈V.val)
variable (hW : ⊤≤(f K V)⁻¹ᵁ W K b) (hT : V.val≤(π K)⁻¹ᵁ T₀ K b)
private abbrev m₀ := originalCobleDVRSecondEulerMixedReferencePointRingRead K A Q b T V h₀ h₁ x hx
private abbrev m₁ := originalCobleDVRSecondEulerMixedAxisPointRingRead K A Q b T V h₀ h₁ x hx
private abbrev δ₀ := originalCobleDVRActualGammaAFiniteEulerDelta K A
private abbrev δ₁ := originalCobleDVRSecondPhysicalAxisChosenShift K b T
private abbrev c := originalCobleDVRSecondPhysicalAxisChosenCorrection K b T

include P hW hT in
theorem originalCobleDVRSecondEulerMixedLocalizedPointAgreement :
    let _ : Algebra K (B K (U K A)) := (originalCobleDVRSecondCentreActualKRing K (v K) (U K A)).toAlgebra
    let _ : Algebra K (B K T.r.U) := (originalCobleDVRSecondCentreActualKRing K (v K) T.r.U).toAlgebra
    Spec.map (CommRingCat.ofHom (m₀ K A Q b T V h₀ h₁ x hx))≫standardBinaryChartArrow (B K (U K A)) 0≫
      (standardBinaryEulerChangeIso (B K (U K A)) (δ₀ K A)).hom≫standardBinaryScalarProjection K (B K (U K A)) =
    Spec.map (CommRingCat.ofHom (m₁ K A Q b T V h₀ h₁ x hx))≫standardBinaryChartArrow (B K T.r.U) 0≫
      (standardBinaryAffineNormalizeIso (B K T.r.U) T.a (c K b T)).hom≫
      (if b then standardBinaryEulerInfinityChangeIso (B K T.r.U) (δ₁ K b T)
        else standardBinaryEulerChangeIso (B K T.r.U) (δ₁ K b T)).hom≫standardBinaryScalarProjection K (B K T.r.U) := by
  let _ : Algebra K (B K (U K A)) := (originalCobleDVRSecondCentreActualKRing K (v K) (U K A)).toAlgebra
  let _ : Algebra K (B K T.r.U) := (originalCobleDVRSecondCentreActualKRing K (v K) T.r.U).toAlgebra
  let D₀ := B K (U K A)
  let D₁ := B K T.r.U
  let r₀ := m₀ K A Q b T V h₀ h₁ x hx
  let r₁ := m₁ K A Q b T V h₀ h₁ x hx
  obtain ⟨hW₀,hC,hRows⟩ := originalCobleDVRSecondEulerMixedLocalizedPointData K A Q P b T V h₀ h₁ x hx hW hT
  have hC' (k : K) :
      r₁ (algebraMap D₁ (H K T.r.U) (algebraMap K D₁ k)) =
      r₀ (algebraMap D₀ (H K (U K A)) (algebraMap K D₀ k)) := hC k
  have hOne : r₀ (algebraMap D₀ (H K (U K A)) 1)*r₀ (z K (U K A))-
      r₀ (algebraMap D₀ (H K (U K A)) 0)=r₀ (z K (U K A)) := by simp only [map_one,map_zero,one_mul,sub_zero]
  have hW' : IsUnit (r₀ (algebraMap D₀ (H K (U K A)) 1)*r₀ (z K (U K A))-
      r₀ (algebraMap D₀ (H K (U K A)) 0)) := (congrArg IsUnit hOne).mpr hW₀
  cases b
  · have h := standardBinaryFinitePoints_agree_of_true_same_rows K D₀ D₁ r₀ r₁
      (1 : D₀ˣ) T.a 0 (δ₀ K A) (c K false T) (δ₁ K false T)
      hC' hW' (hRows.1.trans hOne.symm) hRows.2
    simpa only [standardBinaryAffineNormalizeIso_one_zero,Category.id_comp,ite_eq_right Bool.false_ne_true] using h
  · obtain ⟨u,hL,hM⟩ := hRows
    let R₁ := OriginalCobleDVRSecondEulerMixedReferenceLocalization K A Q true T V h₀ h₁ x hx
    have h := standardBinaryEulerPoints_agree_of_true_common_rows K D₀ D₁ r₀ r₁
      (1 : D₀ˣ) T.a 0 (δ₀ K A) (c K true T) (δ₁ K true T) u
      hC' hW' (hL.trans (congrArg (fun z : R₁ => (u : R₁) *z) hOne.symm))
      (hM.trans (congrArg (fun z : R₁ => (u : R₁)*(1+r₀ (algebraMap D₀ (H K (U K A)) (δ₀ K A))*z)) hOne.symm))
    change Spec.map (CommRingCat.ofHom r₀)≫standardBinaryChartArrow D₀ 0≫
      (standardBinaryEulerChangeIso D₀ (δ₀ K A)).hom≫standardBinaryScalarProjection K D₀ =
      Spec.map (CommRingCat.ofHom r₁)≫standardBinaryChartArrow D₁ 0≫
        (standardBinaryAffineNormalizeIso D₁ T.a (c K true T)).hom≫
        (standardBinaryEulerInfinityChangeIso D₁ (δ₁ K true T)).hom≫standardBinaryScalarProjection K D₁
    simpa only [standardBinaryAffineNormalizeIso_one_zero,Category.id_comp] using h

end EPIPaperISexticProj.E0AlgebraicSpecialization
