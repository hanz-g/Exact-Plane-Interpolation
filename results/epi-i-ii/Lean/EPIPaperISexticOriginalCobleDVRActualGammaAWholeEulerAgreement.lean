import EPIPaperISexticOriginalCobleDVRActualGammaAWholeTauPointArrows
import EPIPaperICobleStandardBinaryEulerPointComparison
import EPIPaperICobleStandardBinaryAffineNormalizeIdentity

/-! The finite and reciprocal Euler maps on the *whole same Γ_A
restriction of the actual W* agree. The equality is checked on the
genuine nonempty native τ localization by the exact common row unit,
and then promoted to the actual scheme morphism using its integral
dense-open detection. No whole W projection is claimed yet. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev B (A : D K) := OriginalCobleDVRSecondCentreAffineRing K (v K) (U K A)
private abbrev H (A : D K) := standardBinaryChartRing (B K A) 0
private abbrev Q₀ (A : D K) := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A
private abbrev L (A : D K) (Q : Q₀ K A) := OriginalCobleDVRActualGammaAWholeTauLocalization K A Q
private abbrev access (A : D K) (Q : Q₀ K A) := originalCobleDVRActualGammaAWholeTauDenseAccess K A Q

theorem originalCobleDVRActualGammaA_whole_finite_reciprocal_Euler_agree
    (A : D K) (Q : Q₀ K A) (P : OriginalCobleDVRActualGammaAReciprocalEulerOrderedData K A Q) :
    originalCobleDVRActualGammaAFiniteEulerProjection K A Q =
      originalCobleDVRActualGammaAReciprocalEulerProjection K A Q P := by
  let _ : Algebra K (B K A) := (originalCobleDVRSecondCentreActualKRing K (v K) (U K A)).toAlgebra
  let k₀ := originalCobleDVRActualGammaAWholeTauPointRingMap K A Q Q.s Q.R
  let k₁ := originalCobleDVRActualGammaAWholeTauPointRingMap K A Q P.s P.R
  let z : H K A := TauCeti.MvPolynomial.awayXRatio (R := B K A) 0 1
  let δ₀ := originalCobleDVRActualGammaAFiniteEulerDelta K A
  let δ₁ := originalCobleDVRActualGammaAReciprocalEulerDelta K A
  let W₀ := k₀ (algebraMap (B K A) (H K A) 1)*k₀ z-k₀ (algebraMap (B K A) (H K A) 0)
  let W₁ := k₁ (algebraMap (B K A) (H K A) 1)*k₁ z-k₁ (algebraMap (B K A) (H K A) 0)
  have hW₀ : W₀=k₀ z := by
    change k₀ (algebraMap (B K A) (H K A) 1)*k₀ z-k₀ (algebraMap (B K A) (H K A) 0)=_
    simp only [map_one,map_zero,one_mul,sub_zero]
  have hW₁ : W₁=k₁ z := by
    change k₁ (algebraMap (B K A) (H K A) 1)*k₁ z-k₁ (algebraMap (B K A) (H K A) 0)=_
    simp only [map_one,map_zero,one_mul,sub_zero]
  obtain ⟨u,_,hW,hL,hM,hC⟩ := originalCobleDVRActualGammaAWholeTauPointData K A Q P
  have hw : IsUnit W₀ := (congrArg IsUnit hW₀).mpr hW
  have hhL : k₁ (algebraMap (B K A) (H K A) δ₁)*W₁-1=(u : L K A Q)*W₀ := by
    rw [hW₀,hW₁]
    exact hL
  have hhM : W₁=(u : L K A Q)*(1+k₀ (algebraMap (B K A) (H K A) δ₀)*W₀) := by
    rw [hW₀,hW₁]
    exact hM
  have hhC (c : K) : k₁ (algebraMap (B K A) (H K A) (algebraMap K (B K A) c))=
      k₀ (algebraMap (B K A) (H K A) (algebraMap K (B K A) c)) := hC _
  have h := standardBinaryEulerPoints_agree_of_true_common_rows K (B K A) (B K A)
    k₀ k₁ 1 1 0 δ₀ 0 δ₁ u hhC hw hhL hhM
  have hf := originalCobleDVRActualGammaAWholeTauPointArrow_finite K A Q
  have hr := originalCobleDVRActualGammaAWholeTauPointArrow_reciprocal K A Q P
  have h' : access K A Q≫originalCobleDVRActualGammaAFiniteEulerProjection K A Q =
      access K A Q≫originalCobleDVRActualGammaAReciprocalEulerProjection K A Q P := by
    rw [hf,hr]
    change Spec.map (CommRingCat.ofHom k₀)≫standardBinaryChartArrow (B K A) 0≫
      (standardBinaryEulerChangeIso (B K A) δ₀).hom≫standardBinaryScalarProjection K (B K A)=
      Spec.map (CommRingCat.ofHom k₁)≫standardBinaryChartArrow (B K A) 0≫
      (standardBinaryAffineNormalizeIso (B K A) 1 0).hom≫
      (standardBinaryEulerInfinityChangeIso (B K A) δ₁).hom≫standardBinaryScalarProjection K (B K A)
    simp only [standardBinaryAffineNormalizeIso_one_zero,Category.id_comp] at h ⊢
    exact h
  exact originalCobleDVRActualGammaAWholeTauDenseAccess_detects_projective_map K A Q _ _ h'

end EPIPaperISexticProj.E0AlgebraicSpecialization
