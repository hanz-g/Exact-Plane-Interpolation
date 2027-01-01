import EPIPaperISexticOriginalCobleDVRActualGammaAFrameCommonResidual
import EPIPaperISexticOriginalCobleDVRSecondGammaACommonAxisCoefficients
import EPIPaperISexticOriginalCobleDVRSecondGammaACommonFiniteCorrection
import EPIPaperISexticOriginalCobleDVRSecondCentreActualPlaneRatioRead
import EPIPaperISexticOriginalCobleDVRSecondConductorComplementCoframe

/-! Actual mixed finite Euler conormal comparison on an arbitrary common
physical affine of the original chosen Γ_A chart and the punctured
plane-axis chart.  All scalars, radius, τ and sextic frames come from
the same native ring; the radius square is cancelled only in its true
centre quotient. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev Y := originalCobleDVRFirstGlued K (v K)
private abbrev C := originalCobleActualGammaAFiniteEulerChart K
private abbrev ψ := originalCobleActualGammaAFiniteEulerCoeff K (C K)
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev B (V : (Y K).affineOpens) := OriginalCobleDVRSecondCentreAffineRing K (v K) V
private abbrev J (V : (Y K).affineOpens) := (originalCobleDVRSecondCenter K (v K)).ideal V
private abbrev q (V : (Y K).affineOpens) := Ideal.Quotient.mk (J K V)
private abbrev π := originalCobleDVRFirstProjection K (v K)
private abbrev d (i : Fin 3) := Proj.basicOpen (originalCobleDVRPlaneGrading K)
  (MvPolynomial.X i : MvPolynomial (Fin 3) (PowerSeries K))
private abbrev S := Proj (grade K)
private abbrev Z := Proj.basicOpen (grade K) (coordZ K)
private abbrev Gp := originalCobleGammaBranchPolynomialHomogeneous K
private abbrev τ := originalCobleDVRActualGammaAFrameNativeTau K
private abbrev u₀ := originalCobleDVRActualGammaAFrameNativeRadius K
private abbrev f (V : (Y K).affineOpens) := originalCobleDVRSecondAxisNativeToBinary K (v K) V

theorem originalCobleDVRActualGammaA_common_finite_axis_coframe
    (A : D K) (V : (Y K).affineOpens) (hV : V≤U K A)
    (i : Fin 3) (T : (originalCobleDVRPlane K).Opens)
    (h0 : T≤d K 0) (hi : T≤d K i) (hT : V.val≤(π K) ⁻¹ᵁ T)
    (W : (S K).Opens) (hW : ⊤≤(f K V) ⁻¹ᵁ W)
    (hZ : W≤Z K) (hWi : W≤Proj.basicOpen (grade K) (forms K i))
    (hP : W≤Proj.basicOpen (grade K) (Gp K))
    (a b : (B K V)ˣ) :
    let σ := originalCobleDVRSecondAxisNativeRead K (v K) V W hW
    let F := originalCobleDVRSecondAxisNativePolyRead K (v K) V W hW 1 hZ
    let p := σ (originalCobleGammaBinaryHomogeneousCoeff K 1 20 (Gp K)
      (originalCobleGammaBranchPolynomialHomogeneous_grade K) W hZ)
    let bᵢ := σ (originalCobleGammaBinaryHomogeneousCoeff K 1 6 (forms K i) (forms_grade K i) W hZ)
    let c := F (originalCobleDVRSecondAxisEulerNumerator K false)*(↑(b⁻¹) : B K V)
    let L := originalCobleDVRActualGammaAFrameCommonSection K A V hV
    let G := L (A.α*A.g+A.b*τ K)
    let Fᵢ := originalCobleDVRFirstFixedSexticOnAffine K (v K) i V T hi hT
    let t := originalCobleDVRSecondAffineTau K (v K) V
    (a : B K V)*p^2=bᵢ^6 →
    (b : B K V)=
      σ (originalCobleGammaEulerPoleValue K 1 0 W hZ) *
      σ (originalCobleGammaEulerPoleValue K 1 1 W hZ) *
      σ (originalCobleGammaEulerPoleValue K 1 2 W hZ) →
    ∀ (a₀ c₀ : Γ(Y K,V.val)), q K V a₀=(a : B K V) → q K V c₀=c →
      G-(a₀*Fᵢ-c₀*t)∈(J K V)^2 := by
  let σ := originalCobleDVRSecondAxisNativeRead K (v K) V W hW
  let F := originalCobleDVRSecondAxisNativePolyRead K (v K) V W hW 1 hZ
  let p := σ (originalCobleGammaBinaryHomogeneousCoeff K 1 20 (Gp K)
    (originalCobleGammaBranchPolynomialHomogeneous_grade K) W hZ)
  let bᵢ := σ (originalCobleGammaBinaryHomogeneousCoeff K 1 6 (forms K i) (forms_grade K i) W hZ)
  let b₀ := σ (originalCobleGammaBinaryHomogeneousCoeff K 1 6 (formA K) (formA_grade K) W hZ)
  let c := F (originalCobleDVRSecondAxisEulerNumerator K false)*(↑(b⁻¹) : B K V)
  let L := originalCobleDVRActualGammaAFrameCommonSection K A V hV
  let G₀ := A.α*A.g+A.b*τ K
  let H₀ := A.α*A.H-(u₀ K)^2*A.b
  let G := L G₀
  let F₀ := originalCobleDVRFirstFixedSexticOnAffine K (v K) 0 V T h0 hT
  let Fᵢ := originalCobleDVRFirstFixedSexticOnAffine K (v K) i V T hi hT
  let t := originalCobleDVRSecondAffineTau K (v K) V
  let ρ := originalCobleDVRFirstAffineFixedSexticRatio K (v K) 0 i V T hi hT
  change (a : B K V)*p^2=bᵢ^6 →
    (b : B K V)=
      σ (originalCobleGammaEulerPoleValue K 1 0 W hZ) *
      σ (originalCobleGammaEulerPoleValue K 1 1 W hZ) *
      σ (originalCobleGammaEulerPoleValue K 1 2 W hZ) →
    ∀ (a₀ c₀ : Γ(Y K,V.val)), q K V a₀=(a : B K V) → q K V c₀=c →
      G-(a₀*Fᵢ-c₀*t)∈(J K V)^2
  intro ha hb a₀ c₀ ha₀ hc₀
  obtain ⟨hE,hG,hF,hτ⟩ :=
    originalCobleDVRActualGammaAFrameCommon_actual_residual_and_membership K A V hV T h0 hT
  obtain ⟨r,hr,hRead,hu,hY,hAlpha⟩ :=
    originalCobleDVRActualGammaAFrameUnitSection_common_affine_coefficients K A V hV
  obtain ⟨hp,hA,_⟩ := originalCobleDVRSecondGammaACommonFiniteAxisCoefficients K (v K) V r hr W hW hZ
  have hu' : q K V (L (u₀ K))=p := hu.trans hp.symm
  have hα' : q K V (L A.α)=b₀^6 := hAlpha.trans (congrArg (·^6) hA.symm)
  have hpUnit : IsUnit p :=
    ((originalCobleGammaBinaryAxisCoefficients_units K 1 i W hZ hWi hP).2).map σ
  have hFᵢ : Fᵢ=ρ^6*F₀ :=
    originalCobleDVRFirstAffine_fixed_sextic_overlap_coefficients K (v K) 0 i V T h0 hi hT
  have hFiMem : Fᵢ∈J K V := (congrArg (fun z => z∈J K V) hFᵢ).mpr
    ((J K V).mul_mem_left (ρ^6) hF)
  have hρ : bᵢ*q K V ρ=b₀ :=
    originalCobleDVRSecondCentre_actual_plane_ratio_axis_scalar K (v K) V 1 i 0 T hi hT W hW hZ hWi
  have hCorr := originalCobleDVRSecondGammaA_finite_common_correction_read K (v K) V r hr W hW hZ b hb
    (ψ K H₀) (originalCobleCoframePolyFiniteA K) A.rational
  have hc : q K V (L H₀)=p^2*q K V c₀ :=
    (hRead H₀).trans (hCorr.trans (congrArg₂ (· * ·) (congrArg (·^2) hp.symm) hc₀.symm))
  have ha' : q K V a₀*p^2=bᵢ^6 := (congrArg (fun z => z*p^2) ha₀).trans ha
  exact originalCobleDVRSecond_conductor_complement_native_coframe K (v K) V
    (L (u₀ K)) G F₀ Fᵢ t (L A.α) (L H₀) a₀ c₀ ρ p b₀ bᵢ hu' hpUnit
    hG hF hFiMem hτ hFᵢ hE hα' hρ ha' hc

end EPIPaperISexticProj.E0AlgebraicSpecialization
