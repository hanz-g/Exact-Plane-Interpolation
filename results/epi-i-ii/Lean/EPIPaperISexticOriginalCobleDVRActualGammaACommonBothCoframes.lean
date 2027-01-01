import EPIPaperISexticOriginalCobleDVRActualGammaACommonFiniteCoframe
import EPIPaperISexticOriginalCobleDVRSecondActualReciprocalCoframeScale
import EPIPaperISexticOriginalCobleDVRSecondGammaAActualReciprocalCorrection
import EPIPaperISexticOriginalCobleDVRActualGammaASameFrameCommonRows

/-! On one physical common first affine, normalize both original
axis residuals from the same specified native Γ_A frame. The actual
reciprocal correction and the degree-twenty/degree-six unit comparison
force y⁴ times the finite residual plus y²τ, modulo the same I². -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory BiranII
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev Y := originalCobleDVRFirstGlued K (v K)
private abbrev C := originalCobleActualGammaAFiniteEulerChart K
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev I (V : (Y K).affineOpens) := (originalCobleDVRSecondCenter K (v K)).ideal V
private abbrev B (V : (Y K).affineOpens) := OriginalCobleDVRSecondCentreAffineRing K (v K) V
private abbrev q (V : (Y K).affineOpens) := Ideal.Quotient.mk (I K V)
private abbrev π := originalCobleDVRFirstProjection K (v K)
private abbrev d (i : Fin 3) := Proj.basicOpen (originalCobleDVRPlaneGrading K)
  (MvPolynomial.X i : MvPolynomial (Fin 3) (PowerSeries K))
private abbrev S := Proj (grade K)
private abbrev X (i : Fin 2) := Proj.basicOpen (grade K) (MvPolynomial.X i : Poly K)
private abbrev P := originalCobleGammaBranchPolynomialHomogeneous K
private abbrev τ := originalCobleDVRActualGammaAFrameNativeTau K
private abbrev f (V : (Y K).affineOpens) := originalCobleDVRSecondAxisNativeToBinary K (v K) V
private abbrev σ (V : (Y K).affineOpens) (W : (S K).Opens) (hW : ⊤≤(f K V)⁻¹ᵁ W) :=
  originalCobleDVRSecondAxisNativeRead K (v K) V W hW

private abbrev p (V : (Y K).affineOpens) (W : (S K).Opens) (hW : ⊤≤(f K V)⁻¹ᵁ W)
    (j : Fin 2) (hj : W≤X K j) :=
  σ K V W hW (originalCobleGammaBinaryHomogeneousCoeff K j 20 (P K)
    (originalCobleGammaBranchPolynomialHomogeneous_grade K) W hj)
private abbrev b (V : (Y K).affineOpens) (W : (S K).Opens) (hW : ⊤≤(f K V)⁻¹ᵁ W)
    (i : Fin 3) (j : Fin 2) (hj : W≤X K j) :=
  σ K V W hW (originalCobleGammaBinaryHomogeneousCoeff K j 6 (forms K i) (forms_grade K i) W hj)
private abbrev pole (V : (Y K).affineOpens) (W : (S K).Opens) (hW : ⊤≤(f K V)⁻¹ᵁ W)
    (j : Fin 2) (hj : W≤X K j) (i : Fin 3) :=
  σ K V W hW (originalCobleGammaEulerPoleValue K j i W hj)
private abbrev corr (V : (Y K).affineOpens) (W : (S K).Opens) (hW : ⊤≤(f K V)⁻¹ᵁ W)
    (j : Fin 2) (hj : W≤X K j) (recip : Bool) (d : (B K V)ˣ) :=
  (originalCobleDVRSecondAxisNativePolyRead K (v K) V W hW j hj)
    (originalCobleDVRSecondAxisEulerNumerator K recip)*(↑(d⁻¹) : B K V)
private abbrev L (A : D K) (V : (Y K).affineOpens) (hV : V≤U K A) :=
  originalCobleDVRActualGammaAFrameCommonSection K A V hV
private abbrev g (A : D K) := A.α*A.g+A.b*τ K

theorem originalCobleDVRActualGammaA_common_both_axis_coframes
    (A : D K) (V : (Y K).affineOpens) (hV : V≤U K A) (i : Fin 3)
    (T : (originalCobleDVRPlane K).Opens) (h0 : T≤d K 0) (hi : T≤d K i) (hT : V.val≤(π K)⁻¹ᵁ T)
    (W : (S K).Opens) (hW : ⊤≤(f K V)⁻¹ᵁ W) (hX : W≤X K 0) (hZ : W≤X K 1)
    (hWi : W≤Proj.basicOpen (grade K) (forms K i)) (hP : W≤Proj.basicOpen (grade K) (P K))
    (a₀ a₁ d₀ d₁ : (B K V)ˣ)
    (ha₀ : (a₀ : B K V)*(p K V W hW 1 hZ)^2=(b K V W hW i 1 hZ)^6)
    (ha₁ : (a₁ : B K V)*(p K V W hW 0 hX)^2=(b K V W hW i 0 hX)^6)
    (hd₀ : (d₀ : B K V)=pole K V W hW 1 hZ 0*pole K V W hW 1 hZ 1*pole K V W hW 1 hZ 2)
    (hd₁ : (d₁ : B K V)=pole K V W hW 0 hX 0*pole K V W hW 0 hX 1*pole K V W hW 0 hX 2)
    (α₀ α₁ c₀ c₁ : Γ(Y K,V.val))
    (hα₀ : q K V α₀=(a₀ : B K V)) (hα₁ : q K V α₁=(a₁ : B K V))
    (hc₀ : q K V c₀=corr K V W hW 1 hZ false d₀)
    (hc₁ : q K V c₁=corr K V W hW 0 hX true d₁) :
    let F := originalCobleDVRFirstFixedSexticOnAffine K (v K) i V T hi hT
    let t := originalCobleDVRSecondAffineTau K (v K) V
    L K A V hV (g K A)-(α₀*F-c₀*t)∈(I K V)^2 ∧
    L K A V hV (A.y^4*g K A+A.y^2*τ K)-(α₁*F-c₁*t)∈(I K V)^2 := by
  let F := originalCobleDVRFirstFixedSexticOnAffine K (v K) i V T hi hT
  let F₀ := originalCobleDVRFirstFixedSexticOnAffine K (v K) 0 V T h0 hT
  let t := originalCobleDVRSecondAffineTau K (v K) V
  let y := L K A V hV A.y
  let G := L K A V hV (g K A)
  let Ginf := L K A V hV (A.y^4*g K A+A.y^2*τ K)
  have hG : G-(α₀*F-c₀*t)∈(I K V)^2 :=
    originalCobleDVRActualGammaA_common_finite_axis_coframe K A V hV i T h0 hi hT
      W hW hZ hWi hP a₀ d₀ ha₀ hd₀ α₀ c₀ hα₀ hc₀
  obtain ⟨_,_,hF₀,ht⟩ :=
    originalCobleDVRActualGammaAFrameCommon_actual_residual_and_membership K A V hV T h0 hT
  let r := originalCobleDVRFirstAffineFixedSexticRatio K (v K) 0 i V T hi hT
  have hFi : F=r^6*F₀ :=
    originalCobleDVRFirstAffine_fixed_sextic_overlap_coefficients K (v K) 0 i V T h0 hi hT
  have hF : F∈I K V := (congrArg (fun z => z∈I K V) hFi).mpr ((I K V).mul_mem_left _ hF₀)
  obtain ⟨_,_,hy,_,hM,_⟩ :=
    originalCobleDVRActualGammaA_same_frame_common_euler_rows K A V hV W hW hX hZ
  have hα := originalCobleDVRSecondAxisNative_actual_reciprocal_normalizing_scale K (v K)
    V W hW hX hZ i hP a₀ a₁ ha₀ ha₁
  have hc := originalCobleDVRSecondAxisNative_actual_reciprocal_correction K (v K)
    V W hW hX hZ d₀ d₁ hd₀ hd₁
  have hA : q K V α₁=(q K V y)^4*q K V α₀ :=
    hα₁.trans (hα.trans (congrArg₂ (· * ·) (congrArg (·^4) hy.symm) hα₀.symm))
  have hC : q K V c₁=(q K V y)^4*q K V c₀-(q K V y)^2 :=
    hc₁.trans (hc.trans (congrArg₂ (· - ·)
      (congrArg₂ (· * ·) (congrArg (·^4) hy.symm) hc₀.symm) (congrArg (·^2) hy.symm)))
  have hR := originalCobleDVRSecond_actual_reciprocal_coframe_from_finite K (v K) V
    G F t y α₀ α₁ c₀ c₁ hF ht hG hA hC
  have hτ : L K A V hV (τ K)=t := by
    let s := originalCobleDVRActualGammaAFrameUnitSection K A
    let res := originalCobleDVRSecondAffineRestriction K (v K) hV
    have htn : s (τ K)=originalCobleDVRSecondAffineTau K (v K) (U K A) :=
      originalCobleDVRCanonicalNativeGammaUnitOpen_actual_tau K (v K) (C K).t (A.α*A.y)
    exact (congrArg res htn).trans (originalCobleDVRSecondAffineTau_actual_restriction K (v K) hV)
  have hM' : Ginf-y^2*(t+y^2*G)∈(I K V)^2 :=
    (congrArg (fun u => u∈(I K V)^2) (congrArg (fun z => Ginf-y^2*(z+y^2*G)) hτ)).mp hM
  have he : Ginf-(α₁*F-c₁*t) =
      (Ginf-y^2*(t+y^2*G))+((y^4*G+y^2*t)-(α₁*F-c₁*t)) := by ring
  exact ⟨hG,(congrArg (fun z => z∈(I K V)^2) he).mpr (((I K V)^2).add_mem hM' hR)⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
