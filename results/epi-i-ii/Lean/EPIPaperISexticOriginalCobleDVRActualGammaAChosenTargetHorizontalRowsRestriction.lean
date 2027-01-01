import EPIPaperISexticOriginalCobleDVRActualGammaAReciprocalLiftCommonRead

/-! On the true common smaller first-affine V, the four chosen actual
Euler denominator rows are restrictions of the original finite and
reciprocal ordered data. Their exact horizontal square scale is no
longer an assumed row equality. The reciprocal lift restriction is
read in the same actual centre quotient. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.CobleSecondBlowupChart
open EPIOneMarkedRees HomogeneousLocalization
open EPIPaperI.CriticalActualRelativeTenMarkCenter (center Plane)
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev Y := originalCobleDVRFirstGlued K (v K)
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev J (V : (Y K).affineOpens) := (originalCobleDVRSecondCenter K (v K)).ideal V
private abbrev q (V : (Y K).affineOpens) := Ideal.Quotient.mk (J K V)
private abbrev ρ (A : D K) (V : (Y K).affineOpens) (hV : V≤U K A) :=
  (originalCobleDVRSecondAffineRestriction K (v K) hV).hom
private abbrev L (A : D K) (V : (Y K).affineOpens) (hV : V≤U K A) :=
  originalCobleDVRActualGammaAFrameCommonSection K A V hV
private abbrev τ := originalCobleDVRActualGammaAFrameNativeTau K
private abbrev g (A : D K) := A.α*A.g+A.b*τ K
private abbrev S := Proj (grade K)
private abbrev X (i : Fin 2) := Proj.basicOpen (grade K) (MvPolynomial.X i : Poly K)
private abbrev f (V : (Y K).affineOpens) := originalCobleDVRSecondAxisNativeToBinary K (v K) V
private abbrev R (A : D K) := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A
private abbrev P (A : D K) (Q : R K A) := OriginalCobleDVRActualGammaAReciprocalEulerOrderedData K A Q
private abbrev r (A : D K) (V : (Y K).affineOpens) (hV : V≤U K A)
    (z : Y K) (hz : z∈V.val) (t : actualReesIndex (J K (U K A))) :=
  originalCobleDVRSecondNativeRestrictedIndex K (v K) hV z hz t

theorem original_Coble_DVR_GammaA_chosen_native_target_horizontal_rows_restricted
    (A : D K) (Q : R K A) (P₀ : P K A Q)
    (V : (Y K).affineOpens) (hV : V≤U K A) (z : Y K) (hz : z∈V.val)
    (W : (S K).Opens) (hW : ⊤≤(f K V)⁻¹ᵁ W) (hX : W≤X K 0) (hZ : W≤X K 1) :
    let t₀ := r K A V hV z hz Q.s
    let t₁ := r K A V hV z hz (originalCobleDVRActualGammaAFiniteCorrectedNativeRow K A Q)
    let s₀ := r K A V hV z hz (originalCobleDVRActualGammaAReciprocalCorrectedNativeRow K A Q P₀)
    let s₁ := r K A V hV z hz P₀.s
    let y := L K A V hV A.y
    s₀.val-y^2*t₀.val∈(J K V)^2 ∧ s₁.val-y^2*t₁.val∈(J K V)^2 := by
  let t₀ := r K A V hV z hz Q.s
  let t₁ := r K A V hV z hz (originalCobleDVRActualGammaAFiniteCorrectedNativeRow K A Q)
  let s₀ := r K A V hV z hz (originalCobleDVRActualGammaAReciprocalCorrectedNativeRow K A Q P₀)
  let s₁ := r K A V hV z hz P₀.s
  let x := originalCobleDVRActualGammaAReciprocalCoordinateLift K A
  let y := originalCobleDVRActualGammaAFrameUnitSection K A A.y
  let res := ρ K A V hV
  let G := L K A V hV (g K A)
  let Ginf := L K A V hV (A.y^4*g K A+A.y^2*τ K)
  let T := L K A V hV (τ K)
  have ht : res Q.t.val=T := (congrArg res Q.ht).trans
    ((originalCobleDVRSecondAffineTau_actual_restriction K (v K) hV).trans
      (originalCobleDVRActualGammaAFrameCommon_actual_tau_read K A V hV).symm)
  have hG : t₀.val=G := congrArg res Q.hs
  have hGinf : s₁.val=Ginf := congrArg res P₀.hs
  have ht₁ : t₁.val=T+(L K A V hV A.y)^2*G :=
    (map_add res Q.t.val (y^2*Q.s.val)).trans
      (congrArg₂ (·+·) ht ((map_mul res _ _).trans
        (congrArg₂ (·*·) (map_pow res y 2) hG)))
  have hs₀ : s₀.val=(res x)^2*Ginf-T :=
    (map_sub res (x^2*P₀.s.val) Q.t.val).trans
      (congrArg₂ (·-·) ((map_mul res _ _).trans
        (congrArg₂ (·*·) (map_pow res x 2) hGinf)) ht)
  exact original_Coble_DVR_GammaA_target_native_horizontal_rows K A V hV W hW hX hZ
    (res x) (original_Coble_DVR_GammaA_reciprocal_actual_native_lift_restricted_read K A V hV W hW hX hZ)
    t₀ t₁ s₀ s₁ hG ht₁ hs₀ hGinf

end EPIPaperISexticProj.E0AlgebraicSpecialization
