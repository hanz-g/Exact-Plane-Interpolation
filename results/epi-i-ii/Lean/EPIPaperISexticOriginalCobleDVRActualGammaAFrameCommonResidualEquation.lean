import EPIPaperISexticOriginalCobleDVRActualGammaAFrameCommonFRead
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory
open EPIOneMarkedRees HomogeneousLocalization BiranII
open EPIPaperI.CriticalActualRelativeTenMarkCenter (center Plane)
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev Y := originalCobleDVRFirstGlued K (v K)
private abbrev C := originalCobleActualGammaAFiniteEulerChart K
private abbrev B := originalCobleActualGammaAFiniteEulerRing K (C K)
private abbrev ψ := originalCobleActualGammaAFiniteEulerCoeff K (C K)
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev d := originalCobleDVRSelectedReesDenominator K (v K) (C K).t (1 : Plane K)
private abbrev τ := originalCobleDVRActualGammaAFrameNativeTau K
private abbrev u₀ := originalCobleDVRActualGammaAFrameNativeRadius K
private abbrev F₀ := originalCobleDVRActualGammaAFrameNativeF K
private abbrev J (V : (Y K).affineOpens) := (originalCobleDVRSecondCenter K (v K)).ideal V
private abbrev π := originalCobleDVRFirstProjection K (v K)
private abbrev X₀ := originalCobleDVRPlane_X₀Open K

theorem originalCobleDVRActualGammaAFrameCommon_actual_residual_equation
    (A : D K) (V : (Y K).affineOpens) (hV : V≤U K A)
    (W : (originalCobleDVRPlane K).Opens) (h0 : W≤X₀ K) (hW : V.val≤(π K) ⁻¹ᵁ W) :
    let L := originalCobleDVRActualGammaAFrameCommonSection K A V hV
    let F := originalCobleDVRFirstFixedSexticOnAffine K (v K) 0 V W h0 hW
    let G := L (A.α*A.g+A.b*τ K)
    let H := L (A.α*A.H-(u₀ K)^2*A.b)
    let t := originalCobleDVRSecondAffineTau K (v K) V
    L A.α*F-(L (u₀ K))^2*G=t*H := by
  let L := originalCobleDVRActualGammaAFrameCommonSection K A V hV
  let F := originalCobleDVRFirstFixedSexticOnAffine K (v K) 0 V W h0 hW
  let G := A.α*A.g+A.b*τ K
  let H := A.α*A.H-(u₀ K)^2*A.b
  let t := originalCobleDVRSecondAffineTau K (v K) V
  have hF : L (F₀ K)=F := originalCobleDVRActualGammaAFrameCommon_actual_F_read K A V hV W h0 hW
  have hT : L (τ K)=t := originalCobleDVRActualGammaAFrameCommon_actual_tau_read K A V hV
  have hLeft : L (A.α*F₀ K-(u₀ K)^2*G) = L A.α*F-(L (u₀ K))^2*L G :=
    (map_sub L _ _).trans (congrArg₂ (· - ·)
      ((map_mul L _ _).trans (congrArg (fun z => L A.α*z) hF))
      ((map_mul L _ _).trans (congrArg (fun z => z*L G) (map_pow L _ _))))
  have hEq : L A.α*F-(L (u₀ K))^2*L G=t*L H :=
    hLeft.symm.trans ((congrArg L A.corrected_residual).trans
      ((map_mul L _ _).trans (congrArg (fun z => z*L H) hT)))
  exact hEq

end EPIPaperISexticProj.E0AlgebraicSpecialization
