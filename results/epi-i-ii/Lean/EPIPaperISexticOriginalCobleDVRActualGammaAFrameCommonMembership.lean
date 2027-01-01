import EPIPaperISexticOriginalCobleDVRActualGammaAFrameCommonFRead
import EPIPaperISexticOriginalCobleDVRActualGammaANativeFrameZero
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

theorem originalCobleDVRActualGammaAFrameCommon_actual_membership
    (A : D K) (V : (Y K).affineOpens) (hV : V≤U K A)
    (W : (originalCobleDVRPlane K).Opens) (h0 : W≤X₀ K) (hW : V.val≤(π K) ⁻¹ᵁ W) :
    let L := originalCobleDVRActualGammaAFrameCommonSection K A V hV
    let F := originalCobleDVRFirstFixedSexticOnAffine K (v K) 0 V W h0 hW
    let G := L (A.α*A.g+A.b*τ K)
    let t := originalCobleDVRSecondAffineTau K (v K) V
    G∈J K V ∧ F∈J K V ∧ t∈J K V := by
  let L := originalCobleDVRActualGammaAFrameCommonSection K A V hV
  let F := originalCobleDVRFirstFixedSexticOnAffine K (v K) 0 V W h0 hW
  let G := A.α*A.g+A.b*τ K
  let t := originalCobleDVRSecondAffineTau K (v K) V
  have hF : L (F₀ K)=F := originalCobleDVRActualGammaAFrameCommon_actual_F_read K A V hV W h0 hW
  have hT : L (τ K)=t := originalCobleDVRActualGammaAFrameCommon_actual_tau_read K A V hV
  obtain ⟨r,_,hRead,_,_,_⟩ := originalCobleDVRActualGammaAFrameUnitSection_common_affine_coefficients K A V hV
  obtain ⟨hF₀,hτ⟩ := originalCobleDVRActualGammaAFrame_native_F_and_tau_zero K A
  have hm (a : B K) (ha : ψ K a=0) : L a∈J K V :=
    Ideal.Quotient.eq_zero_iff_mem.mp ((hRead a).trans ((congrArg r ha).trans (map_zero r)))
  have hG : L G∈J K V := hm G (RingHom.mem_ker.mp A.corrected_mem)
  have hFmem : F∈J K V := (congrArg (fun z => z∈J K V) hF).mp (hm (F₀ K) hF₀)
  have hTmem : t∈J K V := (congrArg (fun z => z∈J K V) hT).mp (hm (τ K) hτ)
  exact ⟨hG,hFmem,hTmem⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
