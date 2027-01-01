import EPIPaperISexticOriginalCobleDVRActualGammaAFrameCommonDefsTau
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

theorem originalCobleDVRActualGammaAFrameCommon_actual_F_read
    (A : D K) (V : (Y K).affineOpens) (hV : V≤U K A)
    (W : (originalCobleDVRPlane K).Opens) (h0 : W≤X₀ K) (hW : V.val≤(π K) ⁻¹ᵁ W) :
    originalCobleDVRActualGammaAFrameCommonSection K A V hV (F₀ K)=
      originalCobleDVRFirstFixedSexticOnAffine K (v K) 0 V W h0 hW := by
  let s := originalCobleDVRActualGammaAFrameUnitSection K A
  let res := originalCobleDVRSecondAffineRestriction K (v K) hV
  have hX₀ : (U K A).val≤(π K) ⁻¹ᵁ X₀ K :=
    original_Coble_DVR_unit_cut_le_plane_Xzero K (v K) (C K).t (A.α*A.y)
  have hFn : s (F₀ K)=originalCobleDVRFirstFixedSexticOnAffine K (v K) 0 (U K A) (X₀ K) le_rfl hX₀ :=
    (originalCobleDVRCanonicalNativeGammaUnitOpen_fixed_sextic_actual_read K (v K) (C K).t (A.α*A.y) hX₀).symm
  exact
    (congrArg res hFn).trans
      ((originalCobleDVRFirstAffine_fixed_sextic_actual_restriction K (v K) hV 0 (X₀ K) le_rfl hX₀).trans
        (originalCobleDVRFirstAffine_fixed_sextic_independent_of_relative_subopen K (v K)
          0 V W h0 hW).symm)


end EPIPaperISexticProj.E0AlgebraicSpecialization
