import EPIPaperISexticOriginalCobleDVRSecondGlobalPrincipalActualRestrictionRange
import EPIPaperISexticOriginalCobleDVRSecondGammaCommonAffineRefinement

/-! The actual cross-affine target transition is tested on a cover of
the physical intersection of the two original principal opens, not
merely on a hypothetical common chart. Every point admits a genuine
smaller first-family affine with both nonzero restricted native
indices, and its whole centre can be constrained to any specified Γ
open containing the point. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev I (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev X := OriginalCobleDVRSecondGlobalRees K v
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K v
private abbrev G := OriginalCobleActualStrictTransform K
private abbrev π := originalCobleDVRSecondGlobalProjection K v
private abbrev f := originalCobleDVRSecondGlobalWToSecond K v
private abbrev q := originalCobleDVRSecondGlobalWToGamma K v
private abbrev i := originalCobleDVRSecondCenterInclusion K v
private abbrev a (U : (F K v).affineOpens) := originalCobleDVRSecondGlobalReesChart K v U
private abbrev n (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) :=
  ambientNativeChartArrow (I K v U) t
private abbrev P (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) :=
  (originalCobleDVRSecondGlobalPrincipalOpen K v U t).val
private abbrev R {U V : (F K v).affineOpens} (h : V≤U) (x : F K v) (hx : x∈V.val)
    (t : actualReesIndex (I K v U)) :=
  originalCobleDVRSecondNativeRestrictedIndex K v h x hx t
attribute [local instance] originalCobleDVRSecondGlobalReesChart_isOpenImmersion

private theorem principal_le_base_preimage (U : (F K v).affineOpens)
    (t : actualReesIndex (I K v U)) :
    P K v U t≤(π K v)⁻¹ᵁ U.val := by
  have hR : (a K v U).opensRange = (π K v) ⁻¹ᵁ U.val :=
    ((originalCobleDVRSecondGlobalReesData K v).toBase_preimage_eq_opensRange_ι U).symm.trans
      (congrArg (π K v ⁻¹ᵁ ·) (Scheme.Opens.opensRange_ι U.val))
  have he : P K v U t = a K v U ''ᵁ (n K v U t).opensRange :=
    (original_Coble_DVR_second_global_principal_open_is_native_range K v U t).trans
      (Scheme.Hom.opensRange_comp (n K v U t) (a K v U))
  exact he.le.trans (((a K v U).image_le_opensRange _).trans hR.le)

theorem original_Coble_W_common_physical_principal_refinement
    (U₀ U₁ : (F K v).affineOpens) (t₀ : actualReesIndex (I K v U₀))
    (t₁ : actualReesIndex (I K v U₁)) (H : (G K).Opens)
    (x : W K v) (hx : q K v x∈H)
    (h₀ : f K v x∈P K v U₀ t₀) (h₁ : f K v x∈P K v U₁ t₁) :
    ∃ (V : (F K v).affineOpens) (e₀ : V≤U₀) (e₁ : V≤U₁)
      (hy : i K v (q K v x)∈V.val), (i K v)⁻¹ᵁ V.val≤H ∧
        f K v x∈P K v V (R K v e₀ (i K v (q K v x)) hy t₀) ∧
        f K v x∈P K v V (R K v e₁ (i K v (q K v x)) hy t₁) := by
  let y := q K v x
  have hh : π K v (f K v x) = i K v y :=
    (Scheme.Hom.comp_apply (f K v) (π K v) x).symm.trans
      ((congrArg (fun g : W K v ⟶ F K v => g x)
        (pullback.condition (f := π K v) (g := i K v))).trans
        (Scheme.Hom.comp_apply (q K v) (i K v) x))
  have hx₀ : i K v y∈U₀.val :=
    (congrArg (fun z : F K v => z∈U₀.val) hh).mp
      ((principal_le_base_preimage K v U₀ t₀) h₀)
  have hx₁ : i K v y∈U₁.val :=
    (congrArg (fun z : F K v => z∈U₁.val) hh).mp
      ((principal_le_base_preimage K v U₁ t₁) h₁)
  obtain ⟨V,e₀,e₁,hy,hV⟩ :=
    originalCobleDVRSecondGamma_common_first_affine_refinement K v U₀ U₁ H y hx hx₀ hx₁
  let s₀ := R K v e₀ (i K v y) hy t₀
  let s₁ := R K v e₁ (i K v y) hy t₁
  have hy' : f K v x∈(π K v)⁻¹ᵁ V.val :=
    (congrArg (fun z : F K v => z∈V.val) hh).mpr hy
  have he₀ := original_Coble_DVR_second_global_native_principal_range_restrict_eq K v e₀ t₀ s₀ rfl
  have he₁ := original_Coble_DVR_second_global_native_principal_range_restrict_eq K v e₁ t₁ s₁ rfl
  have hp₀ : f K v x∈P K v V s₀ :=
    (congrArg (fun O : (X K v).Opens => f K v x∈O) he₀).mpr ⟨hy',h₀⟩
  have hp₁ : f K v x∈P K v V s₁ :=
    (congrArg (fun O : (X K v).Opens => f K v x∈O) he₁).mpr ⟨hy',h₁⟩
  exact ⟨V,e₀,e₁,hy,hV,hp₀,hp₁⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
