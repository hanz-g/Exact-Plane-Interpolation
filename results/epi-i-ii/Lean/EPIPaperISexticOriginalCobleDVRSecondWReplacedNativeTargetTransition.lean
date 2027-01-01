import EPIPaperISexticOriginalCobleDVRSecondWTargetOverlapScalar
import EPIActualNativeProductFrameReplacement
import EPIActualNativeFramedCoefficientTransition

/-! The genuine W target frame may use the canonical horizontal W frame
without lifting that chosen frame to a native ambient neighborhood.
Only the actual exceptional generator ratio remains in its normalized
physical target transition. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace BiranII
open AlgebraicGeometry.Scheme.Modules
open EPIPaperI.CobleSecondBlowupChart EPI.ActualHorizontalPullbackFrame
open EPI.ActualNativeProductFrameReplacement EPI.ActualNativeFramedCoefficientTransition
open scoped AlgebraicGeometry
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev F := originalCobleDVRFirstGlued K v
private abbrev X := OriginalCobleDVRSecondGlobalRees K v
private abbrev I (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev V (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) :=
  (originalCobleDVRSecondGlobalPrincipalOpen K v U t).val
private abbrev O (Z : Scheme.{u}) : Z.Modules := SheafOfModules.unit Z.ringCatSheaf
private abbrev c := originalCobleDVRSecondCentralToGlobal K v
private abbrev w := originalCobleDVRSecondGlobalWToCentral K v
private abbrev f := originalCobleDVRSecondGlobalWToSecond K v
private abbrev B (d q : ℕ) := originalCobleDVRSecondExtendingTarget K v d q
private abbrev BW (d q : ℕ) := (pullback (w K v)).obj ((pullback (c K v)).obj (B K v d q))
private abbrev M (d q : ℕ) := originalCobleDVRSecondExtendingAmbient K v d q
private abbrev Uₒ (U : (F K v).affineOpens) (t s : actualReesIndex (I K v U)) :=
  originalCobleDVRSecondGlobalAmbientNativeOverlapOpen K v U t s

private abbrev MW (d q : ℕ) := (pullback (w K v)).obj ((pullback (c K v)).obj (M K v d q))

def originalCobleDVRSecondW_ambient_via_composite (d q : ℕ) :
    MW K v d q ≅ (pullback (f K v)).obj (M K v d q) :=
  (pullbackComp (w K v) (c K v)).app (M K v d q) ≪≫
    (pullbackCongr (originalCobleDVRSecondGlobalWToCentral_over_ambient K v)).app (M K v d q)

abbrev originalCobleDVRSecondW_ambient_raw_frame (d q : ℕ) (U : (X K v).Opens)
    (e : O U.toScheme ≅ (M K v d q).restrict U.ι) :
    O (f K v ⁻¹ᵁ U).toScheme ≅ (MW K v d q).restrict (f K v ⁻¹ᵁ U).ι :=
  comparedPullbackFrame (f K v) U (M K v d q) (MW K v d q)
    (originalCobleDVRSecondW_ambient_via_composite K v d q) e

abbrev originalCobleDVRSecondW_replaced_native_target_frame (d q : ℕ) (U : (X K v).Opens)
    (a : O U.toScheme ≅ (M K v d q).restrict U.ι)
    (c : O (f K v ⁻¹ᵁ U).toScheme ≅ (MW K v d q).restrict (f K v ⁻¹ᵁ U).ι)
    (b : O U.toScheme ≅ (B K v d q).restrict U.ι) :
    O (f K v ⁻¹ᵁ U).toScheme ≅ (BW K v d q).restrict (f K v ⁻¹ᵁ U).ι :=
  replaceNativeProductHorizontalFrame (originalCobleDVRSecondW_ambient_raw_frame K v d q U a) c
    (originalCobleDVRSecondW_target_frame_via_ambient K v d q U b)

set_option maxRecDepth 1600 in
theorem original_Coble_W_normalized_native_target_transition
    (U : (F K v).affineOpens) (t s : actualReesIndex (I K v U)) (d q : ℕ)
    (ht : Uₒ K v U t s ≤ V K v U t)
    (hs : Uₒ K v U t s ≤ V K v U s)
    (e₀ : O (V K v U t).toScheme ≅ (M K v d q).restrict (V K v U t).ι)
    (e₁ : O (V K v U s).toScheme ≅ (M K v d q).restrict (V K v U s).ι)
    (b₀ : OriginalCobleNativeExtendingProductSection K v U t d q e₀)
    (b₁ : OriginalCobleNativeExtendingProductSection K v U s d q e₁) :
    let H := Uₒ K v U t s
    let W := f K v ⁻¹ᵁ H
    let R := Γ(W.toScheme,⊤)
    let A₀ := originalCobleNativeExtendingAmbientFrame_on_smaller_open K v U t d q e₀ H ht
    let A₁ := originalCobleNativeExtendingAmbientFrame_on_smaller_open K v U s d q e₁ H hs
    let B₀ := originalCobleNativeExtendingProductSection_frame K v U t d q e₀ b₀ H ht
    let B₁ := originalCobleNativeExtendingProductSection_frame K v U s d q e₁ b₁ H hs
    ∀ c₀ c₁ : O W.toScheme ≅ (MW K v d q).restrict W.ι, ∀ r : R,
    c₁.hom = (O W.toScheme).globalSectionsSmul r ≫ c₀.hom →
    (originalCobleDVRSecondW_replaced_native_target_frame K v d q H A₁ c₁ B₁).hom =
      (O W.toScheme).globalSectionsSmul
        ((originalCobleDVRSecondWTargetOverlapScalarMap K v U t s
          (originalCobleDVRSecondWTargetOverlapAmbientRatio K v U t s))^q*r) ≫
        (originalCobleDVRSecondW_replaced_native_target_frame K v d q H A₀ c₀ B₀).hom := by
  let H := Uₒ K v U t s
  let W := f K v ⁻¹ᵁ H
  let L := (M K v d q).restrict H.ι
  let A₀ := originalCobleNativeExtendingAmbientFrame_on_smaller_open K v U t d q e₀ H ht
  let A₁ := originalCobleNativeExtendingAmbientFrame_on_smaller_open K v U s d q e₁ H hs
  let B₀ := originalCobleNativeExtendingProductSection_frame K v U t d q e₀ b₀ H ht
  let B₁ := originalCobleNativeExtendingProductSection_frame K v U s d q e₁ b₁ H hs
  let ρ := originalCobleDVRSecondWTargetOverlapScalarMap K v U t s
  let z := originalCobleDVRSecondWTargetOverlapAmbientRatio K v U t s
  change ∀ c₀ c₁ : O W.toScheme ≅ (MW K v d q).restrict W.ι, ∀ r : Γ(W.toScheme,⊤),
    c₁.hom = (O W.toScheme).globalSectionsSmul r ≫ c₀.hom →
    (originalCobleDVRSecondW_replaced_native_target_frame K v d q H A₁ c₁ B₁).hom =
      (O W.toScheme).globalSectionsSmul ((ρ z)^q*r) ≫
        (originalCobleDVRSecondW_replaced_native_target_frame K v d q H A₀ c₀ B₀).hom
  intro c₀ c₁ r hc
  let a : Γ(H.toScheme,⊤) := (O H.toScheme).unitHomEquivTop (A₁.hom ≫ 𝟙 L ≫ A₀.inv)
  have ha : A₁.hom = (O H.toScheme).globalSectionsSmul a ≫ A₀.hom := by
    have ht := coefficient_comp_target_frame (𝟙 L) A₁ A₀
    rw [Category.comp_id] at ht
    exact ht
  have hA := comparedPullbackFrame_transition (f K v) H (M K v d q) (MW K v d q)
    (originalCobleDVRSecondW_ambient_via_composite K v d q) A₀ A₁ a ha
  have hB := originalCobleDVRSecondW_native_product_frame_transition_via_ambient K v U t s
    d q ht hs e₀ e₁ b₀ b₁ a ha
  have hB' : (originalCobleDVRSecondW_target_frame_via_ambient K v d q H B₁).hom =
      (O W.toScheme).globalSectionsSmul ((ρ z)^q * ρ a) ≫
        (originalCobleDVRSecondW_target_frame_via_ambient K v d q H B₀).hom := by
    refine hB.trans (congrArg (fun b : Γ(W.toScheme,⊤) =>
      (O W.toScheme).globalSectionsSmul b ≫
        (originalCobleDVRSecondW_target_frame_via_ambient K v d q H B₀).hom) ?_)
    exact original_Coble_W_target_overlap_scalar_factors K v U t s q a
  exact actual_native_product_frame_replacement_transition
    (originalCobleDVRSecondW_ambient_raw_frame K v d q H A₀)
    (originalCobleDVRSecondW_ambient_raw_frame K v d q H A₁)
    c₀ c₁
    (originalCobleDVRSecondW_target_frame_via_ambient K v d q H B₀)
    (originalCobleDVRSecondW_target_frame_via_ambient K v d q H B₁)
    ((ρ z)^q) (ρ a) r hA hc hB'

end EPIPaperISexticProj.E0AlgebraicSpecialization
