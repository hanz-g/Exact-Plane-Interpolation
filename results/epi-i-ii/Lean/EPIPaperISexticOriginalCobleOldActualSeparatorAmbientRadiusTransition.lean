import EPIPaperISexticOriginalCobleOldSeparatorActualOverlapRadiusReadback
import EPIActualOpenRestrictViaSpecTop

/-! The real intersection of two original old separator opens carries
the actual radius ratio, with the exact native Spec readback of that
ratio. Hence the two ambient principal radius sections transform by
this same coefficient before restriction to the closed E_i. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace BiranII
open EPIPaperI.ActualPlaneChartZero EPI.CobleReesSeparatorCut
open EPI.ActualOpenRestrictViaSpecTop
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev Y := OriginalCobleGluedOldArm K
private abbrev I := OriginalCobleOldCoordinateCenter K
private abbrev B (t : actualReesIndex (I K)) (s : Poly₂ K) := CommRingCat.of (Cut (I K) t s)
private abbrev V (t : actualReesIndex (I K)) (s : Poly₂ K) := (originalCobleOldSeparatorAffineOpen K t s).val
private abbrev a (t : actualReesIndex (I K)) (s : Poly₂ K) :=
  originalCobleOldActualSeparatorLeftArrow K t s ≫ originalCobleOldLeftEmbedding K

theorem original_coble_old_actual_separator_ambient_radius_transition
    (t₀ t₁ : actualReesIndex (I K)) (s : Poly₂ K)
    (e₀ : Γ(Y K,V K t₀ s)) (e₁ : Γ(Y K,V K t₁ s))
    (hr₀ : ∀ h : (⊤ : (Spec (B K t₀ s)).Opens) ≤ (a K t₀ s) ⁻¹ᵁ V K t₀ s,
      (a K t₀ s).appLE (V K t₀ s) ⊤ h e₀ =
        (Scheme.ΓSpecIso (B K t₀ s)).inv.hom (coefficient (I K) t₀ s t₀.val))
    (hr₁ : ∀ h : (⊤ : (Spec (B K t₁ s)).Opens) ≤ (a K t₁ s) ⁻¹ᵁ V K t₁ s,
      (a K t₁ s).appLE (V K t₁ s) ⊤ h e₁ =
        (Scheme.ΓSpecIso (B K t₁ s)).inv.hom (coefficient (I K) t₁ s t₁.val)) :
    let T := V K t₀ s ⊓ V K t₁ s
    ∃ (u₀ : T.toScheme ⟶ Spec (B K t₀ s)) (u₁ : T.toScheme ⟶ Spec (B K t₁ s)),
      u₀ ≫ a K t₀ s = T.ι ∧ u₁ ≫ a K t₁ s = T.ι ∧
      ∃ R : Γ(Y K,T),
        T.topIso.inv R = (originalCobleOldSeparatorRead K t₀ s u₀).hom
          (includeChart (I K) t₀ s (reesChartRatio (I K) t₀ t₁)) ∧
        (Y K).presheaf.map (homOfLE (inf_le_right : T ≤ V K t₁ s)).op e₁ =
          R * (Y K).presheaf.map (homOfLE (inf_le_left : T ≤ V K t₀ s)).op e₀ := by
  let T := V K t₀ s ⊓ V K t₁ s
  let _ : IsOpenImmersion (originalCobleOldLeftEmbedding K) :=
    originalCobleOldLeftEmbedding_isOpenImmersion K
  have hImm (t : actualReesIndex (I K)) : IsOpenImmersion (a K t s) := by
    let _ : IsOpenImmersion (originalCobleOldActualSeparatorLeftArrow K t s) :=
      originalCobleOldActualSeparatorLeftArrow_openImmersion K t s
    exact inferInstanceAs (IsOpenImmersion (originalCobleOldActualSeparatorLeftArrow K t s ≫
      originalCobleOldLeftEmbedding K))
  let _ : IsOpenImmersion (a K t₀ s) := hImm t₀
  let _ : IsOpenImmersion (a K t₁ s) := hImm t₁
  let h₀ : T ≤ V K t₀ s := inf_le_left
  let h₁ : T ≤ V K t₁ s := inf_le_right
  have hRange (t : actualReesIndex (I K)) (h : T ≤ V K t s) :
      Set.range T.ι ⊆ Set.range (a K t s) := by
    let _ : IsOpenImmersion (a K t s) := hImm t
    rintro x ⟨z,rfl⟩
    have hz : T.ι z ∈ V K t s := h z.property
    exact Scheme.Hom.mem_opensRange.mp ((originalCobleOldActualSeparatorLeftArrow_range_on_glued_old K t s).symm ▸ hz)
  let u₀ := IsOpenImmersion.lift (a K t₀ s) T.ι (hRange t₀ h₀)
  let u₁ := IsOpenImmersion.lift (a K t₁ s) T.ι (hRange t₁ h₁)
  have hu₀ : u₀ ≫ a K t₀ s = T.ι := IsOpenImmersion.lift_fac _ _ _
  have hu₁ : u₁ ≫ a K t₁ s = T.ι := IsOpenImmersion.lift_fac _ _ _
  have ht (t : actualReesIndex (I K)) : (⊤ : (Spec (B K t s)).Opens) ≤ (a K t s) ⁻¹ᵁ V K t s := by
    let _ : IsOpenImmersion (a K t s) := hImm t
    exact ((congrArg (fun W : (Y K).Opens => (a K t s) ⁻¹ᵁ W)
      (originalCobleOldActualSeparatorLeftArrow_range_on_glued_old K t s)).symm.trans
        (a K t s).preimage_opensRange).ge
  let E₀ := (Y K).presheaf.map (homOfLE h₀).op e₀
  let E₁ := (Y K).presheaf.map (homOfLE h₁).op e₁
  have he₀ : T.topIso.inv E₀ = (originalCobleOldSeparatorRead K t₀ s u₀).hom
      (coefficient (I K) t₀ s t₀.val) :=
    (actual_open_restricted_section_read_through_common_Spec (a K t₀ s) (V K t₀ s) T h₀ u₀ hu₀
      (ht t₀) e₀).trans (congrArg u₀.appTop.hom (hr₀ (ht t₀)))
  have he₁ : T.topIso.inv E₁ = (originalCobleOldSeparatorRead K t₁ s u₁).hom
      (coefficient (I K) t₁ s t₁.val) :=
    (actual_open_restricted_section_read_through_common_Spec (a K t₁ s) (V K t₁ s) T h₁ u₁ hu₁
      (ht t₁) e₁).trans (congrArg u₁.appTop.hom (hr₁ (ht t₁)))
  let r := (originalCobleOldSeparatorRead K t₀ s u₀).hom
    (includeChart (I K) t₀ s (reesChartRatio (I K) t₀ t₁))
  let R := T.topIso.hom r
  refine ⟨u₀,u₁,hu₀,hu₁,R,T.topIso.hom_inv_id_apply r,?_⟩
  apply (ConcreteCategory.bijective_of_isIso T.topIso.inv).injective
  change T.topIso.inv E₁ = T.topIso.inv (R*E₀)
  exact he₁.trans ((original_coble_old_common_separator_radius_actual_ratio K t₀ t₁ s u₀ u₁
    (hu₀.trans hu₁.symm)).trans
    ((congrArg₂ (· * ·) (T.topIso.hom_inv_id_apply r).symm he₀.symm).trans (map_mul T.topIso.inv.hom _ _).symm))

end EPIPaperISexticProj.E0AlgebraicSpecialization
