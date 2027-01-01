import EPIPaperISexticOriginalCobleDVRSecondEiWeightedNativeFrameRestriction
import EPIPaperISexticOriginalCobleDVRSecondExtendingWeightedSymbolOverlap

/-! On every genuine common refinement of two actual weighted
charts, the terms of a given total-family section, interpreted
in the actual native coefficient Hom, agree as actual sections.
No equality of coefficient vectors in unrelated coordinate rings
is substituted for the sheaf section equality. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualOpenDualFrame EPI.ActualNativeLaurentChartReadback
open EPI.ActualNativeAmbientHomCoefficientOverlap
open EPIPaperI.CobleWeightedCartierLift EPIPaperI.CobleWeightedAssociatedGradedIndependence
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := OriginalCobleDVRSecondGlobalRees K v
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
private abbrev A (t : ℕ) := originalCobleDVRSecondExtendingSource K v t
private abbrev B (d q : ℕ) := originalCobleDVRSecondExtendingTarget K v d q
private abbrev C (i : Fin 10) := OriginalCobleActualEiWeightedChart K v i
private abbrev f (i : Fin 10) := originalCobleActualEiToSecond K v i
private abbrev W (i : Fin 10) (r : C K v i) : (E K i).Opens := f K v i ⁻¹ᵁ r.A.val
private abbrev rho (i : Fin 10) (r : C K v i) :
    Γ(Y K v,r.A.val) →+* Γ(E K i,W K v i r) := originalCobleActualEiWeightedResidueRead K v i r
private abbrev H (i : Fin 10) (d q t l k : ℕ) :=
  nativeLinearHomModuleSheaf (originalCobleExtendingWeightedNativeSourceOnEi K v i t)
    (originalCobleExtendingWeightedNativeTargetOnEi K v i d q l k)

private theorem native_sections_agree_of_scalar_transport
    {X : Scheme.{u}} (M : X.Modules) {U V₀ V₁ : X.Opens}
    (j₀ : U ⟶ V₀) (j₁ : U ⟶ V₁)
    (c₀ : Γ(X,V₀)) (c₁ : Γ(X,V₁))
    (e₀ : Γ(M,V₀)) (e₁ : Γ(M,V₁)) (e : Γ(M,U))
    (s₀ s₁ : Γ(X,U))
    (h₀ : M.presheaf.map j₀.op e₀ = s₀ • e)
    (h₁ : M.presheaf.map j₁.op e₁ = s₁ • e)
    (hC : X.presheaf.map j₀.op c₀ * s₀ = X.presheaf.map j₁.op c₁ * s₁) :
    M.presheaf.map j₀.op (c₀ • e₀) = M.presheaf.map j₁.op (c₁ • e₁) := by
  rw [Scheme.Modules.map_smul,Scheme.Modules.map_smul,h₀,h₁,← mul_smul,← mul_smul,hC]

private theorem residue_read_is_actual_composite (i : Fin 10) (r : C K v i) (a : Γ(Y K v,r.A.val)) :
    rho K v i r a = (f K v i).app r.A.val a :=
  r.residue_on_coeff a

theorem original_coble_extending_weighted_symbol_sections_agree_on_actual_common_chart
    (i : Fin 10) (d q t l k : ℕ) (hk : 2*k ≤ l) (m : A K v t ⟶ B K v d q)
    (r s₀ s₁ : C K v i) (h₀ : r.A.val ≤ s₀.A.val) (h₁ : r.A.val ≤ s₁.A.val)
    (a₀ : O s₀.A.val.toScheme ≅ (A K v t).restrict s₀.A.val.ι)
    (a₁ : O s₁.A.val.toScheme ≅ (A K v t).restrict s₁.A.val.ι)
    (b₀ : O s₀.A.val.toScheme ≅ (B K v d q).restrict s₀.A.val.ι)
    (b₁ : O s₁.A.val.toScheme ≅ (B K v d q).restrict s₁.A.val.ι)
    (c₀ : ℕ → Γ(Y K v,s₀.A.val)) (c₁ : ℕ → Γ(Y K v,s₁.A.val))
    (hc₀ : ambientNativeHomFrameCoefficient m s₀.A.val a₀ b₀ -
      homogeneousWeightLift s₀.radius s₀.oldEquation l c₀ ∈ weightIdeal s₀.radius s₀.oldEquation (l+1))
    (hc₁ : ambientNativeHomFrameCoefficient m s₁.A.val a₁ b₁ -
      homogeneousWeightLift s₁.radius s₁.oldEquation l c₁ ∈ weightIdeal s₁.radius s₁.oldEquation (l+1)) :
    (H K v i d q t l k).presheaf.map ((originalCobleActualEiWeightedChartOpenHom K v i r s₀ h₀ :
      W K v i r ⟶ W K v i s₀)).op
      ((rho K v i s₀ (c₀ k) : Γ(E K i,W K v i s₀)) •
        (originalCobleActualEiWeightedNativeHomFrame K v i d q t l k s₀ a₀ b₀ :
          Γ(H K v i d q t l k,W K v i s₀))) =
    (H K v i d q t l k).presheaf.map ((originalCobleActualEiWeightedChartOpenHom K v i r s₁ h₁ :
      W K v i r ⟶ W K v i s₁)).op
      ((rho K v i s₁ (c₁ k) : Γ(E K i,W K v i s₁)) •
        (originalCobleActualEiWeightedNativeHomFrame K v i d q t l k s₁ a₁ b₁ :
          Γ(H K v i d q t l k,W K v i s₁))) := by
  obtain ⟨u,w,hu,hw,alpha₀,gamma₀,alpha₁,gamma₁,hua₀,hug₀,hua₁,hug₁,hU₀,hV₀,hU₁,hV₁,hEq⟩ :=
    original_coble_extending_weighted_symbol_on_actual_Ei_common_chart K v i d q t l m r s₀ s₁ h₀ h₁
      a₀ a₁ b₀ b₁ c₀ c₁ hc₀ hc₁
  obtain ⟨aU₀,haU₀⟩ := hua₀
  obtain ⟨gU₀,hgU₀⟩ := hug₀
  obtain ⟨aU₁,haU₁⟩ := hua₁
  obtain ⟨gU₁,hgU₁⟩ := hug₁
  let aRef := nativeDirectSubopenFrame h₀ (A K v t) a₀
  let bRef := nativeDirectSubopenFrame h₀ (B K v d q) b₀
  let U := r.A.val
  let u' := Units.map U.topIso.hom.hom.toMonoidHom u
  let w' := Units.map U.topIso.hom.hom.toMonoidHom w
  let hRef : Γ(H K v i d q t l k,W K v i r) := originalCobleActualEiWeightedNativeHomFrame K v i d q t l k r aRef bRef
  have ha₀ : (A K v t).presheaf.map (homOfLE h₀).op (ambientCompatibleFrameSection (A K v t) s₀.A.val a₀) =
      (↑(1 : (Γ(Y K v,U))ˣ) : Γ(Y K v,U)) • ambientCompatibleFrameSection (A K v t) U aRef := by
    rw [Units.val_one,one_smul]
    exact (native_direct_subopen_frame_ambient_section (A K v t) h₀ a₀).symm
  have hb₀ : (B K v d q).presheaf.map (homOfLE h₀).op (ambientCompatibleFrameSection (B K v d q) s₀.A.val b₀) =
      (↑(1 : (Γ(Y K v,U))ˣ) : Γ(Y K v,U)) • ambientCompatibleFrameSection (B K v d q) U bRef := by
    rw [Units.val_one,one_smul]
    exact (native_direct_subopen_frame_ambient_section (B K v d q) h₀ b₀).symm
  have ha₁ : (A K v t).presheaf.map (homOfLE h₁).op (ambientCompatibleFrameSection (A K v t) s₁.A.val a₁) =
      (↑u' : Γ(Y K v,U)) • ambientCompatibleFrameSection (A K v t) U aRef :=
    (native_direct_subopen_frame_transition_as_ambient_sections (A K v t) h₀ h₁ a₀ a₁ _ hu).trans
      (congrArg ((↑u' : Γ(Y K v,U)) • ·) (native_direct_subopen_frame_ambient_section (A K v t) h₀ a₀).symm)
  have hb₁ : (B K v d q).presheaf.map (homOfLE h₁).op (ambientCompatibleFrameSection (B K v d q) s₁.A.val b₁) =
      (↑w' : Γ(Y K v,U)) • ambientCompatibleFrameSection (B K v d q) U bRef :=
    (native_direct_subopen_frame_transition_as_ambient_sections (B K v d q) h₀ h₁ b₀ b₁ _ hw).trans
      (congrArg ((↑w' : Γ(Y K v,U)) • ·) (native_direct_subopen_frame_ambient_section (B K v d q) h₀ b₀).symm)
  have hF₀ := original_coble_actual_Ei_weighted_native_Hom_frame_restriction K v i d q t l k
    r s₀ h₀ aRef a₀ bRef b₀ 1 1 aU₀ gU₀ ha₀ hb₀ (haU₀.symm ▸ hU₀) (hgU₀.symm ▸ hV₀)
  have hF₁ := original_coble_actual_Ei_weighted_native_Hom_frame_restriction K v i d q t l k
    r s₁ h₁ aRef a₁ bRef b₁ u' w' aU₁ gU₁ ha₁ hb₁ (haU₁.symm ▸ hU₁) (hgU₁.symm ▸ hV₁)
  let j₀ : W K v i r ⟶ W K v i s₀ := originalCobleActualEiWeightedChartOpenHom K v i r s₀ h₀
  let j₁ : W K v i r ⟶ W K v i s₁ := originalCobleActualEiWeightedChartOpenHom K v i r s₁ h₁
  have hj₀ : (Opens.map (f K v i).base).map (homOfLE h₀) = j₀ := Subsingleton.elim _ _
  have hj₁ : (Opens.map (f K v i).base).map (homOfLE h₁) = j₁ := Subsingleton.elim _ _
  rw [hj₀,← residue_read_is_actual_composite K v i r] at hF₀
  rw [hj₁,← residue_read_is_actual_composite K v i r] at hF₁
  have hs₀ : (↑((1 : (Γ(Y K v,U))ˣ)⁻¹*(1*aU₀^(l-2*k)*gU₀^k)) : Γ(Y K v,U)) =
      alpha₀^(l-2*k)*gamma₀^k := by simp [haU₀,hgU₀]
  have hkappa : (↑(u'⁻¹*w') : Γ(Y K v,U)) = U.topIso.hom (↑(u⁻¹*w) : Γ(U.toScheme,⊤)) := by
    have hmap : u'⁻¹*w' = Units.map U.topIso.hom.hom.toMonoidHom (u⁻¹*w) := by
      rw [map_mul,map_inv]
    exact congrArg (fun a : (Γ(Y K v,U))ˣ => (↑a : Γ(Y K v,U))) hmap
  have hs₁ : (↑(u'⁻¹*(w'*aU₁^(l-2*k)*gU₁^k)) : Γ(Y K v,U)) =
      U.topIso.hom (↑(u⁻¹*w) : Γ(U.toScheme,⊤))*(alpha₁^(l-2*k)*gamma₁^k) := by
    rw [show u'⁻¹*(w'*aU₁^(l-2*k)*gU₁^k) = (u'⁻¹*w')*(aU₁^(l-2*k)*gU₁^k) by ac_rfl,
      Units.val_mul,hkappa]
    simp only [Units.val_mul,Units.val_pow_eq_pow_val,haU₁,hgU₁]
  rw [hs₀] at hF₀
  rw [hs₁,map_mul] at hF₁
  have hC := hEq k hk
  have hNative : rho K v i r (alpha₀^(l-2*k)*gamma₀^k) *
      (E K i).presheaf.map j₀.op (rho K v i s₀ (c₀ k)) =
    rho K v i r (U.topIso.hom (↑(u⁻¹*w) : Γ(U.toScheme,⊤))) *
      (rho K v i r (alpha₁^(l-2*k)*gamma₁^k) *
        (E K i).presheaf.map j₁.op (rho K v i s₁ (c₁ k))) := hC
  have hC' : (E K i).presheaf.map j₀.op (rho K v i s₀ (c₀ k)) *
      rho K v i r (alpha₀^(l-2*k)*gamma₀^k) =
    (E K i).presheaf.map j₁.op (rho K v i s₁ (c₁ k)) *
      (rho K v i r (U.topIso.hom (↑(u⁻¹*w) : Γ(U.toScheme,⊤))) *
        rho K v i r (alpha₁^(l-2*k)*gamma₁^k)) :=
    (mul_comm _ _).trans (hNative.trans ((mul_assoc _ _ _).symm.trans (mul_comm _ _)))
  exact native_sections_agree_of_scalar_transport (H K v i d q t l k) j₀ j₁
    (rho K v i s₀ (c₀ k)) (rho K v i s₁ (c₁ k))
    (originalCobleActualEiWeightedNativeHomFrame K v i d q t l k s₀ a₀ b₀)
    (originalCobleActualEiWeightedNativeHomFrame K v i d q t l k s₁ a₁ b₁)
    hRef _ _ hF₀ hF₁ hC'

end EPIPaperISexticProj.E0AlgebraicSpecialization
