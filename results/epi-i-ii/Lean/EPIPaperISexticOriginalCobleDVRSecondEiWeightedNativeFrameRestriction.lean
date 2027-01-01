import EPIPaperISexticOriginalCobleDVRSecondEiWeightedNativeTargetTransition

/-! The actual weighted coefficient frame on the true E_i has
the expected scalar transition on a smaller true chart. All
factors are read through the same actual closed coefficient map:
source reciprocal, target, radius^(l−2k), old equation^k. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame EPI.ActualPullbackOpenFrame
open EPI.ActualRegularPrincipalClosedAffine EPI.ActualNativePulledIdealPowerFrameOverlap
open EPI.ActualNativeAmbientFrameRestrictionToChosenFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := OriginalCobleDVRSecondGlobalRees K v
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
private abbrev A (t : ℕ) := originalCobleDVRSecondExtendingSource K v t
private abbrev B (d q : ℕ) := originalCobleDVRSecondExtendingTarget K v d q
private abbrev J := originalCobleDVRSecondPulledFirstExceptionalIdeal K v
private abbrev V := originalCobleDVRSecondActualOldAmbientIdeal K v
private abbrev C (i : Fin 10) := OriginalCobleActualEiWeightedChart K v i
private abbrev f (i : Fin 10) := originalCobleActualEiToSecond K v i
private abbrev W (i : Fin 10) (r : C K v i) := f K v i ⁻¹ᵁ r.A.val

theorem original_coble_actual_Ei_weighted_native_Hom_frame_restriction
    (i : Fin 10) (d q t l k : ℕ) (r s : C K v i) (h : r.A.val ≤ s.A.val)
    (a₀ : O r.A.val.toScheme ≅ (A K v t).restrict r.A.val.ι)
    (a₁ : O s.A.val.toScheme ≅ (A K v t).restrict s.A.val.ι)
    (b₀ : O r.A.val.toScheme ≅ (B K v d q).restrict r.A.val.ι)
    (b₁ : O s.A.val.toScheme ≅ (B K v d q).restrict s.A.val.ι)
    (u w alpha gamma : (Γ(Y K v,r.A.val))ˣ)
    (ha : (A K v t).presheaf.map (homOfLE h).op (ambientCompatibleFrameSection (A K v t) s.A.val a₁) =
      (↑u : Γ(Y K v,r.A.val)) • ambientCompatibleFrameSection (A K v t) r.A.val a₀)
    (hb : (B K v d q).presheaf.map (homOfLE h).op (ambientCompatibleFrameSection (B K v d q) s.A.val b₁) =
      (↑w : Γ(Y K v,r.A.val)) • ambientCompatibleFrameSection (B K v d q) r.A.val b₀)
    (hU : (Y K v).presheaf.map (homOfLE h).op s.radius = (↑alpha : Γ(Y K v,r.A.val))*r.radius)
    (hV : (Y K v).presheaf.map (homOfLE h).op s.oldEquation = (↑gamma : Γ(Y K v,r.A.val))*r.oldEquation) :
    (nativeLinearHomModuleSheaf (originalCobleExtendingWeightedNativeSourceOnEi K v i t)
      (originalCobleExtendingWeightedNativeTargetOnEi K v i d q l k)).presheaf.map
      ((Opens.map (f K v i).base).map (homOfLE h)).op
        (originalCobleActualEiWeightedNativeHomFrame K v i d q t l k s a₁ b₁) =
      (f K v i).app r.A.val (↑(u⁻¹*(w*alpha^(l-2*k)*gamma^k)) : Γ(Y K v,r.A.val)) •
        originalCobleActualEiWeightedNativeHomFrame K v i d q t l k r a₀ b₀ := by
  let g := f K v i
  let U := W K v i r
  let T := W K v i s
  have hUT : U ≤ T := g.preimage_mono h
  have hArrow : (Opens.map g.base).map (homOfLE h) = homOfLE hUT := Subsingleton.elim _ _
  let Q := originalCobleExtendingWeightedNativeSourceOnEi K v i t
  let N := originalCobleExtendingWeightedNativeTargetOnEi K v i d q l k
  let e₀ := originalCobleActualEiWeightedNativeSourceFrame K v i t r a₀
  let e₁ := originalCobleActualEiWeightedNativeSourceFrame K v i t s a₁
  let d₀ := originalCobleActualEiWeightedNativeTargetFrame K v i d q l k r b₀
  let d₁ := originalCobleActualEiWeightedNativeTargetFrame K v i d q l k s b₁
  let qR := (g.app r.A.val).hom
  let u' := Units.map qR.toMonoidHom u
  let b' := Units.map qR.toMonoidHom (w*alpha^(l-2*k)*gamma^k)
  have hA : Q.presheaf.map ((Opens.map g.base).map (homOfLE h)).op
      (ambientCompatibleFrameSection Q T e₁) =
      (↑u' : Γ(E K i,U)) • ambientCompatibleFrameSection Q U e₀ := by
    unfold e₀ e₁ originalCobleActualEiWeightedNativeSourceFrame Q
    exact actual_native_pulled_frame_ambient_restriction_to_chosen g (A K v t) h a₀ a₁ _ ha
  have hB : N.presheaf.map ((Opens.map g.base).map (homOfLE h)).op
      (ambientCompatibleFrameSection N T d₁) =
      (↑b' : Γ(E K i,U)) • ambientCompatibleFrameSection N U d₀ :=
    original_coble_actual_Ei_weighted_native_target_frame_restriction K v i d q l k r s h b₀ b₁
      w alpha gamma hb hU hV
  rw [hArrow] at hA hB
  have hScalar : (↑(u'⁻¹*b') : Γ(E K i,U)) =
      qR (↑(u⁻¹*(w*alpha^(l-2*k)*gamma^k)) : Γ(Y K v,r.A.val)) := by
    have hMap : u'⁻¹*b' = Units.map qR.toMonoidHom (u⁻¹*(w*alpha^(l-2*k)*gamma^k)) := by
      rw [map_mul,map_inv]
    exact congrArg (fun a : (Γ(E K i,U))ˣ => (↑a : Γ(E K i,U))) hMap
  rw [hArrow]
  change (nativeLinearHomModuleSheaf Q N).presheaf.map (homOfLE hUT).op
      (nativeLinearHomFrameSection Q N T e₁ d₁) =
      qR (↑(u⁻¹*(w*alpha^(l-2*k)*gamma^k)) : Γ(Y K v,r.A.val)) •
        nativeLinearHomFrameSection Q N U e₀ d₀
  rw [← hScalar]
  exact actual_native_Hom_frame_ambient_restriction_to_chosen Q N hUT e₀ e₁ d₀ d₁ u' b' hA hB

end EPIPaperISexticProj.E0AlgebraicSpecialization
