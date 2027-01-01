import EPIPaperISexticOriginalCobleDVRSecondEiWeightedNativeFrameExpanded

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
private abbrev B (d q : ℕ) := originalCobleDVRSecondExtendingTarget K v d q
private abbrev J := originalCobleDVRSecondPulledFirstExceptionalIdeal K v
private abbrev V := originalCobleDVRSecondActualOldAmbientIdeal K v
private abbrev C (i : Fin 10) := OriginalCobleActualEiWeightedChart K v i
private abbrev f (i : Fin 10) := originalCobleActualEiToSecond K v i
private abbrev W (i : Fin 10) (r : C K v i) := f K v i ⁻¹ᵁ r.A.val

private theorem actual_radius_regular (i : Fin 10) (r : C K v i) :
    IsSMulRegular Γ(Y K v,r.A.val) r.radius :=
  (affine_generator_regular_of_regular_principal_atlas (J K v)
    (original_coble_actual_second_pulled_first_exceptional_regular_principal K v)
    r.A r.radius r.radius_ideal).left

set_option maxRecDepth 768 in
theorem original_coble_actual_Ei_weighted_native_target_frame_restriction
    (i : Fin 10) (d q l k : ℕ) (r s : C K v i) (h : r.A.val ≤ s.A.val)
    (b₀ : O r.A.val.toScheme ≅ (B K v d q).restrict r.A.val.ι)
    (b₁ : O s.A.val.toScheme ≅ (B K v d q).restrict s.A.val.ι)
    (w alpha gamma : (Γ(Y K v,r.A.val))ˣ)
    (hb : (B K v d q).presheaf.map (homOfLE h).op (ambientCompatibleFrameSection (B K v d q) s.A.val b₁) =
      (↑w : Γ(Y K v,r.A.val)) • ambientCompatibleFrameSection (B K v d q) r.A.val b₀)
    (hU : (Y K v).presheaf.map (homOfLE h).op s.radius = (↑alpha : Γ(Y K v,r.A.val))*r.radius)
    (hV : (Y K v).presheaf.map (homOfLE h).op s.oldEquation = (↑gamma : Γ(Y K v,r.A.val))*r.oldEquation) :
    (originalCobleExtendingWeightedNativeTargetOnEi K v i d q l k).presheaf.map
      ((Opens.map (f K v i).base).map (homOfLE h)).op
      (ambientCompatibleFrameSection (originalCobleExtendingWeightedNativeTargetOnEi K v i d q l k)
        (W K v i s) (originalCobleActualEiWeightedNativeTargetFrame K v i d q l k s b₁)) =
      (f K v i).app r.A.val (↑(w*alpha^(l-2*k)*gamma^k) : Γ(Y K v,r.A.val)) •
        ambientCompatibleFrameSection (originalCobleExtendingWeightedNativeTargetOnEi K v i d q l k)
          (W K v i r) (originalCobleActualEiWeightedNativeTargetFrame K v i d q l k r b₀) := by
  let g := f K v i
  let P := Scheme.Modules.pullback g
  let U := W K v i r
  let T := W K v i s
  have hUT : U ≤ T := g.preimage_mono h
  have hArrow : (Opens.map g.base).map (homOfLE h) = homOfLE hUT := Subsingleton.elim _ _
  let R := P.obj ((J K v)^(l-2*k)).sheaf
  let N := P.obj ((V K v)^k).sheaf
  let M := P.obj (B K v d q)
  let d₀ := pullbackOpenFrame g r.A.val (B K v d q) b₀
  let d₁ := pullbackOpenFrame g s.A.val (B K v d q) b₁
  let r₀ := pullbackOpenFrame g r.A.val ((J K v)^(l-2*k)).sheaf
    (originalCobleActualEiRadiusPowerFrame K v i r (l-2*k))
  let r₁ := pullbackOpenFrame g s.A.val ((J K v)^(l-2*k)).sheaf
    (originalCobleActualEiRadiusPowerFrame K v i s (l-2*k))
  let n₀ := pullbackOpenFrame g r.A.val ((V K v)^k).sheaf (originalCobleActualEiOldPowerFrame K v i r k)
  let n₁ := pullbackOpenFrame g s.A.val ((V K v)^k).sheaf (originalCobleActualEiOldPowerFrame K v i s k)
  have hB := actual_native_pulled_frame_ambient_restriction_to_chosen g (B K v d q) h b₀ b₁ _ hb
  have hR : R.presheaf.map ((Opens.map g.base).map (homOfLE h)).op
      (ambientCompatibleFrameSection R T r₁) =
        g.app r.A.val ((↑alpha : Γ(Y K v,r.A.val))^(l-2*k)) • ambientCompatibleFrameSection R U r₀ :=
    actual_native_pulled_ideal_power_frame_ambient_restriction g (J K v) r.A s.A h r.radius s.radius
      (actual_radius_regular K v i r) (actual_radius_regular K v i s) r.radius_ideal s.radius_ideal _ _ hU
  have hN : N.presheaf.map ((Opens.map g.base).map (homOfLE h)).op
      (ambientCompatibleFrameSection N T n₁) =
        g.app r.A.val ((↑gamma : Γ(Y K v,r.A.val))^k) • ambientCompatibleFrameSection N U n₀ :=
    actual_native_pulled_ideal_power_frame_ambient_restriction g (V K v) r.A s.A h r.oldEquation s.oldEquation
      r.old_regular.left s.old_regular.left r.old_ideal s.old_ideal _ _ hV
  rw [hArrow] at hB hR hN
  let dR₀ := actualNativeOpenTensorPairFrame M R U d₀ r₀
  let dR₁ := actualNativeOpenTensorPairFrame M R T d₁ r₁
  let bR₀ := actualNativeOpenTensorPairFrame (siteTensor M R) N U dR₀ n₀
  let bR₁ := actualNativeOpenTensorPairFrame (siteTensor M R) N T dR₁ n₁
  let q := (g.app r.A.val).hom
  have hBR := actual_native_tensor_frame_ambient_restriction_to_chosen M R hUT d₀ d₁ r₀ r₁
    (q (↑w : Γ(Y K v,r.A.val))) (q ((↑alpha : Γ(Y K v,r.A.val))^(l-2*k))) hB hR
  have hBRN := actual_native_tensor_frame_ambient_restriction_to_chosen (siteTensor M R) N hUT
    dR₀ dR₁ n₀ n₁ (q (↑w : Γ(Y K v,r.A.val)) * q ((↑alpha : Γ(Y K v,r.A.val))^(l-2*k)))
    (q ((↑gamma : Γ(Y K v,r.A.val))^k)) hBR hN
  let b' := Units.map q.toMonoidHom (w*alpha^(l-2*k)*gamma^k)
  have hb' : (↑b' : Γ(E K i,U)) =
      (q (↑w : Γ(Y K v,r.A.val)) * q ((↑alpha : Γ(Y K v,r.A.val))^(l-2*k))) *
        q ((↑gamma : Γ(Y K v,r.A.val))^k) := by
    change q (↑(w*alpha^(l-2*k)*gamma^k) : Γ(Y K v,r.A.val)) = _
    simp only [Units.val_mul,Units.val_pow_eq_pow_val,map_mul]
  have hT : (siteTensor (siteTensor M R) N).presheaf.map (homOfLE hUT).op
      (ambientCompatibleFrameSection (siteTensor (siteTensor M R) N) T bR₁) =
        (↑b' : Γ(E K i,U)) • ambientCompatibleFrameSection (siteTensor (siteTensor M R) N) U bR₀ := by
    rw [hb']
    exact hBRN
  rw [hArrow]
  unfold originalCobleActualEiWeightedNativeTargetFrame
  exact hT

end EPIPaperISexticProj.E0AlgebraicSpecialization
