import EPIPaperISexticOriginalCobleOldEiPulledTotalPowerOwnPower
import EPIActualRegularPrincipalClosedAffine

noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Scheme.Modules Scheme.IdealSheafData
open EPI.ActualNativePulledIdealInclusionIso EPI.ActualNativeRegularIdealPullback
open EPI.ActualRegularPrincipalClosedAffine
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev Y := OriginalCobleGluedOldArm K
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev p (i : Fin 10) := Limits.pullback.fst (originalCobleGluedOldProjection K)
  (originalCobleGluedOldMarkedPlaneFieldPoint K (originalCobleFinTenOrder i))
private abbrev G := originalCobleStrictTransformIdeal K
private abbrev J := originalCobleOldExceptionalIdeal K
private abbrev D (i : Fin 10) := originalCobleOldGammaTwiceExceptionalIdeal K i
private abbrev I (i : Fin 10) := originalCobleOldIndividualExceptionalIdeal K i
private abbrev C := (J K)^2 * G K

theorem original_coble_old_total_twice_Gamma_ideal_le_cubic (i : Fin 10) :
    C K ≤ D K i :=
  (mul_comm ((J K)^2) (G K)).le.trans
    (mul_le_mul' le_rfl (originalCobleOld_total_exceptional_power_le_individual K i 2))

private theorem old_J_two_regular_atlas : RegularPrincipalAroundEveryPoint ((J K)^2) := by
  intro x
  obtain ⟨U,hU,a,ha⟩ := originalCobleOldExceptionalPowers_regular_principal_on_ambient K x
  exact ⟨U,hU,a^2,(Commute.isRegular_iff (fun r => mul_comm (a^2) r)).mpr (ha 2).1,(ha 2).2⟩

private theorem restricted_span {X : Scheme.{u}} (I : X.IdealSheafData)
    (U T : X.affineOpens) (h : T.val ≤ U.val) (a : Γ(X,U.val))
    (ha : I.ideal U = Ideal.span (Set.singleton a)) :
    I.ideal T = Ideal.span (Set.singleton (X.presheaf.map (homOfLE h).op a)) :=
  (I.map_ideal h).symm.trans
    ((congrArg (Ideal.map (X.presheaf.map (homOfLE h).op).hom) ha).trans
      ((Ideal.map_span _ _).trans (congrArg Ideal.span Set.image_singleton)))

theorem original_coble_old_Ei_Gamma_total_product_common_regular_generator (i : Fin 10) (x : E K i) :
    ∃ U : (Y K).affineOpens, p K i x ∈ U.val ∧
      ∃ a : Γ(Y K,U.val), IsSMulRegular Γ(Y K,U.val) a ∧
        (C K).ideal U = Ideal.span (Set.singleton a) ∧
        (D K i).ideal U = Ideal.span (Set.singleton a) := by
  obtain ⟨U,hU,a,_,hJ,hD⟩ := originalCobleOld_Ei_common_regular_power_generator K i 2 x
  obtain ⟨V,hV,b,_,hG⟩ := originalCobleOldStrictTransform_regular_principal_everywhere K (p K i x)
  have hx : p K i x ∈ U.val ⊓ V.val := ⟨hU,hV⟩
  obtain ⟨W,hWa,hW,hUV⟩ := exists_isAffineOpen_mem_and_subset hx
  let T : (Y K).affineOpens := ⟨W,hWa⟩
  have hTU : T.val ≤ U.val := hUV.trans inf_le_left
  have hTV : T.val ≤ V.val := hUV.trans inf_le_right
  let a' := (Y K).presheaf.map (homOfLE hTU).op a
  let b' := (Y K).presheaf.map (homOfLE hTV).op b
  have hJ' : ((J K)^2).ideal T = Ideal.span (Set.singleton a') :=
    restricted_span ((J K)^2) U T hTU a hJ
  have hD' : ((I K i)^2).ideal T = Ideal.span (Set.singleton a') :=
    restricted_span ((I K i)^2) U T hTU a hD
  have hG' : (G K).ideal T = Ideal.span (Set.singleton b') :=
    restricted_span (G K) V T hTV b hG
  have ha' : IsRegular a' :=
    affine_generator_regular_of_regular_principal_atlas ((J K)^2) (old_J_two_regular_atlas K) T a' hJ'
  have hb' : IsRegular b' :=
    affine_generator_regular_of_regular_principal_atlas (G K)
      (originalCobleOldStrictTransform_regular_principal_everywhere K) T b' hG'
  refine ⟨T,hW,a'*b',(ha'.mul hb').left,?_,?_⟩
  · change ((J K)^2).ideal T * (G K).ideal T = _
    rw [hJ',hG']
    exact Ideal.span_singleton_mul_span_singleton a' b'
  · change (G K).ideal T * ((I K i)^2).ideal T = _
    rw [hG',hD']
    exact (Ideal.span_singleton_mul_span_singleton b' a').trans
      (congrArg (fun z => Ideal.span (Set.singleton z)) (mul_comm b' a'))

theorem original_coble_old_Ei_Gamma_total_product_pulled_inclusion_isIso (i : Fin 10) :
    IsIso ((Scheme.Modules.pullback (p K i)).map
      ((C K).sheafHomOfLE (original_coble_old_total_twice_Gamma_ideal_le_cubic K i))) :=
  actual_native_pulled_ideal_inclusion_isIso_of_same_regular_generator_at_image
    (p K i) (C K) (D K i) (original_coble_old_total_twice_Gamma_ideal_le_cubic K i)
    (original_coble_old_Ei_Gamma_total_product_common_regular_generator K i)

end EPIPaperISexticProj.E0AlgebraicSpecialization
